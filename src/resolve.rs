//! 名称解析：在类型检查之前把 `Name` 原地改写成 `Var`，并给参数与局部绑定分配稳定的
//! `LocalId`。检查重复定义、未定义名字与前向引用规则：
//!
//! - 函数可以前向引用（递归、互相调用都合法，json.eko 有先例）；
//! - 顶层**值**不能前向引用（含函数体里引用后面的值）：NOTES.md 未决，先不开放；
//! - 顶层值经函数形成的间接求值环也拒绝，并显示依赖路径；普通函数递归不受影响；
//! - 同一函数内不允许重复定义（参数、局部绑定，含嵌套块）——这是 MVP 编译器限制，
//!   设计里还没有局部遮蔽规则，见 spec/mvp.md。

use std::collections::HashMap;

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::span::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Param {
        decl: DefId,
        index: usize,
    },
    /// lambda 的参数：类型来自期望的函数类型，不进顶层签名。
    LambdaParam,
    Let,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalDecl {
    pub name: String,
    pub span: Span,
    pub kind: LocalKind,
}

#[derive(Default, Debug)]
pub struct Resolution {
    /// 顶层名字 → 声明。重名时保留第一个。
    pub top: HashMap<String, DefId>,
    /// 全部局部变量，按 `LocalId` 下标。
    pub locals: Vec<LocalDecl>,
    pub diagnostics: Vec<Diagnostic>,
}

type Scopes = Vec<HashMap<String, LocalId>>;

struct Ctx<'a> {
    current: DefId,
    is_func: &'a [bool],
}

pub fn resolve(program: &mut Program) -> Resolution {
    let mut res = Resolution::default();
    let is_func: Vec<bool> = program
        .decls
        .iter()
        .map(|d| matches!(d.kind, DeclKind::Func(_)))
        .collect();
    let names: Vec<(String, Span)> = program
        .decls
        .iter()
        .map(|d| (d.name.name.clone(), d.name.span))
        .collect();

    for (i, (name, span)) in names.iter().enumerate() {
        match res.top.entry(name.clone()) {
            std::collections::hash_map::Entry::Occupied(first) => {
                let diag =
                    Diagnostic::error(codes::DUPLICATE_DEF, *span, format!("重复定义 `{name}`"))
                        .with_label(names[first.get().0].1, "第一次在这里定义");
                res.diagnostics.push(diag);
            }
            std::collections::hash_map::Entry::Vacant(v) => {
                v.insert(DefId(i));
            }
        }
    }

    for (i, decl) in program.decls.iter_mut().enumerate() {
        let ctx = Ctx {
            current: DefId(i),
            is_func: &is_func,
        };
        let mut scopes: Scopes = Vec::new();
        match &mut decl.kind {
            DeclKind::Func(f) => {
                scopes.push(HashMap::new());
                for (index, p) in f.params.iter_mut().enumerate() {
                    let local = res.declare_local(
                        &p.name,
                        LocalKind::Param {
                            decl: DefId(i),
                            index,
                        },
                    );
                    p.local = Some(local);
                    res.bind(&mut scopes, &p.name, local);
                }
                res.resolve_block(&mut f.body, &mut scopes, &ctx);
            }
            DeclKind::Binding(b) => res.resolve_block(&mut b.init, &mut scopes, &ctx),
            DeclKind::Error => {}
        }
    }
    // 直接前向引用已经报错时先不追加依赖环，避免同一个根因级联出多条诊断。
    if res.diagnostics.is_empty() {
        res.reject_value_cycles(program);
    }
    res
}

fn lookup_local(scopes: &Scopes, name: &str) -> Option<LocalId> {
    scopes
        .iter()
        .rev()
        .find_map(|scope| scope.get(name))
        .copied()
}

fn block_top_refs(block: &Block, out: &mut Vec<DefId>) {
    for item in &block.items {
        match item {
            BlockItem::Let(l) => expr_top_refs(&l.init, out),
            BlockItem::Expr(e) => expr_top_refs(e, out),
        }
    }
}

fn expr_top_refs(expr: &Expr, out: &mut Vec<DefId>) {
    match &expr.kind {
        ExprKind::Var(Var::Top(def)) => out.push(*def),
        ExprKind::Lit(Lit::Str(parts)) => {
            for part in parts {
                if let StrPart::Interp(inner) = part {
                    expr_top_refs(inner, out);
                }
            }
        }
        ExprKind::Unary { operand, .. } => expr_top_refs(operand, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_top_refs(lhs, out);
            expr_top_refs(rhs, out);
        }
        ExprKind::Call { callee, args } => {
            expr_top_refs(callee, out);
            for arg in args {
                expr_top_refs(arg, out);
            }
        }
        ExprKind::Lambda { body, .. } => block_top_refs(body, out),
        ExprKind::If { cond, then, else_ } => {
            expr_top_refs(cond, out);
            block_top_refs(then, out);
            if let Some(block) = else_ {
                block_top_refs(block, out);
            }
        }
        ExprKind::Block(block) => block_top_refs(block, out),
        ExprKind::Member { obj, .. } => expr_top_refs(obj, out),
        ExprKind::Tuple(elems) | ExprKind::List(elems) => {
            for e in elems {
                expr_top_refs(e, out);
            }
        }
        ExprKind::Record(fields) => {
            for f in fields {
                expr_top_refs(&f.value, out);
            }
        }
        ExprKind::Lit(_) | ExprKind::Name(_) | ExprKind::Var(Var::Local(_)) | ExprKind::Error => {}
    }
}

/// 迭代 DFS 寻找 `start → … → start`。只从值绑定调用；函数自己的递归不会进入这里。
fn value_cycle(start: DefId, graph: &[Vec<DefId>]) -> Option<Vec<DefId>> {
    let mut seen = vec![false; graph.len()];
    let mut parents = vec![None; graph.len()];
    let mut stack = Vec::new();
    seen[start.0] = true;
    for &dep in graph[start.0].iter().rev() {
        if dep == start {
            return Some(vec![start, start]);
        }
        if !seen[dep.0] {
            seen[dep.0] = true;
            parents[dep.0] = Some(start);
            stack.push(dep);
        }
    }

    while let Some(node) = stack.pop() {
        for &dep in graph[node.0].iter().rev() {
            if dep == start {
                let mut path = vec![node];
                let mut current = node;
                while current != start {
                    current = parents[current.0]?;
                    path.push(current);
                }
                path.reverse();
                path.push(start);
                return Some(path);
            }
            if !seen[dep.0] {
                seen[dep.0] = true;
                parents[dep.0] = Some(node);
                stack.push(dep);
            }
        }
    }
    None
}

impl Resolution {
    /// 顶层值可以经函数间接依赖自己：`a = f()`、`f() = a`。纯函数自身的递归合法，
    /// 但含值绑定的求值环没有有限的初始值，必须在进入代码生成前拒绝。
    fn reject_value_cycles(&mut self, program: &Program) {
        let dependencies: Vec<Vec<DefId>> = program
            .decls
            .iter()
            .map(|decl| {
                let mut deps = Vec::new();
                match &decl.kind {
                    DeclKind::Func(f) => block_top_refs(&f.body, &mut deps),
                    DeclKind::Binding(b) => block_top_refs(&b.init, &mut deps),
                    DeclKind::Error => {}
                }
                deps
            })
            .collect();

        for (index, decl) in program.decls.iter().enumerate() {
            if !matches!(decl.kind, DeclKind::Binding(_)) {
                continue;
            }
            let start = DefId(index);
            if let Some(cycle) = value_cycle(start, &dependencies) {
                let path = cycle
                    .iter()
                    .map(|def| program.decls[def.0].name.name.as_str())
                    .collect::<Vec<_>>()
                    .join(" → ");
                self.diagnostics.push(Diagnostic::error(
                    codes::FORWARD_REF,
                    decl.name.span,
                    format!(
                        "顶层值 `{}` 的求值依赖自身：{path}（顶层值不能有循环依赖）",
                        decl.name.name
                    ),
                ));
            }
        }
    }

    fn declare_local(&mut self, name: &Ident, kind: LocalKind) -> LocalId {
        let id = LocalId(self.locals.len());
        self.locals.push(LocalDecl {
            name: name.name.clone(),
            span: name.span,
            kind,
        });
        id
    }

    /// 把局部名放进最内层作用域；同一函数里已有同名则报重复定义。
    /// 没有作用域是编译器 bug：报内部错误，绝不静默丢弃（否则名字会“未定义”）。
    fn bind(&mut self, scopes: &mut Scopes, name: &Ident, id: LocalId) {
        if let Some(prev) = lookup_local(scopes, &name.name) {
            let prev_span = self.locals[prev.0].span;
            let diag = Diagnostic::error(
                codes::DUPLICATE_DEF,
                name.span,
                format!("`{}` 在同一函数中重复定义", name.name),
            )
            .with_label(prev_span, "已在这里定义");
            self.diagnostics.push(diag);
        }
        match scopes.last_mut() {
            Some(scope) => {
                scope.insert(name.name.clone(), id);
            }
            None => self.diagnostics.push(Diagnostic::internal(
                codes::INTERNAL,
                Some(name.span),
                format!("绑定 `{}` 时没有作用域", name.name),
            )),
        }
    }

    /// 块总是有自己的作用域：顶层值绑定的缩进块（`x: Int =` 换行缩进）也一样。
    fn resolve_block(&mut self, block: &mut Block, scopes: &mut Scopes, ctx: &Ctx) {
        if scopes.is_empty() {
            scopes.push(HashMap::new());
        }
        for item in &mut block.items {
            match item {
                BlockItem::Let(l) => {
                    self.resolve_expr(&mut l.init, scopes, ctx);
                    let local = self.declare_local(&l.name, LocalKind::Let);
                    l.local = Some(local);
                    self.bind(scopes, &l.name, local);
                }
                BlockItem::Expr(e) => self.resolve_expr(e, scopes, ctx),
            }
        }
    }

    fn resolve_expr(&mut self, expr: &mut Expr, scopes: &mut Scopes, ctx: &Ctx) {
        match &mut expr.kind {
            ExprKind::Name(ident) => {
                if let Some(local) = lookup_local(scopes, &ident.name) {
                    expr.kind = ExprKind::Var(Var::Local(local));
                } else if let Some(&def) = self.top.get(&ident.name) {
                    if !ctx.is_func[def.0] && def.0 >= ctx.current.0 {
                        self.diagnostics.push(Diagnostic::error(
                            codes::FORWARD_REF,
                            ident.span,
                            format!("顶层值 `{}` 不能前向引用（NOTES.md 未决项）", ident.name),
                        ));
                    }
                    expr.kind = ExprKind::Var(Var::Top(def));
                } else {
                    let mut diag = Diagnostic::error(
                        codes::UNDEFINED_NAME,
                        ident.span,
                        format!("未定义的名字 `{}`", ident.name),
                    );
                    if ident.name.chars().next().is_some_and(char::is_uppercase) {
                        diag = diag.with_help("构造器、和类型与 Option / Result 尚未支持（M4）");
                    }
                    self.diagnostics.push(diag);
                    expr.kind = ExprKind::Error;
                }
            }
            ExprKind::Lit(Lit::Str(parts)) => {
                for part in parts {
                    if let StrPart::Interp(inner) = part {
                        self.resolve_expr(inner, scopes, ctx);
                    }
                }
            }
            ExprKind::Unary { operand, .. } => self.resolve_expr(operand, scopes, ctx),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.resolve_expr(lhs, scopes, ctx);
                self.resolve_expr(rhs, scopes, ctx);
            }
            ExprKind::Call { callee, args } => {
                self.resolve_expr(callee, scopes, ctx);
                for arg in args {
                    self.resolve_expr(arg, scopes, ctx);
                }
            }
            ExprKind::Lambda { params, body } => {
                // lambda 有自己的作用域；与函数内其他绑定一样，不允许遮蔽任何可见名字
                //（MVP 编译器限制，见 spec/mvp.md）。外层不可变绑定对它可见，成为捕获。
                scopes.push(HashMap::new());
                for p in params.iter_mut() {
                    let local = self.declare_local(&p.name, LocalKind::LambdaParam);
                    p.local = Some(local);
                    self.bind(scopes, &p.name, local);
                }
                self.resolve_block(body, scopes, ctx);
                scopes.pop();
            }
            ExprKind::If { cond, then, else_ } => {
                self.resolve_expr(cond, scopes, ctx);
                scopes.push(HashMap::new());
                self.resolve_block(then, scopes, ctx);
                scopes.pop();
                if let Some(else_block) = else_ {
                    scopes.push(HashMap::new());
                    self.resolve_block(else_block, scopes, ctx);
                    scopes.pop();
                }
            }
            ExprKind::Block(inner) => {
                scopes.push(HashMap::new());
                self.resolve_block(inner, scopes, ctx);
                scopes.pop();
            }
            ExprKind::Member { obj, .. } => self.resolve_expr(obj, scopes, ctx),
            ExprKind::Tuple(elems) | ExprKind::List(elems) => {
                for e in elems {
                    self.resolve_expr(e, scopes, ctx);
                }
            }
            ExprKind::Record(fields) => {
                for f in fields {
                    self.resolve_expr(&mut f.value, scopes, ctx);
                }
            }
            ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Error => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;
    use crate::parser::parse;

    /// 测试辅助：把块项当表达式（绑定取它的右边）。
    trait ItemExpr {
        fn expr(&self) -> &Expr;
    }

    impl ItemExpr for BlockItem {
        fn expr(&self) -> &Expr {
            match self {
                BlockItem::Expr(e) => e,
                BlockItem::Let(l) => &l.init,
            }
        }
    }

    fn resolved(src: &str) -> (Program, Resolution) {
        let (tokens, _) = lex(src);
        let (mut program, diags) = parse(tokens);
        assert!(diags.is_empty(), "{diags:#?}");
        let resolution = resolve(&mut program);
        (program, resolution)
    }

    fn codes_of(src: &str) -> Vec<&'static str> {
        resolved(src).1.diagnostics.iter().map(|d| d.code).collect()
    }

    /// 收集表达式里所有 `Var`，按出现顺序。
    fn vars(e: &Expr, out: &mut Vec<Var>) {
        match &e.kind {
            ExprKind::Var(v) => out.push(*v),
            ExprKind::Unary { operand, .. } => vars(operand, out),
            ExprKind::Binary { lhs, rhs, .. } => {
                vars(lhs, out);
                vars(rhs, out);
            }
            ExprKind::Call { callee, args } => {
                vars(callee, out);
                args.iter().for_each(|a| vars(a, out));
            }
            ExprKind::If { cond, then, else_ } => {
                vars(cond, out);
                block_vars(then, out);
                if let Some(b) = else_ {
                    block_vars(b, out);
                }
            }
            ExprKind::Lambda { body, .. } => block_vars(body, out),
            ExprKind::Block(b) => block_vars(b, out),
            ExprKind::Member { obj, .. } => vars(obj, out),
            ExprKind::Name(_) => panic!("unresolved name left behind: {e:?}"),
            _ => {}
        }
    }

    fn block_vars(b: &Block, out: &mut Vec<Var>) {
        for item in &b.items {
            match item {
                BlockItem::Let(l) => vars(&l.init, out),
                BlockItem::Expr(e) => vars(e, out),
            }
        }
    }

    #[test]
    fn params_locals_and_recursion_get_stable_ids() {
        let (program, r) =
            resolved("fact: (n: Int) -> Int =\n    if n <= 1: 1 else: n * fact(n - 1)\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        assert_eq!(
            r.locals[n.0],
            LocalDecl {
                name: "n".into(),
                span: Span::new(7, 8),
                kind: LocalKind::Param {
                    decl: DefId(0),
                    index: 0
                }
            }
        );
        let mut found = Vec::new();
        vars(f.body.items[0].expr(), &mut found);
        assert_eq!(
            found,
            vec![
                Var::Local(n),
                Var::Local(n),
                Var::Top(DefId(0)),
                Var::Local(n)
            ]
        );
    }

    #[test]
    fn lets_get_ids_in_order() {
        let (program, r) =
            resolved("f: (a: Int) -> Int =\n    b: Int = a\n    c: Int = b\n    a + b + c\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let a = f.params[0].local.unwrap();
        let [BlockItem::Let(b), BlockItem::Let(c), BlockItem::Expr(e)] = &f.body.items[..] else {
            panic!()
        };
        assert_eq!(
            (a, b.local.unwrap(), c.local.unwrap()),
            (LocalId(0), LocalId(1), LocalId(2))
        );
        let mut found = Vec::new();
        vars(e, &mut found);
        assert_eq!(
            found,
            vec![
                Var::Local(LocalId(0)),
                Var::Local(LocalId(1)),
                Var::Local(LocalId(2))
            ]
        );
        assert!(r.diagnostics.is_empty());
    }

    #[test]
    fn top_level_binding_block_has_a_local_scope() {
        let (program, r) = resolved("x: Int =\n    y: Int = 1\n    y + 1\nmain: () -> Int = x\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Binding(binding) = &program.decls[0].kind else {
            panic!()
        };
        let [BlockItem::Let(y), BlockItem::Expr(result)] = &binding.init.items[..] else {
            panic!()
        };
        let mut found = Vec::new();
        vars(result, &mut found);
        assert_eq!(found, vec![Var::Local(y.local.unwrap())]);
    }

    #[test]
    fn undefined_name_has_its_span() {
        let (program, r) = resolved("f: () -> Int = x\n");
        assert_eq!(codes_of("f: () -> Int = x\n"), vec![codes::UNDEFINED_NAME]);
        assert_eq!(r.diagnostics[0].span, Some(Span::new(15, 16)));
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(f.body.items[0].expr().kind, ExprKind::Error));
        // 大写开头的未定义名字多半是构造器：给 help
        assert!(r.diagnostics[0].help.is_none());
        let (_, r) = resolved("f: () -> Int = None\n");
        assert!(r.diagnostics[0]
            .help
            .as_deref()
            .unwrap_or("")
            .contains("构造器"));
    }

    #[test]
    fn duplicate_definitions() {
        let (_, r) = resolved("f: () -> Int = 1\nf: () -> Int = 2\n");
        assert_eq!(r.diagnostics.len(), 1);
        assert_eq!(r.diagnostics[0].code, codes::DUPLICATE_DEF);
        assert_eq!(r.diagnostics[0].span, Some(Span::new(17, 18)));
        assert_eq!(r.diagnostics[0].labels[0].span, Span::new(0, 1));

        assert_eq!(
            codes_of("f: (x: Int, x: Int) -> Int = x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: (x: Int) -> Int =\n    x: Int = 1\n    x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: () -> Int =\n    x: Int = 1\n    x: Int = 2\n    x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // 不同分支里的同名绑定互不干扰
        let (_, r) = resolved("f: (a: Int) -> Int =\n    if a > 0:\n        y: Int = 1\n        y\n    else:\n        y: Int = 2\n        y\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        // 局部名字遮蔽顶层函数是允许的（局部优先）
        let (_, r) = resolved("g: () -> Int = 1\nf: () -> Int =\n    g: Int = 2\n    g\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
    }

    #[test]
    fn indirect_top_level_value_cycles_are_rejected() {
        let (_, r) = resolved("a: Int = f()\nf: () -> Int = a\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::FORWARD_REF);
        assert!(r.diagnostics[0].message.contains("a → f → a"));

        let (_, r) = resolved("a: Int = f()\nf: () -> Int = g()\ng: () -> Int = a\n");
        assert!(r.diagnostics[0].message.contains("a → f → g → a"));

        // 不含值绑定的函数递归不是初始化环，仍由正常运行时语义处理。
        let (_, r) = resolved("f: () -> Int = g()\ng: () -> Int = f()\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let (_, r) = resolved("a: Int = 1\nf: () -> Int = a + a\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
    }

    #[test]
    fn lambda_params_and_captures_resolve_in_lexical_scope() {
        let (program, r) = resolved(
            "make: (n: Int) -> (Int) -> Int =\n    (x):\n        y: Int = n + x\n        y * 2\nmain: () -> Int = make(1)(2)\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        let [BlockItem::Expr(lambda)] = &f.body.items[..] else {
            panic!()
        };
        let ExprKind::Lambda { params, body } = &lambda.kind else {
            panic!()
        };
        let x = params[0].local.unwrap();
        assert_eq!(r.locals[x.0].kind, LocalKind::LambdaParam);
        let [BlockItem::Let(y), BlockItem::Expr(result)] = &body.items[..] else {
            panic!()
        };
        // lambda 体同时看到参数 x、外层参数 n 与自己的绑定 y（词法作用域）
        let mut found = Vec::new();
        vars(&y.init, &mut found);
        assert_eq!(found, vec![Var::Local(n), Var::Local(x)]);
        let mut found = Vec::new();
        vars(result, &mut found);
        assert_eq!(found, vec![Var::Local(y.local.unwrap())]);
    }

    #[test]
    fn lambda_does_not_shadow_visible_names() {
        // MVP 限制：lambda 参数与体内绑定不能遮蔽任何可见名字（与嵌套块一致）
        assert_eq!(
            codes_of("f: (x: Int) -> Int = (x): x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        assert_eq!(
            codes_of("f: (x: Int) -> Int =\n    (y):\n        x: Int = 1\n        y\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // lambda 的参数互相重名也不行
        assert_eq!(
            codes_of("f: (Int, Int) -> Int = (x, x): x\n"),
            vec![codes::DUPLICATE_DEF]
        );
        // 两个并列 lambda 的作用域互不影响
        let (_, r) =
            resolved("f: () -> (Int) -> Int =\n    g: (Int) -> Int = (x): x\n    (y): y\n");
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
    }

    #[test]
    fn lambda_bodies_follow_top_level_rules() {
        // lambda 体里的名字走同一套规则：未定义、顶层值前向引用都照样报
        assert_eq!(
            codes_of("f: () -> (Int) -> Int = (x): nope\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> (Int) -> Int = (x): v\nv: Int = 1\n"),
            vec![codes::FORWARD_REF]
        );
        // 顶层函数在 lambda 里作值：允许（函数可以前向引用）
        assert!(codes_of("f: () -> (Int) -> Int = (x): g(x)\ng: (x: Int) -> Int = x\n").is_empty());
        // lambda 体经顶层值形成的求值环也会被拒绝
        let (_, r) = resolved("a: (Int) -> Int = (x): a(x)\n");
        assert_eq!(r.diagnostics.len(), 1, "{:#?}", r.diagnostics);
        assert_eq!(r.diagnostics[0].code, codes::FORWARD_REF);
        // M3a 刻意保守：即使 lambda 延迟执行，也把它纳入值环分析；spec 记录了替代写法。
        assert_eq!(
            codes_of(
                "f: (Int) -> Int = (x): if x == 0: 0 else: g(x - 1)\ng: (x: Int) -> Int = f(x)\n"
            ),
            vec![codes::FORWARD_REF]
        );
    }

    #[test]
    fn names_inside_data_literals_resolve() {
        // 名字解析递归进 tuple / list / record 字面量与插值；未定义名字照样报
        assert_eq!(
            codes_of("f: () -> (Int, Int) = (x, 1)\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> [Int] = [1, x]\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> {x: Int} = {x: nope}\n"),
            vec![codes::UNDEFINED_NAME]
        );
        assert_eq!(
            codes_of("f: () -> String = \"{nope}\"\n"),
            vec![codes::UNDEFINED_NAME]
        );
        // 数据字面量里的绑定与捕获：lambda 捕获经 record 字段传递
        let (program, r) = resolved(
            "make: (n: Int) -> {f: (Int) -> Int} = {f: (x): x + n}\nmain: () -> Int = make(1).f(2)\n",
        );
        assert!(r.diagnostics.is_empty(), "{:#?}", r.diagnostics);
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let n = f.params[0].local.unwrap();
        let [BlockItem::Expr(record)] = &f.body.items[..] else {
            panic!()
        };
        let ExprKind::Record(fields) = &record.kind else {
            panic!()
        };
        let ExprKind::Lambda { body, .. } = &fields[0].value.kind else {
            panic!()
        };
        let mut found = Vec::new();
        vars(body.items[0].expr(), &mut found);
        assert_eq!(found, vec![Var::Local(LocalId(1)), Var::Local(n)]);
    }

    #[test]
    fn forward_reference_rules() {
        assert_eq!(
            codes_of("a: Int = b\nb: Int = 1\n"),
            vec![codes::FORWARD_REF]
        );
        assert_eq!(
            codes_of("f: () -> Int = v\nv: Int = 1\n"),
            vec![codes::FORWARD_REF]
        );
        assert_eq!(codes_of("a: Int = a\n"), vec![codes::FORWARD_REF]);
        assert!(codes_of("f: () -> Int = g()\ng: () -> Int = 1\n").is_empty());
        assert!(codes_of("v: Int = 1\nf: () -> Int = v\n").is_empty());
        let (_, r) = resolved("a: Int = b\nb: Int = 1\n");
        assert_eq!(r.diagnostics[0].span, Some(Span::new(9, 10)));
    }
}
