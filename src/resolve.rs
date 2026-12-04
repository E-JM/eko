//! 名称解析：在类型检查之前把 `Name` 原地改写成 `Var`，并给参数与局部绑定分配稳定的
//! `LocalId`。检查重复定义、未定义名字与前向引用规则：
//!
//! - 函数可以前向引用（递归、互相调用都合法，json.eko 有先例）；
//! - 顶层**值**不能前向引用（含函数体里引用后面的值）：NOTES.md 未决，先不开放；
//! - 同一函数内不允许重复定义（参数、局部绑定，含嵌套块）——这是 MVP 编译器限制，
//!   设计里还没有局部遮蔽规则，见 spec/mvp.md。

use std::collections::HashMap;

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::span::Span;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalKind {
    Param { decl: DefId, index: usize },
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
    res
}

fn lookup_local(scopes: &Scopes, name: &str) -> Option<LocalId> {
    scopes
        .iter()
        .rev()
        .find_map(|scope| scope.get(name))
        .copied()
}

impl Resolution {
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
