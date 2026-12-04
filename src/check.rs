//! 显式类型检查。入口分 `infer`（推导）与 `check`（按期望类型检查）两层；MVP 的 check
//! 只做类型相等，但 if / 块在 check 位按期望类型分派，后续加入上行与推断时不必改结构。
//!
//! 所有用户错误在这里都是 `Diagnostic`；类型已报错的子树返回 `Type::Error`，不再级联。

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::resolve::Resolution;
use crate::span::Span;
use crate::types::{Effect, Type};

/// 顶层声明的类型；下标即 `DefId`。函数是 `Type::Fn`（参数、返回类型、效应——M3a 恒为纯），
/// 值绑定是它的注解类型（可以是函数类型）。
struct Sig(Type);

pub fn check(program: &Program, resolution: &Resolution) -> Vec<Diagnostic> {
    let mut checker = Checker {
        decls: &program.decls,
        local_types: vec![Type::Error; resolution.locals.len()],
        sigs: Vec::with_capacity(program.decls.len()),
        diagnostics: Vec::new(),
    };
    // 第一遍：签名。每个签名只解析一次，类型名错误只报一次。
    for decl in &program.decls {
        let ty = match &decl.kind {
            DeclKind::Func(f) => Type::Fn {
                params: f
                    .params
                    .iter()
                    .map(|p| checker.resolve_type(&p.ty))
                    .collect(),
                ret: Box::new(checker.resolve_type(&f.ret)),
                effect: Effect::PURE,
            },
            DeclKind::Binding(b) => checker.resolve_type(&b.ty),
            DeclKind::Error => Type::Error,
        };
        checker.sigs.push(Sig(ty));
    }
    // 第二遍：函数体按声明的返回类型检查，顶层绑定的右边按注解检查。
    for (i, decl) in program.decls.iter().enumerate() {
        match &decl.kind {
            DeclKind::Func(f) => {
                let sig = checker.sigs[i].0.clone();
                let Type::Fn { params, ret, .. } = &sig else {
                    continue;
                };
                for (p, ty) in f.params.iter().zip(params) {
                    if let Some(local) = p.local {
                        checker.local_types[local.0].clone_from(ty);
                    }
                }
                checker.block(&f.body, Some(ret.as_ref()));
            }
            DeclKind::Binding(b) => {
                let ty = checker.sigs[i].0.clone();
                checker.block(&b.init, Some(&ty));
            }
            DeclKind::Error => {}
        }
    }
    checker.diagnostics
}

struct Checker<'a> {
    decls: &'a [Decl],
    /// `LocalId` → 类型。参数在进入函数时填，绑定在检查右边之后填。
    local_types: Vec<Type>,
    sigs: Vec<Sig>,
    diagnostics: Vec<Diagnostic>,
}

impl Checker<'_> {
    fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::error(code, span, message));
    }

    fn unsupported(&mut self, span: Span, feature: impl AsRef<str>) {
        self.error(
            codes::UNSUPPORTED,
            span,
            format!("{}：尚未支持（见 spec/mvp.md）", feature.as_ref()),
        );
    }

    /// 表面类型 → 内部类型。parser 已经报过的 `Error` 这里不再报。
    fn resolve_type(&mut self, ann: &crate::ast::Type) -> Type {
        match &ann.kind {
            TypeKind::Name(name) => match name.name.as_str() {
                "Int" => Type::Int,
                "Bool" => Type::Bool,
                "String" => Type::Str,
                "Char" => {
                    self.unsupported(ann.span, "Char 类型");
                    Type::Error
                }
                other => {
                    self.error(
                        codes::UNKNOWN_TYPE,
                        ann.span,
                        format!("未知类型 `{other}`（MVP 只有 Int、Bool、String、()）"),
                    );
                    Type::Error
                }
            },
            TypeKind::Unit => Type::Unit,
            TypeKind::Fn { params, ret, arrow } => {
                // 表面箭头先映射成统一效应，再决定怎么报：非纯箭头归 M4 / M7。
                // 纯函数类型是普通的值类型，可以出现在参数与绑定注解里（M3a）。
                let effect = arrow.map(|a| a.effect()).unwrap_or(Effect::PURE);
                if effect != Effect::PURE {
                    self.unsupported(
                        ann.span,
                        format!(
                            "效应箭头 `{}`（M4 / M7）",
                            arrow.map(|a| format!("{a}")).unwrap_or_default()
                        ),
                    );
                    return Type::Error;
                }
                let Some(ret) = ret else {
                    self.unsupported(ann.span, "缺少 `->` 与返回类型的函数类型");
                    return Type::Error;
                };
                Type::Fn {
                    params: params.iter().map(|p| self.resolve_type(&p.ty)).collect(),
                    ret: Box::new(self.resolve_type(ret)),
                    effect: Effect::PURE,
                }
            }
            TypeKind::App { head, .. } => {
                self.unsupported(ann.span, format!("泛型类型 `{}`", head.name));
                Type::Error
            }
            TypeKind::List(_) | TypeKind::Tuple(_) | TypeKind::Error => Type::Error,
        }
    }

    /// 检查一个块。`expected` 为 `None` 时推导最后一个表达式的类型（推断位），
    /// 为 `Some` 时按它检查（检查位）。返回块的类型。
    fn block(&mut self, block: &Block, expected: Option<&Type>) -> Type {
        let last = block.items.len().checked_sub(1);
        for (i, item) in block.items.iter().enumerate() {
            let is_last = Some(i) == last;
            match item {
                BlockItem::Let(l) => self.check_let(l),
                BlockItem::Expr(e) if !is_last => {
                    // 表达式语句：parser 已报 E4001，这里只继续找里面的类型错误。
                    self.infer(e);
                }
                BlockItem::Expr(e) => {
                    if let Some(t) = expected {
                        self.check(e, t);
                    } else {
                        return self.infer(e);
                    }
                }
            }
        }
        expected.cloned().unwrap_or(Type::Error)
    }

    fn check_let(&mut self, l: &Let) {
        let ty = self.resolve_type(&l.ty);
        self.check(&l.init, &ty);
        if let Some(local) = l.local {
            self.local_types[local.0] = ty;
        }
    }

    /// 检查位：按期望类型检查表达式。
    fn check(&mut self, expr: &Expr, expected: &Type) {
        match &expr.kind {
            ExprKind::If { cond, then, else_ } => {
                self.check_if(expr.span, cond, then, else_.as_ref(), expected);
            }
            ExprKind::Block(b) => {
                self.block(b, Some(expected));
            }
            ExprKind::Lambda { params, body } => {
                self.check_lambda(expr.span, params, body, expected);
            }
            _ => {
                let actual = self.infer(expr);
                self.expect_type(&actual, expected, expr.span, "这个表达式");
            }
        }
    }

    /// lambda 只在检查位有意义：参数类型逐个取自期望的函数类型（M3a 不做 HM，不猜类型）。
    fn check_lambda(&mut self, span: Span, params: &[LambdaParam], body: &Block, expected: &Type) {
        let Type::Fn {
            params: expected_params,
            ret,
            ..
        } = expected
        else {
            if *expected != Type::Error {
                self.error(
                    codes::TYPE_MISMATCH,
                    span,
                    format!("lambda 需要函数类型，期望 `{expected}`"),
                );
            }
            return;
        };
        if params.len() != expected_params.len() {
            self.error(
                codes::ARITY,
                span,
                format!(
                    "lambda 有 {} 个参数，期望的函数类型 `{expected}` 需要 {} 个",
                    params.len(),
                    expected_params.len()
                ),
            );
        }
        for (param, ty) in params.iter().zip(expected_params) {
            if let Some(local) = param.local {
                self.local_types[local.0] = ty.clone();
            }
        }
        self.block(body, Some(ret));
    }

    /// 两个分支先各按推断位检查并要求类型一致，再与期望类型比对（MVP 没有推断，
    /// 所以等价于按期望类型检查每个分支，但“分支类型不同”能单独报出来）。返回 if 的类型。
    fn check_if(
        &mut self,
        span: Span,
        cond: &Expr,
        then: &Block,
        else_: Option<&Block>,
        expected: &Type,
    ) -> Type {
        let cond_ty = self.infer(cond);
        self.expect_type(&cond_ty, &Type::Bool, cond.span, "if 条件");
        if matches!(expected, Type::Fn { .. }) {
            // 期望是函数类型时，分支可能是 lambda（推断位不接受 lambda），两个分支都按期望类型检查。
            self.block(then, Some(expected));
            match else_ {
                Some(else_block) => {
                    self.block(else_block, Some(expected));
                }
                None => self.expect_type(&Type::Unit, expected, span, "没有 else 的 if 表达式"),
            }
            return expected.clone();
        }
        let then_ty = self.block(then, None);
        let Some(else_block) = else_ else {
            // 没有 else：整个 if 是 `()`。
            if *expected == Type::Error || *expected == Type::Unit {
                if then_ty != Type::Error && then_ty != Type::Unit {
                    self.error(
                        codes::TYPE_MISMATCH,
                        then.span,
                        format!(
                            "没有 else 的 if 类型为 `()`，但分支的类型是 `{then_ty}`（值被丢弃）"
                        ),
                    );
                }
            } else {
                self.expect_type(&Type::Unit, expected, span, "没有 else 的 if 表达式");
            }
            return Type::Unit;
        };
        let else_ty = self.block(else_block, None);
        if then_ty == Type::Error || else_ty == Type::Error {
            return Type::Error;
        }
        if then_ty != else_ty {
            let diag = Diagnostic::error(codes::BRANCH_MISMATCH, span, "if 两个分支类型不同")
                .with_label(then.span, format!("这个分支是 `{then_ty}`"))
                .with_label(else_block.span, format!("这个分支是 `{else_ty}`"));
            self.diagnostics.push(diag);
            return Type::Error;
        }
        self.expect_type(&then_ty, expected, span, "if 表达式");
        then_ty
    }

    /// 推断位：推导表达式的类型。
    fn infer(&mut self, expr: &Expr) -> Type {
        match &expr.kind {
            ExprKind::Lit(Lit::Int(_)) => Type::Int,
            ExprKind::Lit(Lit::Bool(_)) => Type::Bool,
            ExprKind::Lit(Lit::Unit) => Type::Unit,
            ExprKind::Lit(Lit::Str(parts)) => {
                if parts.iter().any(|p| matches!(p, StrPart::Interp(_))) {
                    self.unsupported(expr.span, "字符串插值的求值");
                    return Type::Error;
                }
                Type::Str
            }
            ExprKind::Lit(Lit::Char(_)) => {
                self.unsupported(expr.span, "Char 字面量");
                Type::Error
            }
            ExprKind::Name(_) | ExprKind::Error => Type::Error,
            // 顶层函数与顶层值一样可以作为值使用（M3a）。
            ExprKind::Var(Var::Top(def)) => self.sigs[def.0].0.clone(),
            ExprKind::Lambda { .. } => {
                let diag = Diagnostic::error(
                    codes::LAMBDA_NO_TYPE,
                    expr.span,
                    "推断不出 lambda 的类型：参数类型只能来自期望的函数类型",
                )
                .with_help(
                    "给绑定写函数类型注解（`f: (Int) -> Int = (x): …`），或把 lambda 传给参数类型已知的函数",
                );
                self.diagnostics.push(diag);
                Type::Error
            }
            ExprKind::Var(Var::Local(id)) => self.local_types[id.0].clone(),
            ExprKind::Unary {
                op: UnaryOp::Neg,
                operand,
            } => {
                let t = self.infer(operand);
                self.expect_type(&t, &Type::Int, operand.span, "一元 `-` 的操作数");
                Type::Int
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(expr.span, *op, lhs, rhs),
            ExprKind::Call { callee, args } => self.call(expr.span, callee, args),
            ExprKind::If { cond, then, else_ } => {
                self.check_if(expr.span, cond, then, else_.as_ref(), &Type::Error)
            }
            ExprKind::Block(b) => self.block(b, None),
            ExprKind::Member { .. } => {
                self.unsupported(expr.span, "字段访问 / 方法调用 `.`（UFCS）");
                Type::Error
            }
        }
    }

    fn binary(&mut self, span: Span, op: BinaryOp, lhs: &Expr, rhs: &Expr) -> Type {
        let symbol = op.symbol();
        match op {
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                self.expect_type(&lt, &Type::Int, lhs.span, format!("`{symbol}` 的左操作数"));
                self.expect_type(&rt, &Type::Int, rhs.span, format!("`{symbol}` 的右操作数"));
                Type::Int
            }
            BinaryOp::Div | BinaryOp::Rem | BinaryOp::Pow => {
                self.infer(lhs);
                self.infer(rhs);
                self.unsupported(span, format!("运算符 `{symbol}`"));
                Type::Error
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                self.same_operands(span, symbol, &lt, &rt);
                if lt == rt && matches!(lt, Type::Fn { .. }) {
                    // 只有两边同为函数类型才报函数相等未支持；Fn == Int 只报类型不同，
                    // 避免同一位置同时产生 E3001 与 E4001。
                    self.unsupported(span, "函数值的相等比较（设计未定义函数相等）");
                }
                Type::Bool
            }
            BinaryOp::Lt | BinaryOp::Gt | BinaryOp::Le | BinaryOp::Ge => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                for (t, at, side) in [(&lt, lhs.span, "左"), (&rt, rhs.span, "右")] {
                    if *t != Type::Error && *t != Type::Int && *t != Type::Str {
                        self.error(
                            codes::TYPE_MISMATCH,
                            at,
                            format!("`{symbol}` 的{side}操作数应为 Int 或 String，得到 `{t}`"),
                        );
                    }
                }
                self.same_operands(span, symbol, &lt, &rt);
                Type::Bool
            }
            BinaryOp::And | BinaryOp::Or => {
                let lt = self.infer(lhs);
                let rt = self.infer(rhs);
                self.expect_type(&lt, &Type::Bool, lhs.span, format!("`{symbol}` 的左操作数"));
                self.expect_type(&rt, &Type::Bool, rhs.span, format!("`{symbol}` 的右操作数"));
                Type::Bool
            }
        }
    }

    fn same_operands(&mut self, span: Span, symbol: &str, lt: &Type, rt: &Type) {
        if *lt != Type::Error && *rt != Type::Error && lt != rt {
            self.error(
                codes::TYPE_MISMATCH,
                span,
                format!("`{symbol}` 两边类型不同：`{lt}` 与 `{rt}`"),
            );
        }
    }

    /// 调用：顶层函数的直接调用与函数值的间接调用用同一套参数检查；区别只在 lower
    /// 发 `Call` 还是 `CallIndirect`。
    fn call(&mut self, span: Span, callee: &Expr, args: &[Expr]) -> Type {
        let direct_name = match callee.kind {
            ExprKind::Var(Var::Top(def)) if matches!(self.decls[def.0].kind, DeclKind::Func(_)) => {
                Some(self.decls[def.0].name.name.clone())
            }
            _ => None,
        };
        let callee_ty = self.infer(callee);
        let Type::Fn { params, ret, .. } = callee_ty else {
            if callee_ty != Type::Error {
                self.error(
                    codes::NOT_CALLABLE,
                    callee.span,
                    format!("`{callee_ty}` 不是函数，不能调用"),
                );
            }
            return Type::Error;
        };
        if args.len() != params.len() {
            let args_span = args
                .first()
                .map_or(span, |a| a.span)
                .to(args.last().map_or(span, |a| a.span));
            let what = match &direct_name {
                Some(name) => format!("函数 `{name}`"),
                None => "函数值".to_string(),
            };
            self.error(
                codes::ARITY,
                args_span,
                format!(
                    "{what} 需要 {} 个参数，得到 {} 个",
                    params.len(),
                    args.len()
                ),
            );
        }
        for (arg, param_ty) in args.iter().zip(&params) {
            self.check(arg, param_ty);
        }
        // 多出来的实参没有参数类型可对，但里面的错误（未定义、类型不符）仍要报。
        for extra in args.iter().skip(params.len()) {
            self.infer(extra);
        }
        *ret
    }

    fn expect_type(&mut self, actual: &Type, expected: &Type, span: Span, what: impl AsRef<str>) {
        if *actual == Type::Error || *expected == Type::Error || actual == expected {
            return;
        }
        self.error(
            codes::TYPE_MISMATCH,
            span,
            format!("{}需要 `{expected}`，得到 `{actual}`", what.as_ref()),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::has_errors;
    use crate::lexer::lex;
    use crate::parser::parse;
    use crate::resolve::resolve;

    /// 走完整前端（词法 → 语法 → 名称解析 → 类型检查），返回全部诊断。
    fn full_check(src: &str) -> Vec<Diagnostic> {
        let (tokens, mut diags) = lex(src);
        let (mut program, parse_diags) = parse(tokens);
        diags.extend(parse_diags);
        if has_errors(&diags) {
            return diags;
        }
        let resolution = resolve(&mut program);
        diags.extend(resolution.diagnostics.iter().cloned());
        diags.extend(check(&program, &resolution));
        diags
    }

    fn codes(src: &str) -> Vec<&'static str> {
        full_check(src).iter().map(|d| d.code).collect()
    }

    #[test]
    fn accepts_the_mvp_subset() {
        let src = "\
double: (x: Int) -> Int = x * 2
big: Int = 9223372036854775807
factorial: (n: Int) -> Int =
    if n <= 1: 1 else: n * factorial(n - 1)
max: (a: Int, b: Int) -> Int = if a > b: a else: b
classify: (n: Int) -> String =
    if n < 0: \"negative\" else: if n == 0: \"zero\" else: \"positive\"
sign: (n: Int) -> Int =
    r: Int = if n > 0: 1 else: 0 - 1
    r * 100
show: (b: Bool) -> String = if b: \"yes\" else: \"no\"
log: (a: Bool, b: Bool) -> Bool = a && b || a == b
noop: () -> () =
    if True: ()
main: () -> Int = double(21) + factorial(3) * max(big, -1) - -3
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn rejects_type_errors_before_codegen() {
        let cases: Vec<(&str, &str)> = vec![
            (
                "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(True)\n",
                "E3001",
            ),
            (
                "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(1, 2)\n",
                "E3003",
            ),
            (
                "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double()\n",
                "E3003",
            ),
            ("f: () -> Int = True\n", "E3001"),
            ("f: () -> Int = if 1: 2 else: 3\n", "E3001"),
            ("f: () -> Int = if True: 2 else: \"a\"\n", "E3005"),
            ("f: () -> Int = 1 + True\n", "E3001"),
            ("f: () -> Int = -\"a\"\n", "E3001"),
            ("f: () -> Int = \"a\" == 1\n", "E3001"),
            ("f: () -> Bool = True < False\n", "E3001"),
            ("f: () -> Bool = 1 < \"a\"\n", "E3001"),
            ("f: () -> Bool = True && 1\n", "E3001"),
            ("f: () -> Int =\n    x: Int = \"s\"\n    x\n", "E3001"),
            ("f: () -> Int =\n    x: Int = 1\n    \"s\"\n", "E3001"),
            ("f: () -> () =\n    if True: 1\n", "E3001"),
            ("f: () -> Int = if True: 1\n", "E3001"),
            ("f: (x: Int) -> Int = x\nmain: () -> Int = 1(2)\n", "E3004"),
            ("f: (x: Int) -> Int = x\nmain: () -> Int = x\n", "E2002"),
        ];
        for (src, code) in cases {
            let diags = full_check(src);
            assert!(!diags.is_empty(), "{src}");
            assert!(diags.iter().all(|d| d.code == code), "{src}: {diags:#?}");
            assert!(
                diags.iter().all(|d| d.span.is_some()),
                "{src}: 每条诊断都要有位置"
            );
        }
    }

    #[test]
    fn error_spans_point_at_the_offending_expression() {
        let d = full_check("double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(True)\n");
        assert_eq!(d[0].span, Some(Span::new(57, 61)));

        let d = full_check("f: () -> Int = 1 + True\n");
        assert_eq!(d[0].span, Some(Span::new(19, 23)));
        assert_eq!(d[0].message, "`+` 的右操作数需要 `Int`，得到 `Bool`");

        let d = full_check("f: () -> Int = if True: 2 else: \"a\"\n");
        assert_eq!(d[0].code, codes::BRANCH_MISMATCH);
        assert_eq!(d[0].labels.len(), 2);
        let d = full_check("f: () -> Int = if True: \"a\" else: \"b\"\n");
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::TYPE_MISMATCH, Some(Span::new(15, 37)))
        );

        let d = full_check("double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(1, 2)\n");
        assert_eq!(d[0].span, Some(Span::new(57, 61)));
    }

    #[test]
    fn extra_arguments_are_still_checked_for_independent_errors() {
        let diags = full_check("f: (x: Int) -> Int = x\nmain: () -> Int = f(1, True + 1)\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::ARITY, codes::TYPE_MISMATCH],
            "{diags:#?}"
        );
    }

    #[test]
    fn unsupported_features_are_explicit_not_misparsed() {
        let cases: Vec<(&str, &str)> = vec![
            ("f: (a: Int, b: Int) -> Int = a / b\n", "/"),
            ("f: (a: Int) -> Int = a % 2\n", "%"),
            ("f: (a: Int) -> Int = a ^ 2\n", "^"),
            ("f: () -> Int = \"{f()}\"\n", "插值"),
            ("f: (s: String) -> Int = s.length()\n", "UFCS"),
            ("f: () -> Int = 'a'\n", "Char"),
            ("f: (c: Char) -> Int = 1\n", "Char"),
            ("f: (o: Option Int) -> Int = 1\n", "Option"),
            ("f: (xs: [Int]) -> Int = 1\n", "list"),
            ("f: (p: Point) -> Int = 1\n", "未知类型 `Point`"),
            (
                "f: () -> Int =\n    x: Int = 1\n    x\n    2\n",
                "表达式语句",
            ),
            // 非纯函数箭头仍然拒绝（纯函数类型已支持，见 function_types_and_lambdas）
            ("f: (g: (Int) ~> Int) -> Int = 1\n", "效应箭头"),
            (
                "f: (g: (Int) -> Int) -> Int = if g == g: 1 else: 2\n",
                "函数值的相等比较",
            ),
        ];
        for (src, needle) in cases {
            let diags = full_check(src);
            assert!(!diags.is_empty(), "{src}");
            assert!(
                diags
                    .iter()
                    .all(|d| d.code == codes::UNSUPPORTED || d.code == codes::UNKNOWN_TYPE),
                "{src}: {diags:#?}"
            );
            assert!(
                diags.iter().any(|d| d.message.contains(needle)),
                "{src}: {diags:#?}"
            );
        }
    }

    #[test]
    fn function_types_and_lambdas() {
        // 接受：函数类型出现在参数与绑定注解；lambda 以期望函数类型确定参数类型；
        // 顶层函数作为值；函数值被调用；闭包捕获；返回闭包；嵌套闭包；if 分支里的 lambda。
        let src = "\
apply: (f: (Int) -> Int, x: Int) -> Int = f(x)
double: (x: Int) -> Int = x * 2
square: (Int) -> Int = (x): x * x
make_adder: (n: Int) -> (Int) -> Int =
    (x): x + n
compose: (f: (Int) -> Int, g: (Int) -> Int) -> (Int) -> Int =
    (x): f(g(x))
twice: (f: (Int) -> Int) -> (Int) -> Int =
    (x): f(f(x))
choose: (b: Bool) -> (Int) -> Int =
    if b: (x): x + 1 else: (x): x * 2
main: () -> Int =
    add2: (Int) -> Int = make_adder(2)
    apply((n): n * 2, 21) + apply(double, 1) + square(3) + add2(compose(double, add2)(1)) + twice(square)(2) + choose(True)(1)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));

        // 拒绝：每种错误都有指定诊断，不猜类型、不静默
        let cases: Vec<(&str, &str)> = vec![
            // lambda 缺乏期望类型：推断位明确拒绝（E3006），不猜类型
            ("f: () -> Int = if True: (x): x else: 1\n", "E3006"),
            ("f: () -> Int = ((x): x)(1)\n", "E3006"),
            ("f: () -> Int = if ((x): x)(1) > 0: 1 else: 2\n", "E3006"),
            // 期望类型不是函数类型
            ("f: () -> Int = (x): x + 1\n", "E3001"),
            ("f: () -> Int =\n    g: Int = (x): x\n    1\n", "E3001"),
            ("f: (x: Int) -> Int = (y): y\n", "E3001"),
            // lambda 参数个数与期望函数类型不符
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((a, b): a + b, 1)\n", "E3003"),
            ("f: (Int) -> Int = (): 1\n", "E3003"),
            // lambda 体按期望返回类型检查
            ("f: (Int) -> Int = (x): \"s\"\n", "E3001"),
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((n): n + True, 1)\n", "E3001"),
            // 通过函数值调用：参数个数与类型
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(x, 1)\n", "E3003"),
            ("apply: (f: (Int) -> Int, x: Int) -> Int = f(\"s\")\n", "E3001"),
            // 函数类型的值绑定右边不是函数
            ("f: (Int) -> Int = 1\n", "E3001"),
            // `(x)` 是类型位：x 未绑定（types.eko：`f: (x) -> Int = x + 1` 是错误）
            ("f: (x) -> Int = x\n", "E3002"),
            // 函数值不能比较相等（设计未定义）
            ("f: (g: (Int) -> Int) -> Bool = g == g\n", "E4001"),
            // 非纯函数箭头继续拒绝
            ("f: (g: (Int) !-> Int) -> Int = 1\n", "E4001"),
            ("f: ((Int) ?-> Int) -> Int = 1\n", "E4001"),
        ];
        for (src, code) in cases {
            let diags = full_check(src);
            assert!(
                diags.iter().any(|d| d.code == code),
                "{src}: 期望 {code}，得到 {diags:#?}"
            );
        }

        // `f: (x) -> Int = x`：x 同时是未定义名字（E2002）与未知类型（E3002）
        let diags = full_check("f: (x) -> Int = x\n");
        assert!(
            diags.iter().any(|d| d.code == "E2002") && diags.iter().any(|d| d.code == "E3002"),
            "{diags:#?}"
        );
    }

    #[test]
    fn function_type_value_binding_vs_function_declaration() {
        // 无名参数 + 箭头 = 函数类型的值绑定；命名参数（或无参）= 函数声明。两者可以互相调用。
        let src = "\
f: (Int) -> Int = (x): x + 1
g: (x: Int) -> Int = f(x)
main: () -> Int = g(1) + f(1)
";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
        // 绑定类型的函数值也可以作为 main 的返回（入口仍要求是函数声明，见 driver）
        let src = "main: () -> (Int) -> Int = (x): x\n";
        assert_eq!(codes(src), Vec::<&str>::new(), "{:#?}", full_check(src));
    }

    #[test]
    fn cascades_are_suppressed_after_an_error() {
        // 参数类型报错后，函数体里对它的运算不再重复报
        let diags = full_check("f: (x: Foo) -> Int = x + 1\n");
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, codes::UNKNOWN_TYPE);
        // 分支类型错误只报一次
        let diags = full_check("f: () -> Int = if True: 1 else: \"a\"\n");
        assert_eq!(diags.len(), 1);
        // 函数与 Int 比较只报类型不同，不再级联“函数相等未支持”。
        let diags = full_check("f: (g: (Int) -> Int) -> Bool = g == 1\n");
        assert_eq!(
            diags.iter().map(|d| d.code).collect::<Vec<_>>(),
            vec![codes::TYPE_MISMATCH],
            "{diags:#?}"
        );
    }
}
