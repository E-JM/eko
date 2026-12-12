//! 递归下降（声明、类型、块）+ Pratt（表达式）。
//!
//! MVP parser 只接受当前里程碑的文法（M5 起含 `:=`、可省略箭头与返回类型的纯函数、用户泛型
//! `type a b`；M7a 起含 `import`、模块限定类型名，M7c 起含局部 `var` 与赋值，M7d 起含
//! `?` 效应箭头）。认识但不支持的构造给出带位置的 `E4001` 诊断，不悄悄按别的语义解析。
//! 错误恢复以声明 / 行为单位：
//! 每个解析函数要么消费至少一个 token，要么返回后由调用方跳到行尾，任意输入都能终止。

use crate::ast::*;
use crate::diagnostic::{codes, Diagnostic};
use crate::span::Span;
use crate::token::{RawStrPart, Token, TokenKind};

/// 前缀 `-` 的绑定力：比 `*` 紧、比 `^` 松，所以 `-2 ^ 2` 读作 `-(2 ^ 2)`。
const PREFIX_BP: u8 = 11;

/// 表达式 / 类型的最大嵌套深度（AST 深度与 parser 递归层数都受它限制）。
/// 这是 MVP 编译器限制：resolver / checker / lowerer 和 `Box<Expr>` 的 Drop 都是递归的，
/// 不设限会在长左结合链或深嵌套上撑爆 Rust 栈（abort，`catch_unwind` 接不住）。
/// 通过了 parser 的 AST 深度一定不超过它，后续阶段只接收这样的 AST。见 spec/mvp.md。
pub const MAX_NESTING_DEPTH: usize = 200;

pub fn parse(tokens: Vec<Token>) -> (Program, Vec<Diagnostic>) {
    let mut parser = Parser::new(tokens);
    let program = parser.parse_program();
    (program, parser.diagnostics)
}

/// 中缀运算符 → (运算符, 左绑定力, 右绑定力)。左结合右边更大，右结合（`^`）两边相等。
fn infix(kind: &TokenKind) -> Option<(BinaryOp, u8, u8)> {
    use TokenKind::*;
    Some(match kind {
        OrOr => (BinaryOp::Or, 1, 2),
        AndAnd => (BinaryOp::And, 3, 4),
        EqEq => (BinaryOp::Eq, 5, 6),
        NotEq => (BinaryOp::Ne, 5, 6),
        Lt => (BinaryOp::Lt, 5, 6),
        Gt => (BinaryOp::Gt, 5, 6),
        Le => (BinaryOp::Le, 5, 6),
        Ge => (BinaryOp::Ge, 5, 6),
        Plus => (BinaryOp::Add, 7, 8),
        Minus => (BinaryOp::Sub, 7, 8),
        // `++` 与 `+` 同档，左结合（设计未定优先级，见 spec/grammar.md）。
        PlusPlus => (BinaryOp::Concat, 7, 8),
        Star => (BinaryOp::Mul, 9, 10),
        Slash => (BinaryOp::Div, 9, 10),
        Percent => (BinaryOp::Rem, 9, 10),
        Caret => (BinaryOp::Pow, 11, 11),
        _ => return None,
    })
}

/// 表达式树的深度（字面量 / 名字为 1），用显式栈迭代计算：它要量的树可能很深，
/// 自己不能再递归。
fn expr_depth(expr: &Expr) -> u32 {
    let mut max = 0;
    let mut stack = vec![(expr, 1u32)];
    while let Some((e, d)) = stack.pop() {
        max = max.max(d);
        match &e.kind {
            ExprKind::Unary { operand, .. } => stack.push((operand, d + 1)),
            ExprKind::Binary { lhs, rhs, .. } => {
                stack.push((lhs, d + 1));
                stack.push((rhs, d + 1));
            }
            ExprKind::Call { callee, args } => {
                stack.push((callee, d + 1));
                stack.extend(args.iter().map(|a| (a, d + 1)));
            }
            ExprKind::Lambda { body, .. } => {
                stack.extend(block_exprs(body).map(|e| (e, d + 1)));
            }
            ExprKind::If { cond, then, else_ } => {
                stack.push((cond, d + 1));
                stack.extend(block_exprs(then).map(|e| (e, d + 1)));
                if let Some(b) = else_ {
                    stack.extend(block_exprs(b).map(|e| (e, d + 1)));
                }
            }
            ExprKind::Block(b) => stack.extend(block_exprs(b).map(|e| (e, d + 1))),
            ExprKind::Member { obj, .. } => stack.push((obj, d + 1)),
            ExprKind::Index { obj, index } => {
                stack.push((obj, d + 1));
                stack.push((index, d + 1));
            }
            ExprKind::Slice {
                obj, start, end, ..
            } => {
                stack.push((obj, d + 1));
                for bound in start.iter().chain(end.iter()) {
                    stack.push((bound, d + 1));
                }
            }
            ExprKind::Case(case) => {
                if let Some(scrutinee) = &case.scrutinee {
                    stack.push((scrutinee, d + 1));
                }
                for branch in &case.branches {
                    if let Some(guard) = &branch.guard {
                        stack.push((guard, d + 1));
                    }
                    stack.extend(block_exprs(&branch.body).map(|e| (e, d + 1)));
                }
            }
            ExprKind::Tuple(elems) | ExprKind::List(elems) => {
                stack.extend(elems.iter().map(|e| (e, d + 1)));
            }
            ExprKind::Record(fields) => {
                stack.extend(fields.iter().map(|f| (&f.value, d + 1)));
            }
            ExprKind::With { obj, fields } => {
                stack.push((obj, d + 1));
                stack.extend(fields.iter().map(|f| (&f.value, d + 1)));
            }
            ExprKind::Lit(Lit::Str(parts)) => {
                stack.extend(parts.iter().filter_map(|p| match p {
                    StrPart::Interp(inner) => Some((inner.as_ref(), d + 1)),
                    StrPart::Text(_) => None,
                }));
            }
            ExprKind::Lit(_) | ExprKind::Name(_) | ExprKind::Var(_) | ExprKind::Error => {}
        }
    }
    max
}

fn block_exprs(block: &Block) -> impl Iterator<Item = &Expr> {
    block.items.iter().map(|item| match item {
        BlockItem::Let(l) => &l.init,
        BlockItem::Assign(a) => &a.value,
        BlockItem::EarlyReturn(e) => &e.init,
        BlockItem::Expr(e) => e,
    })
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
    /// 当前递归层数（`parse_expr` / `parse_type` / `parse_rhs` 各算一层）。
    depth: usize,
    /// 当前子 parser 的深度预算。字符串插值使用父预算的一半，避免嵌套子 parser 重置预算。
    nesting_limit: usize,
    /// 嵌套过深只报一次，避免几万个重复诊断。
    depth_reported: bool,
    /// 正在解析 if 条件：条件根部的 `(x):` 是括号表达式 + if 的冒号，不是 lambda。
    in_if_cond: bool,
    /// 条件内普通括号的相对深度；只有根部括号享有上面的歧义豁免。
    if_cond_parens: usize,
    /// 最近一次 `bump` 是否消费了 `Dedent`（块体表达式已经随它结束）。
    last_bump_was_dedent: bool,
}

fn error_decl(name: Ident, span: Span) -> Decl {
    Decl {
        name,
        span,
        visibility: Visibility::Private,
        kind: DeclKind::Error,
    }
}

impl Parser {
    fn new(mut tokens: Vec<Token>) -> Parser {
        let end = tokens.last().map_or(0, |t| t.span.end);
        if !matches!(tokens.last().map(|t| &t.kind), Some(TokenKind::Eof)) {
            tokens.push(Token {
                kind: TokenKind::Eof,
                span: Span::at(end),
            });
        }
        Parser {
            tokens,
            pos: 0,
            diagnostics: Vec::new(),
            depth: 0,
            nesting_limit: MAX_NESTING_DEPTH,
            depth_reported: false,
            in_if_cond: false,
            if_cond_parens: 0,
            last_bump_was_dedent: false,
        }
    }

    // ---- 基础 ----

    fn peek(&self) -> &TokenKind {
        &self.tokens[self.pos].kind
    }

    fn peek_at(&self, n: usize) -> &TokenKind {
        &self.tokens[(self.pos + n).min(self.tokens.len() - 1)].kind
    }

    fn peek_span(&self) -> Span {
        self.tokens[self.pos].span
    }

    fn peek_span_at(&self, n: usize) -> Span {
        self.tokens[(self.pos + n).min(self.tokens.len() - 1)].span
    }

    fn at(&self, kind: &TokenKind) -> bool {
        self.peek() == kind
    }

    fn at_line_end(&self) -> bool {
        matches!(
            self.peek(),
            TokenKind::Newline | TokenKind::Dedent | TokenKind::Eof
        )
    }

    /// 取走当前 token；停在 `Eof` 上重复调用只会得到 `Eof`。
    fn bump(&mut self) -> Token {
        let span = self.tokens[self.pos].span;
        self.last_bump_was_dedent = self.tokens[self.pos].kind == TokenKind::Dedent;
        if self.tokens[self.pos].kind == TokenKind::Eof {
            return Token {
                kind: TokenKind::Eof,
                span,
            };
        }
        self.pos += 1;
        std::mem::replace(
            &mut self.tokens[self.pos - 1],
            Token {
                kind: TokenKind::Eof,
                span,
            },
        )
    }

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

    fn deprecated(&mut self, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::warning(codes::DEPRECATED, span, message));
    }

    fn expect(&mut self, kind: &TokenKind, what: &str) -> Option<Token> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            let span = self.peek_span();
            let found = self.peek().describe();
            self.error(codes::SYNTAX, span, format!("期望{what}，发现 {found}"));
            None
        }
    }

    fn error_expr(&self, span: Span) -> Expr {
        Expr {
            kind: ExprKind::Error,
            span,
        }
    }

    fn error_type(&self, span: Span) -> Type {
        Type {
            kind: TypeKind::Error,
            span,
        }
    }

    fn lit(&self, lit: Lit, span: Span) -> Expr {
        Expr {
            kind: ExprKind::Lit(lit),
            span,
        }
    }

    fn ident_text(kind: &TokenKind) -> String {
        match kind {
            TokenKind::Ident(s) => s.clone(),
            other => other.describe(),
        }
    }

    /// 插值使用几何递减的深度预算：即使多层插值各含表达式，合计 AST 深度仍有上界。
    fn for_interpolation(tokens: Vec<Token>, parent_limit: usize) -> Parser {
        let mut parser = Parser::new(tokens);
        parser.nesting_limit = (parent_limit / 2).max(1);
        parser
    }

    // ---- 错误恢复：都保证至少消费一个 token（除非已在行尾 / 块尾 / EOF）----

    fn skip_to_line_end(&mut self) {
        while !self.at_line_end() {
            self.bump();
        }
    }

    /// 在 Indent 上：跳过整个嵌套块，包括与它配对的 Dedent。
    fn skip_block(&mut self) {
        let mut depth = 0usize;
        loop {
            match self.peek() {
                TokenKind::Eof => break,
                TokenKind::Indent => {
                    depth += 1;
                    self.bump();
                }
                TokenKind::Dedent => {
                    self.bump();
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                _ => {
                    self.bump();
                }
            }
        }
    }

    /// 跳到与 `close` 配对的括号（消费它）；中途遇到行尾 / EOF 则停下。
    fn skip_balanced(&mut self, open: TokenKind, close: TokenKind) {
        let mut depth = 0usize;
        loop {
            match self.peek() {
                TokenKind::Eof | TokenKind::Newline | TokenKind::Dedent => break,
                k if *k == close => {
                    self.bump();
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                }
                k if *k == open => {
                    depth += 1;
                    self.bump();
                }
                _ => {
                    self.bump();
                }
            }
        }
    }

    // ---- 程序与声明 ----

    fn parse_program(&mut self) -> Program {
        let mut imports = Vec::new();
        let mut decls = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Newline | TokenKind::Dedent => {
                    self.bump();
                }
                TokenKind::Eof => break,
                TokenKind::Indent => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "意外的缩进：顶层声明从行首开始");
                    self.skip_block();
                }
                TokenKind::Import => {
                    imports.push(self.parse_import());
                }
                TokenKind::Var => {
                    let span = self.peek_span();
                    self.unsupported(span, "顶层 `var`（可变状态只能活在函数里）");
                    self.skip_to_line_end();
                }
                _ => {
                    if let Some(decl) = self.parse_decl() {
                        decls.push(decl);
                    }
                }
            }
        }
        Program { imports, decls }
    }

    /// `import core, effects`（M7a）：模块名必须是小写标识符，一条声明一行。
    /// 点路径、`as` 改名与选择性导入是 E4001；其他畸形给语法错误。诊断后恢复到行尾，
    /// 后续顶层声明照常解析。
    fn parse_import(&mut self) -> ImportDecl {
        let start = self.bump(); // `import`
        let mut names: Vec<Ident> = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Ident(name) => {
                    let name = name.clone();
                    let span = self.bump().span;
                    if name.chars().next().is_some_and(char::is_uppercase) {
                        self.error(
                            codes::SYNTAX,
                            span,
                            format!("模块名 `{name}` 必须小写开头（大写开头是类型 / 构造器名）"),
                        );
                    }
                    names.push(Ident { name, span });
                }
                TokenKind::LBrace => {
                    let span = self.peek_span();
                    self.unsupported(span, "选择性导入（`import {x}`）");
                    self.skip_to_line_end();
                    break;
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!(
                            "`import` 后应为小写模块名（`import core, effects`），发现 {found}"
                        ),
                    );
                    self.skip_to_line_end();
                    break;
                }
            }
            if self.at(&TokenKind::Comma) {
                self.bump();
                continue;
            }
            break;
        }
        // 认识但暂不支持的形式；诊断后恢复到行尾。
        match self.peek() {
            TokenKind::Dot => {
                let span = self.peek_span();
                self.unsupported(
                    span,
                    "模块点路径与选择性导入（`import a.b` / `import a.{x}`）",
                );
                self.skip_to_line_end();
            }
            TokenKind::Ident(s) if s == "as" => {
                let span = self.peek_span();
                self.unsupported(span, "`as` 模块改名");
                self.skip_to_line_end();
            }
            _ if !self.at_line_end() => {
                let span = self.peek_span();
                let found = self.peek().describe();
                self.error(
                    codes::SYNTAX,
                    span,
                    format!("`import` 声明应在一行内结束，发现多余的 {found}"),
                );
                self.skip_to_line_end();
            }
            _ => {}
        }
        self.finish_import(start.span, names)
    }

    /// import 声明的 span 覆盖 `import` 到行内最后一个被消费的 token。
    fn finish_import(&self, start: Span, names: Vec<Ident>) -> ImportDecl {
        let end = self.tokens[self.pos.saturating_sub(1)].span;
        ImportDecl {
            names,
            span: start.to(end),
        }
    }

    /// `名字: 类型 = 值`、`名字 := 值`。类型是带名参数 + `->` + 返回类型的函数类型时就是函数声明；
    /// 参数全部命名的纯函数可以连箭头带返回类型一起省略（`double: (x: Int) = x * 2`）。
    fn parse_decl(&mut self) -> Option<Decl> {
        let start = self.peek_span();
        let visibility = if self.at_ident("pub") {
            self.bump();
            Visibility::Public
        } else {
            Visibility::Private
        };
        if !matches!(self.peek(), TokenKind::Ident(_)) {
            let found = self.peek().describe();
            self.error(
                codes::SYNTAX,
                start,
                format!("期望顶层声明 `名字: 类型 = 值` 或 `名字 := 值`，发现 {found}"),
            );
            self.skip_to_line_end();
            return None;
        }
        let name_tok = self.bump();
        let TokenKind::Ident(name_str) = name_tok.kind else {
            return Some(error_decl(
                Ident {
                    name: String::new(),
                    span: name_tok.span,
                },
                name_tok.span,
            ));
        };
        let name = Ident {
            name: name_str,
            span: name_tok.span,
        };
        if name.name == "_" {
            self.unsupported(name.span, "顶层 `_` 名字");
            self.skip_to_line_end();
            return Some(error_decl(name, name_tok.span));
        }
        if self.at(&TokenKind::Dot) {
            return Some(self.parse_method_decl(name, start, visibility));
        }
        let static_params = if self.at(&TokenKind::Lt) {
            self.parse_static_params()
        } else {
            Vec::new()
        };
        if self.at(&TokenKind::ColonEq) {
            // `名字 := 值`：类型由右边推断（M5）。
            if !static_params.is_empty() {
                self.unsupported(static_params[0].span, "推断顶层值绑定上的显式静态参数");
            }
            self.bump();
            let body = self.parse_body();
            let span = start.to(body.span);
            return Some(Decl {
                name,
                span,
                visibility,
                kind: DeclKind::Binding(Binding {
                    static_params: Vec::new(),
                    bounds: Vec::new(),
                    ty: None,
                    init: body,
                }),
            });
        }
        if self.expect(&TokenKind::Colon, "类型注解的 `:`").is_none() {
            self.skip_to_line_end();
            return Some(error_decl(name, name_tok.span));
        }
        match self.peek() {
            TokenKind::Type => {
                let type_tok = self.bump();
                return Some(self.parse_type_decl(
                    name,
                    start,
                    type_tok.span,
                    static_params,
                    visibility,
                    false,
                ));
            }
            TokenKind::Ident(s) if s == "alias" => {
                self.bump();
                return Some(self.parse_alias_decl(name, start, static_params, visibility));
            }
            TokenKind::Ident(s) if s == "opaque" => {
                let opaque = self.bump();
                if self
                    .expect(&TokenKind::Type, "`opaque` 后面的 `type`")
                    .is_none()
                {
                    self.skip_decl_rest();
                    return Some(error_decl(name, start.to(opaque.span)));
                }
                let mut decl =
                    self.parse_type_decl(name, start, opaque.span, static_params, visibility, true);
                if let DeclKind::Type(ty) = decl.kind {
                    decl.kind = DeclKind::Opaque(ty);
                }
                return Some(decl);
            }
            TokenKind::Ident(s) if s == "dim" => {
                let span = self.bump().span;
                self.unsupported(
                    span,
                    "`dim` 量纲声明（量纲仅是 design/proposals 中的推迟提案）",
                );
                self.skip_decl_rest();
                return Some(error_decl(name, start.to(span)));
            }
            TokenKind::Test => {
                let span = self.peek_span();
                self.unsupported(span, "`test` 测试声明");
                self.bump();
                self.skip_to_line_end();
                return Some(error_decl(name, name_tok.span));
            }
            _ => {}
        }
        let ty = self.parse_type();
        if static_params.is_empty()
            && !matches!(&ty.kind, TypeKind::Fn { params, .. } if params.iter().any(|p| p.name.is_none()))
        {
            self.warn_legacy_implicit_params(&ty);
        }
        let bounds = self.parse_where_bounds();
        let decl_span = start.to(bounds.last().map_or(ty.span, |b| b.span));
        if matches!(
            &ty.kind,
            TypeKind::Fn {
                ret: None,
                arrow: Some(_),
                ..
            }
        ) {
            // `parse_fn_type` 已报“箭头后面要写返回类型”：这里不再追加一条“期望 `=`”。
            self.skip_decl_rest();
            return Some(error_decl(name, decl_span));
        }
        if self.expect(&TokenKind::Eq, "`=` 与函数体").is_none() {
            self.skip_to_line_end();
            return Some(error_decl(name, decl_span));
        }
        let body = self.parse_body();
        let span = start.to(body.span);
        let kind = self.decl_kind(ty, body, static_params, bounds);
        Some(Decl {
            name,
            span,
            visibility,
            kind,
        })
    }

    /// `Type.name: (self: …, …) -> R = body`。方法不占自由函数名字；
    /// owner 保存在函数声明里，由 resolver 建方法表。
    fn parse_method_decl(&mut self, owner: Ident, start: Span, visibility: Visibility) -> Decl {
        self.bump(); // `.`
        let method = match self.peek() {
            TokenKind::Ident(_) => {
                let t = self.bump();
                let TokenKind::Ident(name) = t.kind else {
                    return error_decl(owner, start.to(t.span));
                };
                Ident { name, span: t.span }
            }
            _ => {
                let span = self.peek_span();
                self.error(codes::SYNTAX, span, "`.` 后面要是方法名");
                self.skip_to_line_end();
                return error_decl(owner, span);
            }
        };
        if !owner.is_upper() || method.is_upper() || method.name == "_" {
            self.error(
                codes::SYNTAX,
                start.to(method.span),
                "方法声明写 `Type.name`，Type 大写开头、name 小写开头",
            );
        }
        let static_params = if self.at(&TokenKind::Lt) {
            self.parse_static_params()
        } else {
            Vec::new()
        };
        if self
            .expect(&TokenKind::Colon, "方法静态参数后面的 `:`")
            .is_none()
        {
            self.skip_decl_rest();
            return error_decl(method, start);
        }
        let ty = self.parse_type();
        if static_params.is_empty() {
            self.warn_legacy_implicit_params(&ty);
        }
        let bounds = self.parse_where_bounds();
        if self.expect(&TokenKind::Eq, "方法签名后面的 `=`").is_none() {
            self.skip_decl_rest();
            return error_decl(method, start.to(ty.span));
        }
        let body = self.parse_body();
        let span = start.to(body.span);
        let kind = self.decl_kind(ty, body, static_params, bounds);
        let kind = match kind {
            DeclKind::Func(mut f) => {
                f.owner = Some(owner);
                DeclKind::Func(f)
            }
            _ => {
                self.unsupported(span, "方法必须是参数全命名的函数声明");
                DeclKind::Error
            }
        };
        Decl {
            name: method,
            span,
            visibility,
            kind,
        }
    }

    /// 注解类型 `ty` + 函数体 → 声明种类。函数类型且参数全部命名（或无参）是函数声明；参数
    /// 全部无名是函数类型的值绑定（`f: (Int) -> Int = (x): …`）；其他类型是普通值绑定。
    ///
    /// 参数全部命名的非空参数表可以省略箭头与返回类型（M5）：`double: (x: Int) = x * 2` 是
    /// `FuncDecl { ret: None, arrow: PURE }`。`() = …` / `(Int) = …` 没有箭头时分别是 `()` /
    /// `Int` 类型的值绑定，不是函数；`f: (x: Int) ~> = …` 这类残缺形式已在 `parse_decl` 报过
    /// 并落成 `Error`，不会走到这里。
    fn decl_kind(
        &mut self,
        ty: Type,
        body: Block,
        static_params: Vec<Ident>,
        bounds: Vec<WhereBound>,
    ) -> DeclKind {
        let ty_span = ty.span;
        match &ty.kind {
            TypeKind::Fn {
                params,
                ret: Some(_),
                arrow: Some(arrow),
            } => {
                // 固定与 `?` 效应箭头都可以声明函数；效应变量的绑定、组合与
                // 非规范 `!?~>` 诊断由检查器负责。
                let arrow = *arrow;
                if params.iter().all(|p| p.name.is_some()) {
                    // 参数全部命名（或无参）：函数声明。
                    func_decl(ty, arrow, body, static_params, bounds)
                } else if !params.is_empty() && params.iter().all(|p| p.name.is_none()) {
                    // 参数全部无名：`f: (Int) -> Int = (x): …` 是函数类型的值绑定。
                    self.binding_decl(ty, body, static_params, bounds)
                } else {
                    self.unsupported(
                        ty_span,
                        "参数名混合命名与无名：函数声明写全 `名: 类型`，函数类型值绑定全部不写名",
                    );
                    DeclKind::Error
                }
            }
            TypeKind::Fn {
                ret: None,
                arrow: Some(_),
                ..
            } => {
                // 箭头后面没有返回类型：`parse_decl` 已在更早的位置拦下，这里只是把形状补全。
                DeclKind::Error
            }
            TypeKind::Fn {
                ret: Some(_),
                arrow: None,
                ..
            } => {
                // parser 不会产出“有返回类型却没有箭头”的函数类型；防御性地报一条，不静默接受。
                self.error(
                    codes::SYNTAX,
                    ty_span,
                    "函数类型缺少箭头：写 `(x: Int) -> Int`",
                );
                DeclKind::Error
            }
            TypeKind::Fn {
                params,
                ret: None,
                arrow: None,
            } => {
                if !params.is_empty() && params.iter().all(|p| p.name.is_some()) {
                    // 纯函数省略箭头与返回类型（M5）：箭头按 `->` 算。
                    func_decl(ty, ArrowKind::PURE, body, static_params, bounds)
                } else if !params.is_empty() {
                    self.unsupported(
                        ty_span,
                        "参数名混合命名与无名：函数声明写全 `名: 类型`，函数类型值绑定全部不写名",
                    );
                    DeclKind::Error
                } else {
                    // `()` 没有箭头时是单元类型，不会走到这里。
                    DeclKind::Error
                }
            }
            TypeKind::Error => DeclKind::Error,
            _ => self.binding_decl(ty, body, static_params, bounds),
        }
    }

    fn binding_decl(
        &mut self,
        ty: Type,
        body: Block,
        static_params: Vec<Ident>,
        bounds: Vec<WhereBound>,
    ) -> DeclKind {
        DeclKind::Binding(Binding {
            static_params,
            bounds,
            ty: Some(ty),
            init: body,
        })
    }

    /// 已消费 `名字: type`。和类型声明：`[类型参数…] =` 换行缩进的 `| 构造器 [载荷]` 行；
    /// newtype `Name: type = T` 的表示类型存进 `TypeDecl.representation`（M6）。
    /// 类型参数（`Tree: type a = …`，M5）按声明顺序存进 `TypeDecl.params`。
    fn parse_type_decl(
        &mut self,
        name: Ident,
        start: Span,
        type_kw: Span,
        static_params: Vec<Ident>,
        visibility: Visibility,
        opaque: bool,
    ) -> Decl {
        if !name.is_upper() {
            self.error(
                codes::SYNTAX,
                name.span,
                format!("类型名要大写开头：`{}`", name.name),
            );
        }
        let params = if static_params.is_empty() && !opaque {
            let legacy = self.parse_type_params();
            if let (Some(first), Some(last)) = (legacy.first(), legacy.last()) {
                self.deprecated(
                    first.span.to(last.span),
                    "旧类型参数声明已弃用：把参数写到类型名后，例如 `Tree<a>: type`",
                );
            }
            legacy
        } else {
            if matches!(self.peek(), TokenKind::Ident(_)) {
                let span = self.peek_span();
                self.error(
                    codes::SYNTAX,
                    span,
                    "静态参数只能写在类型名后的 `<...>` 中，不能同时沿用 `type a`",
                );
                self.skip_decl_rest();
                return error_decl(name, start.to(span));
            }
            static_params
        };
        if self.at(&TokenKind::Comma) {
            let span = self.peek_span();
            self.error(
                codes::SYNTAX,
                span,
                "类型参数之间用空格分隔：`Name: type a b = …`",
            );
            self.skip_decl_rest();
            return error_decl(name, start.to(span));
        }
        if self.expect(&TokenKind::Eq, "type 声明的 `=`").is_none() {
            // 头部坏了：连后面的缩进块一起跳过，不再报一条“意外的缩进”。
            self.skip_decl_rest();
            return error_decl(name, start.to(type_kw));
        }
        if !self.at(&TokenKind::Newline) {
            if self.at(&TokenKind::Pipe) {
                // 和类型变体必须换行缩进；`| T` 的裸变体平铺则是 M6d 的另一条规则。
                let span = start.to(self.peek_span());
                self.unsupported(
                    span,
                    "同一行的 `|` 变体：和类型的变体要换行缩进；等号右边不换行时是 newtype 的表示类型",
                );
                self.skip_to_line_end();
                return error_decl(name, span);
            }
            // newtype：`Point: type = {x: Int}`；泛型参数与和类型共用声明头。
            // 仍把右边解析完整，保证诊断位置与声明恢复稳定。
            let representation = self.parse_type();
            let span = start.to(representation.span);
            self.end_of_line();
            if matches!(&representation.kind, TypeKind::Name(n) if n.name == "extern") {
                self.unsupported(span, "extern 不透明类型");
                return error_decl(name, span);
            }
            return Decl {
                name,
                span,
                visibility,
                kind: DeclKind::Type(TypeDecl {
                    params,
                    variants: Vec::new(),
                    representation: Some(representation),
                }),
            };
        }
        self.bump(); // Newline
        if !self.at(&TokenKind::Indent) {
            let span = self.peek_span();
            self.error(
                codes::SYNTAX,
                span,
                format!(
                    "和类型 `{}` 的变体要换行后缩进，每行一个 `| 构造器`",
                    name.name
                ),
            );
            return error_decl(name, start.to(span));
        }
        self.bump(); // Indent
        let mut variants: Vec<Variant> = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Newline => {
                    self.bump();
                }
                TokenKind::Dedent | TokenKind::Eof => break,
                TokenKind::Indent => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "意外的缩进");
                    self.skip_block();
                }
                TokenKind::Pipe => variants.push(self.parse_variant()),
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("和类型的每一行以 `| 构造器` 开始，发现 {found}"),
                    );
                    self.skip_to_line_end();
                }
            }
        }
        if self.at(&TokenKind::Dedent) {
            self.bump();
        }
        let span = start.to(variants.last().map_or(type_kw, |v| v.span));
        if variants.is_empty() {
            self.error(
                codes::SYNTAX,
                span,
                format!("和类型 `{}` 至少要有一个变体：`| 构造器`", name.name),
            );
            return error_decl(name, span);
        }
        Decl {
            name,
            span,
            visibility,
            kind: DeclKind::Type(TypeDecl {
                params,
                variants,
                representation: None,
            }),
        }
    }

    fn parse_alias_decl(
        &mut self,
        name: Ident,
        start: Span,
        params: Vec<Ident>,
        visibility: Visibility,
    ) -> Decl {
        if !name.is_upper() {
            self.error(
                codes::SYNTAX,
                name.span,
                format!("类型同义名要大写开头：`{}`", name.name),
            );
        }
        if self.expect(&TokenKind::Eq, "alias 声明的 `=`").is_none() {
            self.skip_decl_rest();
            return error_decl(name, start);
        }
        let target = self.parse_type();
        let span = start.to(target.span);
        self.end_of_line();
        Decl {
            name,
            span,
            visibility,
            kind: DeclKind::Alias(AliasDecl { params, target }),
        }
    }

    /// 名字后的 `<a, b>`：当前所有静态参数都是普通类型参数。
    fn parse_static_params(&mut self) -> Vec<Ident> {
        let open = self.bump();
        debug_assert_eq!(open.kind, TokenKind::Lt);
        let mut params = Vec::new();
        self.skip_angle_layout();
        if self.at(&TokenKind::Gt) {
            let span = open.span.to(self.bump().span);
            self.error(codes::SYNTAX, span, "静态参数表 `<...>` 不能为空");
            return params;
        }
        loop {
            self.skip_angle_layout();
            match self.peek() {
                TokenKind::Ident(s) if s == "in" || s == "out" => {
                    let span = self.bump().span;
                    self.unsupported(
                        span,
                        "`in` / `out` 用户类型方差注解（新版自定义泛型参数一律不变）",
                    );
                    if matches!(self.peek(), TokenKind::Ident(_)) {
                        self.bump();
                    }
                }
                TokenKind::Ident(_) => {
                    let t = self.bump();
                    let TokenKind::Ident(s) = t.kind else {
                        break;
                    };
                    let param = Ident {
                        name: s,
                        span: t.span,
                    };
                    self.push_static_param(&mut params, param);
                    if self.at(&TokenKind::Colon) {
                        let colon = self.bump();
                        self.unsupported(
                            colon.span,
                            "静态参数的 kind 注解（当前静态参数全部是普通类型，不支持 `dim`）",
                        );
                        if !matches!(
                            self.peek(),
                            TokenKind::Comma | TokenKind::Gt | TokenKind::Eof
                        ) {
                            self.bump();
                        }
                    }
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("静态参数要是小写类型参数名，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::Lt, TokenKind::Gt);
                    break;
                }
            }
            self.skip_angle_layout();
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    self.skip_angle_layout();
                    if self.at(&TokenKind::Gt) {
                        self.bump();
                        break;
                    }
                }
                TokenKind::Gt => {
                    self.bump();
                    break;
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("静态参数之间要有 `,`，或以 `>` 结束，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::Lt, TokenKind::Gt);
                    break;
                }
            }
        }
        params
    }

    fn push_static_param(&mut self, params: &mut Vec<Ident>, param: Ident) {
        if !param.name.starts_with(|c: char| c.is_ascii_lowercase()) {
            self.error(
                codes::SYNTAX,
                param.span,
                format!(
                    "类型参数要小写开头：`{}`（大写开头是类型名 / 构造器名）",
                    param.name
                ),
            );
        } else if let Some(first) = params.iter().find(|p| p.name == param.name) {
            let diag = Diagnostic::error(
                codes::SYNTAX,
                param.span,
                format!("类型参数 `{}` 重复", param.name),
            )
            .with_label(first.span, "第一次在这里声明");
            self.diagnostics.push(diag);
            return;
        }
        params.push(param);
    }

    fn parse_where_bounds(&mut self) -> Vec<WhereBound> {
        let mut bounds = Vec::new();
        if !self.at_ident("where") {
            return bounds;
        }
        self.bump();
        loop {
            let start = self.peek_span();
            let var = match self.peek() {
                TokenKind::Ident(_) => {
                    let t = self.bump();
                    let TokenKind::Ident(name) = t.kind else {
                        break;
                    };
                    Ident { name, span: t.span }
                }
                _ => {
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        start,
                        format!("`where` 后要是类型变量上界约束，发现 {found}"),
                    );
                    self.skip_to_line_end();
                    break;
                }
            };
            if !var.name.starts_with(|c: char| c.is_ascii_lowercase()) {
                self.error(codes::SYNTAX, var.span, "where 约束左侧要是小写类型变量");
            }
            self.expect(&TokenKind::Lt, "where 约束的 `<:`");
            self.expect(&TokenKind::Colon, "where 约束的 `<:`");
            let upper = self.parse_type();
            let span = var.span.to(upper.span);
            bounds.push(WhereBound { var, upper, span });
            if self.at(&TokenKind::Comma) {
                self.bump();
                if self.at(&TokenKind::Eq) {
                    break;
                }
                continue;
            }
            break;
        }
        bounds
    }

    fn warn_legacy_implicit_params(&mut self, ty: &Type) {
        fn find(ty: &Type) -> Option<Ident> {
            match &ty.kind {
                TypeKind::Name(name) if name.name.starts_with(|c: char| c.is_ascii_lowercase()) => {
                    Some(name.clone())
                }
                TypeKind::Fn { params, ret, .. } => params
                    .iter()
                    .find_map(|p| find(&p.ty))
                    .or_else(|| ret.as_deref().and_then(find)),
                TypeKind::List(elem) => find(elem),
                TypeKind::Tuple(elems) => elems.iter().find_map(find),
                TypeKind::Record(fields) => fields.iter().find_map(|f| find(&f.ty)),
                TypeKind::App { args, .. } | TypeKind::Qualified { args, .. } => {
                    args.iter().find_map(find)
                }
                TypeKind::Name(_) | TypeKind::Unit | TypeKind::Error => None,
            }
        }
        if let Some(param) = find(ty) {
            self.deprecated(
                param.span,
                format!(
                    "旧式隐式泛型参数已弃用：在声明名后显式写 `<{}>`",
                    param.name
                ),
            );
        }
    }

    /// 声明头部已报错：跳到行尾，并连带跳过下一行起的缩进块（它只可能属于这条坏掉的声明，
    /// 否则又会报一条“意外的缩进”）。
    fn skip_decl_rest(&mut self) {
        self.skip_to_line_end();
        if self.at(&TokenKind::Newline) {
            self.bump();
            if self.at(&TokenKind::Indent) {
                self.skip_block();
            }
        }
    }

    /// `type` 之后、`=` 之前的类型参数表：`Tree: type a b =`。参数要小写开头（大写是类型名）、
    /// 互不重复；报错后照常解析声明的其余部分，AST 里只保留每个参数的第一次出现。
    fn parse_type_params(&mut self) -> Vec<Ident> {
        let mut params: Vec<Ident> = Vec::new();
        while matches!(self.peek(), TokenKind::Ident(_)) {
            let t = self.bump();
            let TokenKind::Ident(s) = t.kind else {
                break;
            };
            let param = Ident {
                name: s,
                span: t.span,
            };
            if !param.name.starts_with(|c: char| c.is_ascii_lowercase()) {
                self.error(
                    codes::SYNTAX,
                    param.span,
                    format!(
                        "类型参数要小写开头：`{}`（大写开头是类型名 / 构造器名）",
                        param.name
                    ),
                );
            } else if let Some(first) = params.iter().find(|p| p.name == param.name) {
                let diag = Diagnostic::error(
                    codes::SYNTAX,
                    param.span,
                    format!("类型参数 `{}` 重复", param.name),
                )
                .with_label(first.span, "第一次在这里声明");
                self.diagnostics.push(diag);
                continue;
            }
            params.push(param);
        }
        params
    }

    /// 已在 `|` 上：`| 名字` 可选一个载荷——记录 `{字段: 类型, …}` 或单个类型原子。
    fn parse_variant(&mut self) -> Variant {
        let bar_span = self.peek_span();
        self.bump();
        let name = match self.peek() {
            TokenKind::Ident(_) => {
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return Variant {
                        name: Ident {
                            name: String::new(),
                            span: bar_span,
                        },
                        payload: None,
                        span: bar_span,
                    };
                };
                Ident {
                    name: s,
                    span: t.span,
                }
            }
            _ => {
                let span = self.peek_span();
                let found = self.peek().describe();
                self.error(
                    codes::SYNTAX,
                    span,
                    format!("期望 `|` 后面的构造器名，发现 {found}"),
                );
                self.skip_to_line_end();
                return Variant {
                    name: Ident {
                        name: String::new(),
                        span: bar_span,
                    },
                    payload: None,
                    span: bar_span,
                };
            }
        };
        if !name.is_upper() {
            self.error(
                codes::SYNTAX,
                name.span,
                format!("构造器名要大写开头：`{}`", name.name),
            );
        }
        let payload = match self.peek() {
            TokenKind::Newline | TokenKind::Dedent | TokenKind::Eof => None,
            TokenKind::LBrace => {
                let open = self.bump();
                self.parse_record_fields(open.span, "变体的记录载荷")
                    .map(|(fields, _)| VariantPayload::Record(fields))
            }
            _ => Some(VariantPayload::Positional(self.parse_type())),
        };
        self.end_of_line();
        Variant {
            name,
            payload,
            span: bar_span.to(self.prev_span_end()),
        }
    }

    /// `=` 之后：同一行的表达式（后面必须是行尾），或下一行缩进的块。都规范化成 `Block`。
    fn parse_body(&mut self) -> Block {
        if self.at(&TokenKind::Newline) {
            self.bump();
            return self.parse_indented_block("函数体");
        }
        let expr = self.parse_expr(0);
        self.end_of_line();
        let span = expr.span;
        Block {
            items: vec![BlockItem::Expr(Box::new(expr))],
            span,
        }
    }

    fn parse_indented_block(&mut self, what: &str) -> Block {
        if !self.at(&TokenKind::Indent) {
            let span = self.peek_span();
            self.error(codes::SYNTAX, span, format!("{what}需要缩进块"));
            return Block {
                items: Vec::new(),
                span,
            };
        }
        self.bump();
        let block = self.parse_block_items();
        if self.at(&TokenKind::Dedent) {
            self.bump();
        }
        block
    }

    fn parse_block_items(&mut self) -> Block {
        let start = self.peek_span();
        let mut items = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Newline => {
                    self.bump();
                }
                TokenKind::Dedent | TokenKind::Eof => break,
                TokenKind::Indent => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "意外的缩进");
                    self.skip_block();
                }
                _ => items.push(self.parse_item()),
            }
        }
        let end = items.last().map_or(start.end, |item| item.span().end);
        match items.last() {
            Some(BlockItem::Let(last)) => {
                let name = last.name.name.clone();
                let span = last.name.span;
                self.error(
                    codes::BLOCK_END,
                    span,
                    format!("块必须以表达式结尾：绑定 `{name}` 不是值"),
                );
            }
            Some(BlockItem::Assign(last)) => {
                self.error(
                    codes::BLOCK_END,
                    last.name.span,
                    format!("块必须以表达式结尾：赋值 `{}` 不是值", last.name.name),
                );
            }
            Some(BlockItem::EarlyReturn(last)) => {
                let span = last.span;
                let what = match &last.name {
                    Some(name) => format!("`{} <- …`", name.name),
                    None => "`_ <- …`".to_string(),
                };
                self.error(
                    codes::BLOCK_END,
                    span,
                    format!("块必须以表达式结尾：{what} 不是值（提前返回之后还要有一个表达式）"),
                );
            }
            Some(BlockItem::Expr(_)) | None => {}
        }
        // 块里只有最后一个表达式是值；前面的表达式语句要求类型是 `()`（检查器报 E3001），
        // `assert(…)` / `abort(…)` / `_ <- …` 都可以这样作语句。
        Block {
            items,
            span: Span::new(start.start, end),
        }
    }

    fn parse_item(&mut self) -> BlockItem {
        let span = self.peek_span();
        match self.peek() {
            TokenKind::Var => self.parse_var(),
            TokenKind::Ident(_)
                if matches!(self.peek_at(1), TokenKind::Colon | TokenKind::ColonEq) =>
            {
                self.parse_let()
            }
            TokenKind::Ident(_) if matches!(self.peek_at(1), TokenKind::Eq | TokenKind::PlusEq) => {
                self.parse_assignment()
            }
            TokenKind::Ident(_) if matches!(self.peek_at(1), TokenKind::ArrowLeft) => {
                self.parse_early_return()
            }
            TokenKind::Ident(_) if matches!(self.peek_at(1), TokenKind::Comma) => {
                self.unsupported(span, "元组解构绑定");
                self.skip_to_line_end();
                BlockItem::Expr(Box::new(self.error_expr(span)))
            }
            _ => self.parse_expr_item(),
        }
    }

    fn parse_expr_item(&mut self) -> BlockItem {
        let expr = self.parse_expr(0);
        self.end_of_line();
        BlockItem::Expr(Box::new(expr))
    }

    /// 块项结束后期望换行 / 块结束；否则报错并跳到行尾。
    fn end_of_line(&mut self) {
        if !self.at_line_end() {
            let span = self.peek_span();
            let found = self.peek().describe();
            self.error(codes::SYNTAX, span, format!("期望换行，发现 {found}"));
            self.skip_to_line_end();
        }
    }

    /// `var 名字: 类型 = 右边` / `var 名字 := 右边`。只出现在块里；顶层值块的
    /// 直接 `var` 会由 resolver 拒绝，lambda 自己的局部 var 合法。
    fn parse_var(&mut self) -> BlockItem {
        let var_tok = self.bump();
        let name_tok = match self.peek() {
            TokenKind::Ident(_) => self.bump(),
            _ => {
                let span = self.peek_span();
                self.error(codes::SYNTAX, span, "`var` 后面要写绑定名字");
                self.skip_to_line_end();
                return BlockItem::Expr(Box::new(self.error_expr(var_tok.span)));
            }
        };
        let TokenKind::Ident(name) = name_tok.kind else {
            return BlockItem::Expr(Box::new(self.error_expr(name_tok.span)));
        };
        let name = Ident {
            name,
            span: name_tok.span,
        };
        if name.name == "_" {
            self.unsupported(name.span, "`var _` 通配绑定");
        }
        let sep = match self.peek() {
            TokenKind::Colon | TokenKind::ColonEq => self.bump(),
            _ => {
                let span = self.peek_span();
                self.error(
                    codes::SYNTAX,
                    span,
                    "`var` 绑定写 `var 名字: 类型 = 值` 或 `var 名字 := 值`",
                );
                self.skip_to_line_end();
                return BlockItem::Expr(Box::new(self.error_expr(name.span)));
            }
        };
        let ty = if sep.kind == TokenKind::ColonEq {
            None
        } else {
            let ty = self.parse_type();
            if self.expect(&TokenKind::Eq, "`var` 绑定的 `=`").is_none() {
                self.skip_to_line_end();
                return BlockItem::Expr(Box::new(self.error_expr(name.span)));
            }
            Some(ty)
        };
        let init = self.parse_rhs();
        let span = var_tok.span.to(init.span);
        BlockItem::Let(Box::new(Let {
            name,
            mutable: true,
            ty,
            init,
            span,
            local: None,
        }))
    }

    /// `名字 = 右边` / `名字 += 右边`。赋值是块项，结果只为 `()`，不支持链式赋值。
    fn parse_assignment(&mut self) -> BlockItem {
        let name_tok = self.bump();
        let TokenKind::Ident(name) = name_tok.kind else {
            return BlockItem::Expr(Box::new(self.error_expr(name_tok.span)));
        };
        let op = if self.bump().kind == TokenKind::PlusEq {
            AssignOp::Add
        } else {
            AssignOp::Set
        };
        let name = Ident {
            name,
            span: name_tok.span,
        };
        let value = self.parse_rhs();
        let span = name_tok.span.to(value.span);
        BlockItem::Assign(Box::new(Assign {
            name,
            op,
            value,
            span,
            local: None,
        }))
    }

    /// `名字 <- 右边` / `_ <- 右边`（M4 的 early return）：`None` / `Err` 原样提前返回。
    fn parse_early_return(&mut self) -> BlockItem {
        let name_tok = self.bump();
        let TokenKind::Ident(name_str) = name_tok.kind else {
            return BlockItem::Expr(Box::new(self.error_expr(name_tok.span)));
        };
        let name = Ident {
            name: name_str.clone(),
            span: name_tok.span,
        };
        self.bump(); // `<-`
        let init = self.parse_rhs();
        let span = name_tok.span.to(init.span);
        BlockItem::EarlyReturn(Box::new(EarlyReturn {
            name: if name_str == "_" { None } else { Some(name) },
            ty: None,
            init,
            span,
            local: None,
        }))
    }

    /// `名字: 类型 = 右边`（块内绑定）或 `名字 := 右边`（类型由右边推断，M5）。
    fn parse_let(&mut self) -> BlockItem {
        let name_tok = self.bump();
        let TokenKind::Ident(name_str) = name_tok.kind else {
            return BlockItem::Expr(Box::new(self.error_expr(name_tok.span)));
        };
        let name = Ident {
            name: name_str,
            span: name_tok.span,
        };
        if name.name == "_" {
            self.unsupported(name.span, "`_` 通配绑定");
        }
        let errored = |p: &mut Parser, init: Span| {
            p.skip_to_line_end();
            let error = Let {
                name: name.clone(),
                mutable: false,
                ty: Some(p.error_type(name_tok.span)),
                init: p.error_expr(init),
                span: name_tok.span,
                local: None,
            };
            BlockItem::Let(Box::new(error))
        };
        let sep = self.bump();
        let ty = if sep.kind == TokenKind::ColonEq {
            None
        } else {
            let ty = self.parse_type();
            if self.at(&TokenKind::Comma) {
                self.unsupported(name_tok.span.to(self.peek_span()), "元组解构绑定");
                return errored(self, name_tok.span);
            }
            // `名字: 类型 <- 右边`：带注解的 early return，载荷类型必须与注解一致。
            if self.at(&TokenKind::ArrowLeft) {
                self.bump();
                let init = self.parse_rhs();
                let span = name_tok.span.to(init.span);
                return BlockItem::EarlyReturn(Box::new(EarlyReturn {
                    name: Some(name),
                    ty: Some(ty),
                    init,
                    span,
                    local: None,
                }));
            }
            if self.expect(&TokenKind::Eq, "绑定的 `=`").is_none() {
                return errored(self, name_tok.span);
            }
            Some(ty)
        };
        let init = self.parse_rhs();
        let span = name_tok.span.to(init.span);
        BlockItem::Let(Box::new(Let {
            name,
            mutable: false,
            ty,
            init,
            span,
            local: None,
        }))
    }

    /// 绑定右边：同一行表达式（后面必须是行尾），或下一行缩进块（解析成 `ExprKind::Block`）。
    fn parse_rhs(&mut self) -> Expr {
        let span = self.peek_span();
        if self.depth >= self.nesting_limit {
            self.nesting_error(span);
            if self.at(&TokenKind::Newline) {
                self.bump();
                if self.at(&TokenKind::Indent) {
                    self.skip_block();
                }
            } else {
                self.skip_to_line_end();
            }
            return self.error_expr(span);
        }
        self.depth += 1;
        let expr = self.parse_rhs_inner();
        self.depth -= 1;
        expr
    }

    fn parse_rhs_inner(&mut self) -> Expr {
        if self.at(&TokenKind::Newline) {
            self.bump();
            let block = self.parse_indented_block("绑定右边");
            let span = block.span;
            return Expr {
                kind: ExprKind::Block(block),
                span,
            };
        }
        let expr = self.parse_expr(0);
        // 块体 lambda / if 已消费自己的 Dedent，当前 token 属于外层块的下一块项。
        // 其他 RHS 仍要求显式行尾，不能把同一行的多余 token 放过去。
        if !self.last_bump_was_dedent {
            self.end_of_line();
        }
        expr
    }

    // ---- 表达式（Pratt）----

    /// 每次递归进来都记一层；超过上限就报 `E1009` 并返回 Error 节点（不消费 token，
    /// 调用方的恢复逻辑会跳过剩余输入），所以 parser 自身的递归永远不超过上限。
    fn parse_expr(&mut self, min_bp: u8) -> Expr {
        let span = self.peek_span();
        if self.depth >= self.nesting_limit {
            self.nesting_error(span);
            return self.error_expr(span);
        }
        self.depth += 1;
        let expr = self.parse_expr_pratt(min_bp);
        self.depth -= 1;
        expr
    }

    fn nesting_error(&mut self, span: Span) {
        if !self.depth_reported {
            self.depth_reported = true;
            self.error(
                codes::NESTING,
                span,
                format!(
                    "嵌套过深：超过 {} 层（MVP 编译器限制，请拆成多个绑定）",
                    self.nesting_limit
                ),
            );
        }
    }

    /// Pratt 循环本身不递归，但 `1 + 1 + …` 会把 AST 建成左深链；所以每个新节点都
    /// 跟踪深度（`lhs_depth` 迭代维护，子节点深度用显式栈的 `expr_depth` 量），
    /// 超过上限就把子树换成 Error 节点，树始终是浅的。
    fn parse_expr_pratt(&mut self, min_bp: u8) -> Expr {
        let prefix = self.parse_prefix();
        // 后缀（调用、字段、索引 / 切片）绑定最紧：先把它们全部吃完，再看中缀。
        let prefix_depth = expr_depth(&prefix);
        let (mut lhs, mut lhs_depth) = self.parse_postfix_ops(prefix, prefix_depth);
        if lhs_depth as usize > self.nesting_limit {
            self.nesting_error(lhs.span);
            lhs = self.error_expr(lhs.span);
            lhs_depth = 1;
        }
        while let Some((op, left_bp, right_bp)) = infix(self.peek()) {
            if left_bp < min_bp {
                break;
            }
            self.bump();
            let rhs = self.parse_expr(right_bp);
            let span = lhs.span.to(rhs.span);
            let rhs_depth = expr_depth(&rhs);
            let (next, depth) = self.node(lhs, lhs_depth, rhs_depth, span, move |lhs| {
                ExprKind::Binary {
                    op,
                    lhs,
                    rhs: Box::new(rhs),
                }
            });
            lhs = next;
            lhs_depth = depth;
        }
        lhs
    }

    /// 后缀链：`f(…)`、`x.f`、`x[i]`、`x[a:b]`。返回 (表达式, 深度)。
    fn parse_postfix_ops(&mut self, mut lhs: Expr, mut lhs_depth: u32) -> (Expr, u32) {
        loop {
            let (next, depth) = match self.peek() {
                TokenKind::LParen => {
                    self.bump();
                    // 函数实参是独立表达式：`if f((x): x): ...` 里的 lambda 不能被
                    // 外层 if 条件的括号豁免吞掉。
                    let saved = self.in_if_cond;
                    self.in_if_cond = false;
                    let (args, end) = self.parse_args();
                    self.in_if_cond = saved;
                    let span = lhs.span.to(end);
                    let child = args.iter().map(expr_depth).max().unwrap_or(0);
                    self.node(lhs, lhs_depth, child, span, move |callee| ExprKind::Call {
                        callee,
                        args,
                    })
                }
                TokenKind::Dot => {
                    self.bump();
                    let name = match self.peek() {
                        TokenKind::Ident(_) => {
                            let t = self.bump();
                            let TokenKind::Ident(s) = t.kind else {
                                return (lhs, lhs_depth);
                            };
                            Ident {
                                name: s,
                                span: t.span,
                            }
                        }
                        _ => {
                            let span = self.peek_span();
                            let found = self.peek().describe();
                            self.error(
                                codes::SYNTAX,
                                span,
                                format!("期望字段或方法名，发现 {found}"),
                            );
                            Ident {
                                name: String::new(),
                                span,
                            }
                        }
                    };
                    // `x.with(field: value)` 是记录更新；`f.with(callback)` / `f.with((x): …)`
                    // 是 File.with 的普通 UFCS。按括号里的形状区分，不能只抢 `.with(`。
                    let record_with = matches!(self.peek_at(1), TokenKind::RParen)
                        || (matches!(self.peek_at(1), TokenKind::Ident(_))
                            && matches!(self.peek_at(2), TokenKind::Colon));
                    if name.name == "with" && self.at(&TokenKind::LParen) && record_with {
                        let open = self.bump();
                        let (fields, end) = self.parse_with_fields(open.span);
                        let span = lhs.span.to(end);
                        let child = fields
                            .iter()
                            .map(|field| expr_depth(&field.value))
                            .max()
                            .unwrap_or(0);
                        self.node(lhs, lhs_depth, child, span, move |obj| ExprKind::With {
                            obj,
                            fields,
                        })
                    } else {
                        let span = lhs.span.to(name.span);
                        self.node(lhs, lhs_depth, 0, span, move |obj| ExprKind::Member {
                            obj,
                            name,
                        })
                    }
                }
                TokenKind::LBracket => {
                    self.bump();
                    let (bracket, child, end) = self.parse_bracket();
                    let span = lhs.span.to(end);
                    self.node(lhs, lhs_depth, child, span, move |obj| match bracket {
                        Bracket::Index(index) => ExprKind::Index {
                            obj,
                            index: Box::new(index),
                        },
                        Bracket::Slice {
                            start,
                            end,
                            inclusive,
                        } => ExprKind::Slice {
                            obj,
                            start: start.map(Box::new),
                            end: end.map(Box::new),
                            inclusive,
                        },
                    })
                }
                _ => break,
            };
            lhs = next;
            lhs_depth = depth;
        }
        (lhs, lhs_depth)
    }

    /// `with(name: value, …)` 的具名字段；至少一个，字段值是普通表达式。
    fn parse_with_fields(&mut self, open: Span) -> (Vec<RecordField>, Span) {
        let mut fields = Vec::new();
        if self.at(&TokenKind::RParen) {
            let close = self.bump();
            self.error(
                codes::SYNTAX,
                open.to(close.span),
                "`with` 至少写一个 `字段: 值`",
            );
            return (fields, close.span);
        }
        loop {
            let name = match self.peek() {
                TokenKind::Ident(_) => {
                    let t = self.bump();
                    let TokenKind::Ident(s) = t.kind else {
                        return (fields, t.span);
                    };
                    Ident {
                        name: s,
                        span: t.span,
                    }
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "`with` 的字段写 `名字: 值`");
                    self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                    return (fields, Span::at(span.start));
                }
            };
            if self
                .expect(&TokenKind::Colon, "`with` 字段名后面的 `:`")
                .is_none()
            {
                self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                return (fields, name.span);
            }
            let value = self.parse_expr(0);
            fields.push(RecordField { name, value });
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RParen) {
                        let close = self.bump();
                        return (fields, close.span);
                    }
                }
                TokenKind::RParen => {
                    let close = self.bump();
                    return (fields, close.span);
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "`with` 字段之间用 `,`，或以 `)` 结束");
                    self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                    return (fields, span);
                }
            }
        }
    }

    /// 已消费 `[`：`x[i]` 索引，或切片 `x[a:b]` / `x[a..b]` / `x[a..=b]`（两端都可省）。
    /// 返回 (形式, 子表达式最大深度, 右括号的 Span)。
    fn parse_bracket(&mut self) -> (Bracket, u32, Span) {
        if self.at(&TokenKind::RBracket) {
            // `xs[]`：既不是索引也不是切片；整段切片写 `xs[:]`。
            let span = self.peek_span();
            let r = self.bump();
            self.error(
                codes::SYNTAX,
                span,
                "空的 `[]`：索引要写下标，整段切片写 `[:]`",
            );
            return (
                Bracket::Slice {
                    start: None,
                    end: None,
                    inclusive: false,
                },
                0,
                r.span,
            );
        }
        // 省略开始端点：`x[:b]`、`x[..b]`。
        let separator = matches!(
            self.peek(),
            TokenKind::Colon | TokenKind::DotDot | TokenKind::DotDotEq
        );
        let first = if separator {
            None
        } else {
            Some(self.parse_expr(0))
        };
        let first_depth = first.as_ref().map_or(0, expr_depth);
        let first_span = first.as_ref().map_or(self.peek_span(), |e| e.span);
        if !separator {
            match self.peek() {
                TokenKind::RBracket => {
                    let r = self.bump();
                    return (
                        Bracket::Index(first.expect("刚解析的下标")),
                        first_depth,
                        r.span,
                    );
                }
                TokenKind::Colon | TokenKind::DotDot | TokenKind::DotDotEq => {}
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("索引以 `]` 结束，切片写 `[a:b]`，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::LBracket, TokenKind::RBracket);
                    return (
                        Bracket::Slice {
                            start: None,
                            end: None,
                            inclusive: false,
                        },
                        first_depth,
                        span,
                    );
                }
            }
        }
        let inclusive = self.at(&TokenKind::DotDotEq);
        self.bump(); // `:` / `..` / `..=`
        let end = if self.at(&TokenKind::RBracket) {
            if inclusive {
                let span = self.peek_span();
                self.error(codes::SYNTAX, span, "`..=` 切片要写结束下标：`[a..=b]`");
            }
            None
        } else {
            Some(self.parse_expr(0))
        };
        let child = end
            .as_ref()
            .map_or(first_depth, |e| expr_depth(e).max(first_depth));
        let close = self
            .expect(&TokenKind::RBracket, " `]`")
            .map_or(first_span, |t| t.span);
        (
            Bracket::Slice {
                start: first,
                end,
                inclusive,
            },
            child,
            close,
        )
    }

    /// 构造器应用吃一个原子（含后缀链）：`Some 5`、`Dog "rex"`、`Err e`、`Ok s.strip()`、
    /// `Rect {w: 3, h: 4}`、`Some (n - 1)`。带中缀运算或本身是应用的实参要括起来，运算归外层。
    fn starts_ctor_arg(&self) -> bool {
        self.starts_ctor_arg_at(0)
    }

    fn starts_ctor_arg_at(&self, offset: usize) -> bool {
        match self.peek_at(offset) {
            TokenKind::Int(_)
            | TokenKind::Str(_)
            | TokenKind::Char(_)
            | TokenKind::True
            | TokenKind::False
            | TokenKind::LParen
            | TokenKind::LBrace
            | TokenKind::LBracket => true,
            TokenKind::Ident(s) => s != "_",
            _ => false,
        }
    }

    /// 一个原子加它的后缀链（构造器实参）。
    fn parse_postfix_atom(&mut self) -> Expr {
        let atom = self.parse_prefix();
        let depth = expr_depth(&atom);
        self.parse_postfix_ops(atom, depth).0
    }

    /// `module.Ctor 实参`：与普通构造器一样吃一个原子，callee 仍复用 Member。
    fn qualified_ctor_call(&self, module: Ident, ctor: Ident, arg: Expr) -> Expr {
        let callee_span = module.span.to(ctor.span);
        let span = module.span.to(arg.span);
        let callee = Box::new(Expr {
            kind: ExprKind::Member {
                obj: Box::new(Expr {
                    kind: ExprKind::Name(module.clone()),
                    span: module.span,
                }),
                name: ctor,
            },
            span: callee_span,
        });
        Expr {
            kind: ExprKind::Call {
                callee,
                args: vec![arg],
            },
            span,
        }
    }

    /// `Ctor 实参`：`callee` 是已取走的构造器名。
    fn ctor_call(&self, ctor: Ident, arg: Expr) -> Expr {
        let span = ctor.span.to(arg.span);
        let callee = Box::new(Expr {
            kind: ExprKind::Name(ctor),
            span,
        });
        Expr {
            kind: ExprKind::Call {
                callee,
                args: vec![arg],
            },
            span,
        }
    }

    /// 用 `lhs` 组装一个后缀 / 中缀节点，返回 (节点, 新深度)；超过上限就报 `E1009`
    /// 并丢弃 `lhs`（它最多 `MAX_NESTING_DEPTH` 深，Drop 安全），返回 (Error, 1)。
    fn node(
        &mut self,
        lhs: Expr,
        lhs_depth: u32,
        child_depth: u32,
        span: Span,
        build: impl FnOnce(Box<Expr>) -> ExprKind,
    ) -> (Expr, u32) {
        let depth = 1 + lhs_depth.max(child_depth);
        if depth as usize > self.nesting_limit {
            self.nesting_error(span);
            return (self.error_expr(span), 1);
        }
        (
            Expr {
                kind: build(Box::new(lhs)),
                span,
            },
            depth,
        )
    }

    /// 已消费 `(`；返回实参与右括号的 Span。
    fn parse_args(&mut self) -> (Vec<Expr>, Span) {
        let mut args = Vec::new();
        if self.at(&TokenKind::RParen) {
            let r = self.bump();
            return (args, r.span);
        }
        loop {
            args.push(self.parse_expr(0));
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RParen) {
                        let r = self.bump();
                        return (args, r.span);
                    }
                }
                TokenKind::RParen => {
                    let r = self.bump();
                    return (args, r.span);
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "实参之间要有 `,`，或以 `)` 结束");
                    self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                    return (args, Span::at(span.start));
                }
            }
        }
    }

    fn parse_prefix(&mut self) -> Expr {
        let span = self.peek_span();
        match self.peek() {
            TokenKind::Int(_) => {
                let t = self.bump();
                let TokenKind::Int(text) = t.kind else {
                    return self.error_expr(span);
                };
                self.lit(Lit::Int(text), t.span)
            }
            TokenKind::Char(_) => {
                let t = self.bump();
                let TokenKind::Char(c) = t.kind else {
                    return self.error_expr(span);
                };
                self.lit(Lit::Char(c), t.span)
            }
            TokenKind::True => {
                self.bump();
                self.lit(Lit::Bool(true), span)
            }
            TokenKind::False => {
                self.bump();
                self.lit(Lit::Bool(false), span)
            }
            TokenKind::Str(_) => self.parse_string_lit(),
            TokenKind::Ident(_) if !self.at_ident("_") => {
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return self.error_expr(span);
                };
                let ident = Ident {
                    name: s,
                    span: t.span,
                };
                if ident.name == "String" {
                    self.deprecated(t.span, "文本类型命名空间 `String` 已改名为 `Str`");
                }
                if !ident.is_upper()
                    && self.at(&TokenKind::Dot)
                    && matches!(self.peek_at(1), TokenKind::Ident(s) if s.chars().next().is_some_and(char::is_uppercase))
                    && (self.starts_ctor_arg_at(2)
                        || matches!(
                            self.peek_at(2),
                            TokenKind::Minus | TokenKind::If | TokenKind::Case
                        ))
                {
                    self.bump(); // `.`
                    let ctor_token = self.bump();
                    let TokenKind::Ident(ctor_name) = ctor_token.kind else {
                        return self.error_expr(ctor_token.span);
                    };
                    let ctor = Ident {
                        name: ctor_name,
                        span: ctor_token.span,
                    };
                    let qualified = format!("{}.{}", ident.name, ctor.name);
                    if matches!(self.peek(), TokenKind::Minus) {
                        let at = self.peek_span();
                        self.error(
                            codes::SYNTAX,
                            at,
                            format!(
                                "构造器 `{qualified}` 的实参以 `-` 开头要加括号：`{qualified} (-1)`"
                            ),
                        );
                        let neg = self.parse_prefix();
                        return self.qualified_ctor_call(ident, ctor, neg);
                    }
                    if matches!(self.peek(), TokenKind::If | TokenKind::Case) {
                        let at = self.peek_span();
                        let what = Self::ident_text(self.peek());
                        self.error(
                            codes::SYNTAX,
                            at,
                            format!(
                                "构造器 `{qualified}` 的实参是 {what} 表达式时要加括号：`{qualified} ({what} …)`"
                            ),
                        );
                        let inner = self.parse_prefix();
                        return self.qualified_ctor_call(ident, ctor, inner);
                    }
                    let arg = self.parse_postfix_atom();
                    return self.qualified_ctor_call(ident, ctor, arg);
                }
                if ident.is_upper() {
                    // 大写名字是构造器。后面紧跟原子就是应用；`-` / if / case 开头的实参
                    // 要括起来，给针对性的提示而不是让它落成“期望换行”。
                    if self.starts_ctor_arg() {
                        let arg = self.parse_postfix_atom();
                        return self.ctor_call(ident, arg);
                    }
                    if matches!(self.peek(), TokenKind::Minus) {
                        let at = self.peek_span();
                        self.error(
                            codes::SYNTAX,
                            at,
                            format!(
                                "构造器 `{}` 的实参以 `-` 开头要加括号：`{} (-1)`",
                                ident.name, ident.name
                            ),
                        );
                        let neg = self.parse_prefix();
                        return self.ctor_call(ident, neg);
                    }
                    if matches!(self.peek(), TokenKind::If | TokenKind::Case) {
                        let at = self.peek_span();
                        let what = Self::ident_text(self.peek());
                        self.error(
                            codes::SYNTAX,
                            at,
                            format!(
                                "构造器 `{}` 的实参是 {what} 表达式时要加括号：`{} ({what} …)`",
                                ident.name, ident.name
                            ),
                        );
                        let inner = self.parse_prefix();
                        return self.ctor_call(ident, inner);
                    }
                }
                Expr {
                    kind: ExprKind::Name(ident),
                    span: t.span,
                }
            }
            TokenKind::Ident(_) => {
                self.bump();
                self.unsupported(span, "`_` 通配");
                self.error_expr(span)
            }
            TokenKind::LParen => self.parse_paren(),
            TokenKind::If => self.parse_if(),
            TokenKind::Case => self.parse_case(),
            TokenKind::Minus => {
                self.bump();
                let operand = self.parse_expr(PREFIX_BP);
                let span = span.to(operand.span);
                Expr {
                    kind: ExprKind::Unary {
                        op: UnaryOp::Neg,
                        operand: Box::new(operand),
                    },
                    span,
                }
            }
            TokenKind::LBracket => {
                self.bump();
                self.parse_list_lit(span)
            }
            TokenKind::LBrace => {
                self.bump();
                self.parse_record_lit(span)
            }
            TokenKind::HashBrace => {
                self.bump();
                self.unsupported(span, "dict / set 字面量");
                self.skip_balanced(TokenKind::HashBrace, TokenKind::RBrace);
                self.error_expr(span)
            }
            TokenKind::Var => {
                self.unsupported(span, "`var` 可变绑定");
                self.skip_to_line_end();
                self.error_expr(span)
            }
            _ => {
                let found = self.peek().describe();
                self.error(codes::SYNTAX, span, format!("期望表达式，发现 {found}"));
                self.error_expr(span)
            }
        }
    }

    fn at_ident(&self, name: &str) -> bool {
        matches!(self.peek(), TokenKind::Ident(s) if s == name)
    }

    /// 已消费 `[`：list 字面量；`[]` 是空 list，元素类型由检查位确定（M3b）。
    fn parse_list_lit(&mut self, open: Span) -> Expr {
        let mut elems = Vec::new();
        if self.at(&TokenKind::RBracket) {
            let r = self.bump();
            return Expr {
                kind: ExprKind::List(elems),
                span: open.to(r.span),
            };
        }
        loop {
            elems.push(self.parse_expr(0));
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RBracket) {
                        let r = self.bump();
                        return Expr {
                            kind: ExprKind::List(elems),
                            span: open.to(r.span),
                        };
                    }
                }
                TokenKind::RBracket => {
                    let r = self.bump();
                    return Expr {
                        kind: ExprKind::List(elems),
                        span: open.to(r.span),
                    };
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "list 元素之间要有 `,`，或以 `]` 结束");
                    self.skip_balanced(TokenKind::LBracket, TokenKind::RBracket);
                    return self.error_expr(open);
                }
            }
        }
    }

    /// 已消费 `{`：记录字面量 `{x: 1, y: "a"}`。空记录 `{}` 在设计里不存在，明确拒绝。
    fn parse_record_lit(&mut self, open: Span) -> Expr {
        if self.at(&TokenKind::RBrace) {
            let span = open.to(self.peek_span());
            self.unsupported(span, "空记录字面量 `{}`");
            self.bump();
            return self.error_expr(span);
        }
        let mut fields = Vec::new();
        loop {
            let name = match self.peek() {
                TokenKind::Ident(_) => {
                    let t = self.bump();
                    let TokenKind::Ident(s) = t.kind else {
                        return self.error_expr(t.span);
                    };
                    Ident {
                        name: s,
                        span: t.span,
                    }
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("记录字面量的字段是 `名: 值`，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return self.error_expr(open);
                }
            };
            if self
                .expect(&TokenKind::Colon, "记录字段名后面的 `:`")
                .is_none()
            {
                self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                return self.error_expr(open);
            }
            let value = self.parse_expr(0);
            fields.push(RecordField { name, value });
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RBrace) {
                        let r = self.bump();
                        return Expr {
                            kind: ExprKind::Record(fields),
                            span: open.to(r.span),
                        };
                    }
                }
                TokenKind::RBrace => {
                    let r = self.bump();
                    return Expr {
                        kind: ExprKind::Record(fields),
                        span: open.to(r.span),
                    };
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "记录字段之间要有 `,`，或以 `}` 结束");
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return self.error_expr(open);
                }
            }
        }
    }

    /// 已消费 `(`：`()` 单元、括号表达式、lambda `(x): body`、元组字面量。
    /// 在 if 条件里 `(…)` 后面的 `:` 属于 if，不看 lambda。
    fn parse_paren(&mut self) -> Expr {
        let open = self.bump();
        let condition_root = self.in_if_cond && self.if_cond_parens == 0;
        if !condition_root && self.lambda_ahead() {
            return self.parse_lambda(open.span);
        }
        if self.at(&TokenKind::RParen) {
            let r = self.bump();
            return self.lit(Lit::Unit, open.span.to(r.span));
        }
        if self.in_if_cond {
            self.if_cond_parens += 1;
        }
        let result = self.parse_paren_inner(open.span);
        if self.in_if_cond {
            self.if_cond_parens -= 1;
        }
        result
    }

    /// `(` 里的内容：单个表达式是括号，逗号分隔的是元组字面量（至少两个元素）。
    fn parse_paren_inner(&mut self, open: Span) -> Expr {
        let inner = self.parse_expr(0);
        if self.at(&TokenKind::Comma) {
            let mut elems = vec![inner];
            loop {
                self.bump(); // `,`
                if self.at(&TokenKind::RParen) {
                    let r = self.bump();
                    if elems.len() < 2 {
                        self.error(codes::SYNTAX, open.to(r.span), "元组至少需要两个元素");
                        return self.error_expr(open.to(r.span));
                    }
                    return Expr {
                        kind: ExprKind::Tuple(elems),
                        span: open.to(r.span),
                    };
                }
                elems.push(self.parse_expr(0));
                match self.peek() {
                    TokenKind::Comma => {}
                    TokenKind::RParen => {
                        let r = self.bump();
                        return Expr {
                            kind: ExprKind::Tuple(elems),
                            span: open.to(r.span),
                        };
                    }
                    _ => {
                        let span = self.peek_span();
                        self.error(codes::SYNTAX, span, "元组元素之间要有 `,`，或以 `)` 结束");
                        self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                        return self.error_expr(open);
                    }
                }
            }
        }
        if matches!(inner.kind, ExprKind::Error) && !self.at(&TokenKind::RParen) {
            // 里面已经报过错（例如嵌套过深），这里只负责跳到配对的 `)`，不再级联。
            self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
            return inner;
        }
        if self.expect(&TokenKind::RParen, " `)`").is_none() {
            self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
        }
        inner
    }

    /// 已消费 `(` 且确认配对的 `)` 后面是 `:`：解析 lambda 参数表与函数体。
    /// 参数只写名字（类型由期望的函数类型确定，M3a 不做 HM）；体是单行表达式或缩进块。
    fn parse_lambda(&mut self, open: Span) -> Expr {
        let mut params = Vec::new();
        if !self.at(&TokenKind::RParen) {
            loop {
                if !matches!(self.peek(), TokenKind::Ident(_)) {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("lambda 参数是名字，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                    self.eat_lambda_body_after_error();
                    return self.error_expr(open);
                }
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return self.error_expr(open);
                };
                if self.at(&TokenKind::Colon) {
                    let span = self.peek_span();
                    self.unsupported(span, "lambda 参数的类型注解：参数类型由期望的函数类型确定");
                    self.bump();
                    let _ = self.parse_type();
                }
                // `_` 参数：不绑定名字（core.eko 的 `(k, _): …`），类型仍取自期望的函数类型。
                params.push(LambdaParam {
                    name: Ident {
                        name: s,
                        span: t.span,
                    },
                    local: None,
                });
                match self.peek() {
                    TokenKind::Comma => {
                        self.bump();
                        if self.at(&TokenKind::RParen) {
                            break;
                        }
                    }
                    TokenKind::RParen => break,
                    _ => {
                        let span = self.peek_span();
                        self.error(
                            codes::SYNTAX,
                            span,
                            "lambda 参数之间要有 `,`，或以 `)` 结束",
                        );
                        self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                        self.eat_lambda_body_after_error();
                        return self.error_expr(open);
                    }
                }
            }
        }
        self.bump(); // `)`
        if self
            .expect(&TokenKind::Colon, " lambda 参数表后的 `:`")
            .is_none()
        {
            return self.error_expr(open);
        }
        let body = self.parse_lambda_body();
        let span = open.to(body.span);
        Expr {
            kind: ExprKind::Lambda { params, body },
            span,
        }
    }

    /// lambda 参数表解析失败后的恢复：`:` 与函数体仍按 lambda 吃掉，避免一串级联错误。
    fn eat_lambda_body_after_error(&mut self) {
        if self.at(&TokenKind::Colon) {
            self.bump();
            let _ = self.parse_lambda_body();
        }
    }

    /// lambda `:` 之后：同一行表达式，或换行后的缩进块（块体 lambda）。
    fn parse_lambda_body(&mut self) -> Block {
        if self.at(&TokenKind::Newline) {
            self.bump();
            return self.parse_indented_block("lambda 体");
        }
        let expr = self.parse_expr(0);
        let span = expr.span;
        Block {
            items: vec![BlockItem::Expr(Box::new(expr))],
            span,
        }
    }

    /// 当前 token 是 `(` 之后的内容：若配对的 `)` 后面紧跟 `:`，就是 lambda 的参数表。
    fn lambda_ahead(&self) -> bool {
        let mut depth = 0usize;
        let mut i = self.pos;
        while i < self.tokens.len() {
            match self.tokens[i].kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    if depth == 0 {
                        return self.tokens[(i + 1).min(self.tokens.len() - 1)].kind
                            == TokenKind::Colon;
                    }
                    depth -= 1;
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            i += 1;
        }
        false
    }

    fn parse_string_lit(&mut self) -> Expr {
        let t = self.bump();
        let TokenKind::Str(parts) = t.kind else {
            return self.error_expr(t.span);
        };
        let mut out = Vec::with_capacity(parts.len());
        for part in parts {
            match part {
                RawStrPart::Text(s) => out.push(StrPart::Text(s)),
                RawStrPart::Interp(tokens) => {
                    let mut sub = Parser::for_interpolation(tokens, self.nesting_limit);
                    let expr = sub.parse_expr(0);
                    if !sub.at(&TokenKind::Eof) {
                        let span = sub.peek_span();
                        sub.error(codes::SYNTAX, span, "插值里只能有一个表达式");
                        sub.skip_to_line_end();
                    }
                    self.diagnostics.append(&mut sub.diagnostics);
                    out.push(StrPart::Interp(Box::new(expr)));
                }
            }
        }
        self.lit(Lit::Str(out), t.span)
    }

    fn parse_if(&mut self) -> Expr {
        let if_tok = self.bump();
        // 条件根部的 `(x):` 的冒号是 if 自己的；更深层括号里的 lambda 仍正常解析。
        let saved = (self.in_if_cond, self.if_cond_parens);
        self.in_if_cond = true;
        self.if_cond_parens = 0;
        let cond = self.parse_expr(0);
        self.in_if_cond = saved.0;
        self.if_cond_parens = saved.1;
        if self
            .expect(&TokenKind::Colon, " if 条件后面的 `:`")
            .is_none()
        {
            return self.error_expr(if_tok.span.to(cond.span));
        }
        let then = self.parse_branch("if 分支");
        let mut end = then.span;
        let else_ = if self.at(&TokenKind::Else) {
            self.parse_else().inspect(|block| {
                end = block.span;
            })
        } else if self.at(&TokenKind::Newline) && matches!(self.peek_at(1), TokenKind::Else) {
            // 单行 then 到行尾结束，下一行的 `else:` 不属于它。按现有文件的习惯，
            // `else:` 要么紧跟单行 then，要么与块形式的 `if` 对齐；给出针对性提示并
            // 仍然把分支吃掉，避免再报一串“期望表达式”。
            let span = self.peek_span_at(1);
            self.error(
                codes::SYNTAX,
                span,
                "单行 then 的 `else:` 不能另起一行：写 `if 条件: a else: b`，或把 then 换行缩进成块、`else:` 与 `if` 对齐",
            );
            self.bump(); // Newline
            self.parse_else().inspect(|block| {
                end = block.span;
            })
        } else {
            None
        };
        Expr {
            kind: ExprKind::If {
                cond: Box::new(cond),
                then,
                else_,
            },
            span: if_tok.span.to(end),
        }
    }

    /// 已在 `else` 上：消费 `else` `:` 与分支。
    fn parse_else(&mut self) -> Option<Block> {
        self.bump();
        self.expect(&TokenKind::Colon, " else 后面的 `:`")?;
        Some(self.parse_branch("else 分支"))
    }

    /// `:` 之后：同一行表达式，或换行后的缩进块。
    fn parse_branch(&mut self, what: &str) -> Block {
        if self.at(&TokenKind::Newline) {
            self.bump();
            return self.parse_indented_block(what);
        }
        let expr = self.parse_expr(0);
        let span = expr.span;
        Block {
            items: vec![BlockItem::Expr(Box::new(expr))],
            span,
        }
    }

    // ---- case 与模式 ----

    /// `case 被匹配值:` 换行缩进的 `模式 [if 守卫] -> 分支`；没有被匹配值时是一排守卫。
    fn parse_case(&mut self) -> Expr {
        let case_tok = self.bump();
        // 被匹配值根部的 `(a, b):` 是括号表达式 + case 的冒号，不是 lambda（与 if 条件同理）。
        let saved = (self.in_if_cond, self.if_cond_parens);
        self.in_if_cond = true;
        self.if_cond_parens = 0;
        let scrutinee = if self.at(&TokenKind::Colon) {
            None
        } else {
            Some(self.parse_expr(0))
        };
        self.in_if_cond = saved.0;
        self.if_cond_parens = saved.1;
        if self
            .expect(&TokenKind::Colon, " case 被匹配值后面的 `:`")
            .is_none()
        {
            return self.error_expr(case_tok.span.to(self.prev_span_end()));
        }
        if !self.at(&TokenKind::Newline) {
            let span = self.peek_span();
            self.error(
                codes::SYNTAX,
                span,
                "case 的分支要另起一行并缩进（`case x:` 之后不能直接写分支）",
            );
            self.skip_to_line_end();
            return self.error_expr(case_tok.span.to(span));
        }
        self.bump();
        if !self.at(&TokenKind::Indent) {
            let span = self.peek_span();
            self.error(codes::SYNTAX, span, "case 需要缩进的分支块");
            return self.error_expr(case_tok.span.to(span));
        }
        self.bump();
        let mut branches: Vec<Branch> = Vec::new();
        loop {
            match self.peek() {
                TokenKind::Newline => {
                    self.bump();
                }
                TokenKind::Dedent | TokenKind::Eof => break,
                TokenKind::Indent => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "意外的缩进");
                    self.skip_block();
                }
                _ => branches.push(self.parse_case_branch()),
            }
        }
        if self.at(&TokenKind::Dedent) {
            self.bump();
        }
        let span = case_tok
            .span
            .to(branches.last().map_or(case_tok.span, |b| b.span));
        if branches.is_empty() {
            self.error(codes::SYNTAX, span, "case 至少要有一个分支");
            return self.error_expr(span);
        }
        Expr {
            kind: ExprKind::Case(Box::new(CaseExpr {
                scrutinee,
                branches,
            })),
            span,
        }
    }

    /// 一个分支：`模式 [if 条件] -> 表达式` 或 `->` 换行缩进的块。
    fn parse_case_branch(&mut self) -> Branch {
        let start = self.peek_span();
        let pattern = self.parse_pattern();
        let guard = if self.at(&TokenKind::If) {
            self.bump();
            Some(self.parse_expr(0))
        } else {
            None
        };
        if !self.at(&TokenKind::Arrow(ArrowKind::PURE)) {
            let span = self.peek_span();
            let found = self.peek().describe();
            self.error(
                codes::SYNTAX,
                span,
                format!("期望分支的 `->`，发现 {found}"),
            );
            self.skip_to_line_end();
            return Branch {
                pattern,
                guard,
                body: Block {
                    items: Vec::new(),
                    span,
                },
                span: start.to(span),
            };
        }
        self.bump();
        let body = self.parse_branch_body();
        let span = start.to(body.span);
        Branch {
            pattern,
            guard,
            body,
            span,
        }
    }

    /// 分支的 `->` 之后：同一行表达式，或换行后的缩进块。
    fn parse_branch_body(&mut self) -> Block {
        if self.at(&TokenKind::Newline) {
            self.bump();
            return self.parse_indented_block("case 分支体");
        }
        let expr = self.parse_expr(0);
        let span = expr.span;
        // 块体 lambda / if / case 已消费自己的 Dedent，当前 token 属于外层的下一项。
        if !self.last_bump_was_dedent {
            self.end_of_line();
        }
        Block {
            items: vec![BlockItem::Expr(Box::new(expr))],
            span,
        }
    }

    /// 模式（记递归层数）：`_`、字面量、绑定名、构造器模式、元组模式。
    fn parse_pattern(&mut self) -> Pattern {
        let span = self.peek_span();
        if self.depth >= self.nesting_limit {
            self.nesting_error(span);
            return Pattern {
                kind: PatternKind::Error,
                span,
            };
        }
        self.depth += 1;
        let pattern = self.parse_pattern_inner(true);
        self.depth -= 1;
        pattern
    }

    /// `allow_arg`：构造器模式能否直接带一个原子实参。实参位置上不允许（`Err Some v` 要写
    /// `Err (Some v)`，“本身是应用的实参才括起来”），否则多出来的名字会落成“期望 `->`”。
    fn parse_pattern_inner(&mut self, allow_arg: bool) -> Pattern {
        let span = self.peek_span();
        let lit = |p: &mut Parser, lit: Lit| {
            let end = p.prev_span_end();
            Pattern {
                kind: PatternKind::Lit(lit),
                span: span.to(end),
            }
        };
        match self.peek().clone() {
            TokenKind::Int(n) => {
                self.bump();
                lit(self, Lit::Int(n))
            }
            TokenKind::Char(c) => {
                self.bump();
                lit(self, Lit::Char(c))
            }
            TokenKind::True => {
                self.bump();
                lit(self, Lit::Bool(true))
            }
            TokenKind::False => {
                self.bump();
                lit(self, Lit::Bool(false))
            }
            TokenKind::Str(_) => {
                let expr = self.parse_string_lit();
                match expr.kind {
                    ExprKind::Lit(l @ Lit::Str(_)) if !matches!(&l, Lit::Str(parts) if parts.iter().any(|p| matches!(p, StrPart::Interp(_)))) => {
                        Pattern {
                            kind: PatternKind::Lit(l),
                            span: expr.span,
                        }
                    }
                    _ => {
                        self.unsupported(expr.span, "模式里插值的字符串字面量");
                        Pattern {
                            kind: PatternKind::Error,
                            span: expr.span,
                        }
                    }
                }
            }
            TokenKind::Minus => {
                self.bump();
                match self.peek().clone() {
                    TokenKind::Int(n) => {
                        self.bump();
                        lit(self, Lit::Int(format!("-{n}")))
                    }
                    _ => {
                        let at = self.peek_span();
                        let found = self.peek().describe();
                        self.error(
                            codes::SYNTAX,
                            at,
                            format!("模式里的 `-` 后面要是整数字面量，发现 {found}"),
                        );
                        Pattern {
                            kind: PatternKind::Error,
                            span: span.to(at),
                        }
                    }
                }
            }
            TokenKind::LParen => self.parse_paren_pattern(),
            TokenKind::Ident(s) if s == "_" => {
                self.bump();
                Pattern {
                    kind: PatternKind::Wild,
                    span,
                }
            }
            TokenKind::Ident(s) if s.chars().next().is_some_and(char::is_uppercase) => {
                self.bump();
                if self.at(&TokenKind::Dot) {
                    // `Core.Circle`：模块名要小写。不吃掉整段会落成“期望 `->`”的级联错误。
                    let at = self.peek_span();
                    self.error(
                        codes::SYNTAX,
                        at,
                        "模块名要小写开头：模块限定的构造器模式写 `模块.构造器`（`core.Circle`）",
                    );
                    self.skip_dotted_path();
                    self.skip_pattern_args_after_error();
                    return Pattern {
                        kind: PatternKind::Error,
                        span: span.to(self.prev_span_end()),
                    };
                }
                self.finish_ctor_pattern(span, None, Ident { name: s, span }, allow_arg)
            }
            TokenKind::Ident(s) => {
                self.bump();
                let name = Ident { name: s, span };
                if self.at(&TokenKind::Dot) {
                    // `core.Circle x` / `core.None`：模块限定构造器模式（M7a）。
                    return self.parse_qualified_ctor_pattern(name, allow_arg);
                }
                if self.at(&TokenKind::Colon) {
                    self.bump();
                    let ty = self.parse_type();
                    Pattern {
                        span: span.to(ty.span),
                        kind: PatternKind::Typed {
                            name,
                            ty,
                            local: None,
                        },
                    }
                } else {
                    Pattern {
                        kind: PatternKind::Binding { name, local: None },
                        span,
                    }
                }
            }
            _ => {
                let found = self.peek().describe();
                self.error(codes::SYNTAX, span, format!("期望模式，发现 {found}"));
                Pattern {
                    kind: PatternKind::Error,
                    span,
                }
            }
        }
    }

    /// 构造器模式的公共尾巴：`{字段}` 或原子实参（`Circle x` 与 `core.Circle x` 共用）。
    fn finish_ctor_pattern(
        &mut self,
        span: Span,
        module: Option<Ident>,
        name: Ident,
        allow_arg: bool,
    ) -> Pattern {
        let mut pattern = CtorPattern {
            module,
            name,
            ctor: None,
            args: Vec::new(),
            fields: Vec::new(),
            rest: false,
        };
        if self.at(&TokenKind::LBrace) {
            let open = self.bump();
            self.parse_pattern_fields(&mut pattern, open.span);
        } else if allow_arg && self.starts_pattern_arg() {
            // 设计里载荷至多一个；多写的（`Cat a b`）照常收下，由检查器报 E3003。
            while self.starts_pattern_arg() {
                if self.at(&TokenKind::Minus) {
                    let at = self.peek_span();
                    self.error(
                        codes::SYNTAX,
                        at,
                        format!("模式里的负数字面量要加括号：`{} (-1)`", pattern.name.name),
                    );
                    break;
                }
                let arg = self.parse_pattern_inner(false);
                pattern.args.push(arg);
            }
        }
        Pattern {
            kind: PatternKind::Ctor(Box::new(pattern)),
            span: span.to(self.prev_span_end()),
        }
    }

    /// 小写名字后跟着 `.`：模块限定构造器模式 `core.Circle x` / `core.None`（M7a）。
    /// 与类型位同一口径：只接受单个 `模块.构造器`，更长的点路径报 E4001 并跳过，
    /// 不错误解析成嵌套限定。
    fn parse_qualified_ctor_pattern(&mut self, module: Ident, allow_arg: bool) -> Pattern {
        let start = module.span;
        self.bump(); // `.`
        let name = match self.peek() {
            TokenKind::Ident(_) => {
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return Pattern {
                        kind: PatternKind::Error,
                        span: start.to(t.span),
                    };
                };
                Ident {
                    name: s,
                    span: t.span,
                }
            }
            _ => {
                let span = self.peek_span();
                let found = self.peek().describe();
                self.error(
                    codes::SYNTAX,
                    span,
                    format!(
                        "模块限定的构造器模式写 `模块.构造器`（`core.Circle`），`.` 后面发现 {found}"
                    ),
                );
                return Pattern {
                    kind: PatternKind::Error,
                    span: start.to(span),
                };
            }
        };
        if self.at(&TokenKind::Dot) {
            let span = self.peek_span();
            self.unsupported(
                span,
                "多段点路径的构造器模式：只支持单个模块限定 `core.Circle`",
            );
            self.skip_dotted_path();
            self.skip_pattern_args_after_error();
            return Pattern {
                kind: PatternKind::Error,
                span: start.to(self.prev_span_end()),
            };
        }
        if !name.is_upper() {
            self.error(
                codes::SYNTAX,
                name.span,
                format!("模块限定的构造器名要大写开头：`{}`", name.name),
            );
        }
        self.finish_ctor_pattern(start, Some(module), name, allow_arg)
    }

    /// 模式已报错（Error 节点）后的恢复：把后面的原子实参一起吃掉，
    /// 避免它们落成“期望 `->`”的级联错误。
    fn skip_pattern_args_after_error(&mut self) {
        while self.starts_pattern_arg() {
            self.parse_pattern_inner(false);
        }
    }

    fn starts_pattern_arg(&self) -> bool {
        matches!(
            self.peek(),
            TokenKind::Int(_)
                | TokenKind::Char(_)
                | TokenKind::Str(_)
                | TokenKind::True
                | TokenKind::False
                | TokenKind::LParen
                | TokenKind::Ident(_)
        )
    }

    /// 已消费 `(`：`()` 单元字面量、括号模式、元组模式。
    fn parse_paren_pattern(&mut self) -> Pattern {
        let open = self.bump();
        if self.at(&TokenKind::RParen) {
            let r = self.bump();
            return Pattern {
                kind: PatternKind::Lit(Lit::Unit),
                span: open.span.to(r.span),
            };
        }
        let mut first = self.parse_pattern();
        if self.at(&TokenKind::Comma) {
            let mut elems = vec![first];
            loop {
                self.bump(); // `,`
                if self.at(&TokenKind::RParen) {
                    let r = self.bump();
                    if elems.len() < 2 {
                        self.error(
                            codes::SYNTAX,
                            open.span.to(r.span),
                            "元组模式至少需要两个元素",
                        );
                        return Pattern {
                            kind: PatternKind::Error,
                            span: open.span.to(r.span),
                        };
                    }
                    return Pattern {
                        kind: PatternKind::Tuple(elems),
                        span: open.span.to(r.span),
                    };
                }
                elems.push(self.parse_pattern());
                match self.peek() {
                    TokenKind::Comma => {}
                    TokenKind::RParen => {
                        let r = self.bump();
                        return Pattern {
                            kind: PatternKind::Tuple(elems),
                            span: open.span.to(r.span),
                        };
                    }
                    _ => {
                        let span = self.peek_span();
                        self.error(
                            codes::SYNTAX,
                            span,
                            "元组模式元素之间要有 `,`，或以 `)` 结束",
                        );
                        self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                        return Pattern {
                            kind: PatternKind::Error,
                            span: open.span.to(span),
                        };
                    }
                }
            }
        }
        match self.expect(&TokenKind::RParen, "模式的 `)`") {
            Some(r) => first.span = open.span.to(r.span),
            None => self.skip_balanced(TokenKind::LParen, TokenKind::RParen),
        }
        first
    }

    /// 已消费 `{`：记录载荷的字段模式。`名` 是简写绑定，`名: 模式` 按名字匹配，`_` 按位置
    /// 丢弃一个字段，`..` 收尾（只能一次、放最后）。
    fn parse_pattern_fields(&mut self, pattern: &mut CtorPattern, open: Span) {
        loop {
            match self.peek().clone() {
                TokenKind::RBrace => {
                    let r = self.bump();
                    if pattern.fields.is_empty() && !pattern.rest {
                        let span = open.to(r.span);
                        self.error(
                            codes::SYNTAX,
                            span,
                            "空记录模式 `{}`：用 `{..}` 匹配全部字段，或至少列出一个字段",
                        );
                    }
                    return;
                }
                TokenKind::DotDot => {
                    self.bump();
                    pattern.rest = true;
                    match self.expect(&TokenKind::RBrace, "记录模式 `..` 后面的 `}`") {
                        Some(_) => return,
                        None => {
                            self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                            return;
                        }
                    }
                }
                TokenKind::Ident(s) if s == "_" => {
                    let t = self.bump();
                    pattern.fields.push(PatternField {
                        name: None,
                        pattern: Pattern {
                            kind: PatternKind::Wild,
                            span: t.span,
                        },
                    });
                }
                TokenKind::Ident(s) => {
                    let t = self.bump();
                    let name = Ident {
                        name: s,
                        span: t.span,
                    };
                    let inner = if self.at(&TokenKind::Colon) {
                        self.bump();
                        self.parse_pattern()
                    } else {
                        Pattern {
                            kind: PatternKind::Binding {
                                name: name.clone(),
                                local: None,
                            },
                            span: t.span,
                        }
                    };
                    pattern.fields.push(PatternField {
                        name: Some(name),
                        pattern: inner,
                    });
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("记录模式的字段是 `名`、`名: 模式`、`_` 或 `..`，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return;
                }
            }
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RBrace) {
                        self.bump();
                        return;
                    }
                }
                TokenKind::RBrace => {
                    self.bump();
                    return;
                }
                _ => {
                    let span = self.peek_span();
                    self.error(
                        codes::SYNTAX,
                        span,
                        "记录模式字段之间要有 `,`，或以 `}` 结束",
                    );
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return;
                }
            }
        }
    }

    // ---- 类型 ----

    /// 与 `parse_expr` 一样记递归层数：`(((((Int)))))` 不能把 parser 栈打穿。
    fn parse_type(&mut self) -> Type {
        if self.depth >= self.nesting_limit {
            let span = self.peek_span();
            self.nesting_error(span);
            return self.error_type(span);
        }
        self.depth += 1;
        let ty = self.parse_type_inner();
        self.depth -= 1;
        ty
    }

    fn parse_type_inner(&mut self) -> Type {
        let head = self.parse_type_atom();
        let head_span = head.span;
        match head.kind {
            TypeKind::Name(name) => {
                let (mut args, used_angle, end) = if self.at(&TokenKind::Lt) {
                    let (args, end) = self.parse_angle_type_args();
                    (args, true, end)
                } else {
                    (Vec::new(), false, head_span)
                };
                if self.at_type_atom() {
                    let legacy_start = self.peek_span();
                    if used_angle {
                        self.error(
                            codes::SYNTAX,
                            legacy_start,
                            "不能混用 `Type<A>` 与旧式空格类型实参；请统一使用 `<...>`",
                        );
                    }
                    while self.at_type_atom() {
                        args.push(self.parse_type_atom());
                    }
                    let end = args.last().map_or(head_span, |a| a.span);
                    if !used_angle && Self::legacy_generic_head(&name.name) {
                        self.deprecated(
                            head_span.to(end),
                            "旧式空格类型应用已弃用：改写为 `Type<A, B>`",
                        );
                    }
                    return Type {
                        kind: TypeKind::App { head: name, args },
                        span: head_span.to(end),
                    };
                }
                if args.is_empty() && !used_angle {
                    Type {
                        kind: TypeKind::Name(name),
                        span: head_span,
                    }
                } else {
                    Type {
                        kind: TypeKind::App { head: name, args },
                        span: head_span.to(end),
                    }
                }
            }
            TypeKind::Qualified {
                module,
                name,
                mut args,
            } => {
                let (used_angle, mut end) = if self.at(&TokenKind::Lt) {
                    let (parsed, end) = self.parse_angle_type_args();
                    args = parsed;
                    (true, end)
                } else {
                    (false, head_span)
                };
                if self.at_type_atom() {
                    if used_angle {
                        self.error(
                            codes::SYNTAX,
                            self.peek_span(),
                            "不能混用限定类型的 `<...>` 与旧式空格类型实参",
                        );
                    }
                    while self.at_type_atom() {
                        args.push(self.parse_type_atom());
                    }
                    end = args.last().map_or(head_span, |a| a.span);
                    if !used_angle {
                        self.deprecated(
                            head_span.to(end),
                            "旧式空格类型应用已弃用：改写为 `module.Type<A, B>`",
                        );
                    }
                }
                Type {
                    kind: TypeKind::Qualified { module, name, args },
                    span: head_span.to(end),
                }
            }
            kind => Type {
                kind,
                span: head_span,
            },
        }
    }

    fn parse_angle_type_args(&mut self) -> (Vec<Type>, Span) {
        let open = self.bump();
        debug_assert_eq!(open.kind, TokenKind::Lt);
        let mut args = Vec::new();
        let mut end;
        self.skip_angle_layout();
        if self.at(&TokenKind::Gt) {
            end = self.bump().span;
            self.error(
                codes::SYNTAX,
                open.span.to(end),
                "类型实参表 `<...>` 不能为空",
            );
            return (args, open.span.to(end));
        }
        loop {
            self.skip_angle_layout();
            let arg = self.parse_type();
            end = arg.span;
            args.push(arg);
            self.skip_angle_layout();
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    self.skip_angle_layout();
                    if self.at(&TokenKind::Gt) {
                        end = self.bump().span;
                        break;
                    }
                }
                TokenKind::Gt => {
                    end = self.bump().span;
                    break;
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("类型实参之间要有 `,`，或以 `>` 结束，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::Lt, TokenKind::Gt);
                    break;
                }
            }
        }
        (args, open.span.to(end))
    }

    fn skip_angle_layout(&mut self) {
        while matches!(
            self.peek(),
            TokenKind::Newline | TokenKind::Indent | TokenKind::Dedent
        ) {
            self.bump();
        }
    }

    fn legacy_generic_head(name: &str) -> bool {
        name.starts_with(|c: char| c.is_ascii_uppercase())
            && !matches!(
                name,
                "Int"
                    | "Bool"
                    | "String"
                    | "Str"
                    | "Char"
                    | "Out"
                    | "In"
                    | "Fs"
                    | "File"
                    | "IntErr"
                    | "FsErr"
            )
    }

    fn at_type_atom(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(s) if s != "where")
            || matches!(self.peek(), TokenKind::LParen | TokenKind::LBracket)
    }

    fn parse_type_atom(&mut self) -> Type {
        let span = self.peek_span();
        match self.peek() {
            TokenKind::Ident(_) => {
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return self.error_type(t.span);
                };
                let ident = Ident {
                    name: s,
                    span: t.span,
                };
                if ident.name == "String" {
                    self.deprecated(t.span, "文本类型 `String` 已改名为 `Str`");
                }
                if self.at(&TokenKind::Dot) {
                    return self.parse_qualified_type(ident);
                }
                Type {
                    kind: TypeKind::Name(ident),
                    span: t.span,
                }
            }
            TokenKind::LBracket => {
                self.bump();
                let inner = self.parse_type();
                let end = self
                    .expect(&TokenKind::RBracket, " `]`")
                    .map_or(inner.span, |t| t.span);
                Type {
                    kind: TypeKind::List(Box::new(inner)),
                    span: span.to(end),
                }
            }
            TokenKind::LBrace => {
                self.bump();
                self.parse_record_type(span)
            }
            TokenKind::LParen => self.parse_paren_type(),
            _ => {
                let found = self.peek().describe();
                self.error(codes::SYNTAX, span, format!("期望类型，发现 {found}"));
                self.error_type(span)
            }
        }
    }

    /// 已解析一个标识符且当前是 `.`：模块限定类型 `core.Shape` / `core.Box Int`（M7a）。
    /// 只接受单个 `NAME.CNAME`：模块名小写、类型名大写；更长的点路径（`a.b.C`）报 E4001
    /// 并跳过整段（连后面的类型实参一起），不把它错解析成嵌套限定。
    fn parse_qualified_type(&mut self, module: Ident) -> Type {
        let start = module.span;
        self.bump(); // `.`
        let name = match self.peek() {
            TokenKind::Ident(_) => {
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return self.error_type(start.to(t.span));
                };
                Ident {
                    name: s,
                    span: t.span,
                }
            }
            _ => {
                let span = self.peek_span();
                let found = self.peek().describe();
                self.error(
                    codes::SYNTAX,
                    span,
                    format!("模块限定的类型写 `模块.类型名`（`core.Shape`），`.` 后面发现 {found}"),
                );
                return self.error_type(start.to(span));
            }
        };
        if self.at(&TokenKind::Dot) {
            let span = self.peek_span();
            self.unsupported(span, "多段点路径的类型名：只支持单个模块限定 `core.Shape`");
            self.skip_dotted_path();
            while self.at_type_atom() {
                self.parse_type_atom();
            }
            return self.error_type(start.to(self.prev_span_end()));
        }
        if module.name.chars().next().is_some_and(char::is_uppercase) {
            self.error(
                codes::SYNTAX,
                module.span,
                format!("模块名要小写开头：`{}`", module.name),
            );
        }
        if !name.is_upper() {
            self.error(
                codes::SYNTAX,
                name.span,
                format!("模块限定的类型名要大写开头：`{}`", name.name),
            );
        }
        Type {
            kind: TypeKind::Qualified {
                module,
                name: name.clone(),
                args: Vec::new(),
            },
            span: start.to(name.span),
        }
    }

    /// 错误恢复：吃掉剩下的 `.segment` 序列。
    fn skip_dotted_path(&mut self) {
        while self.at(&TokenKind::Dot) {
            self.bump();
            if matches!(self.peek(), TokenKind::Ident(_)) {
                self.bump();
            } else {
                break;
            }
        }
    }

    /// 已消费 `{`：记录类型 `{x: Int, y: String}`。空记录类型 `{}` 在设计里不存在，明确拒绝。
    fn parse_record_type(&mut self, open: Span) -> Type {
        if self.at(&TokenKind::RBrace) {
            let span = open.to(self.peek_span());
            self.unsupported(span, "空记录类型 `{}`");
            self.bump();
            return self.error_type(span);
        }
        match self.parse_record_fields(open, "记录类型") {
            Some((fields, span)) => Type {
                kind: TypeKind::Record(fields),
                span,
            },
            None => self.error_type(open),
        }
    }

    /// 记录类型的字段表 `名: 类型, …`（已消费 `{`，消费到配对的 `}`）。失败时跳到 `}`。
    fn parse_record_fields(
        &mut self,
        open: Span,
        what: &str,
    ) -> Option<(Vec<TypeRecordField>, Span)> {
        let mut fields = Vec::new();
        loop {
            let name = match self.peek() {
                TokenKind::Ident(_) => {
                    let t = self.bump();
                    let TokenKind::Ident(s) = t.kind else {
                        return None;
                    };
                    Ident {
                        name: s,
                        span: t.span,
                    }
                }
                _ => {
                    let span = self.peek_span();
                    let found = self.peek().describe();
                    self.error(
                        codes::SYNTAX,
                        span,
                        format!("{what}的字段是 `名: 类型`，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return None;
                }
            };
            if self
                .expect(&TokenKind::Colon, "记录字段名后面的 `:`")
                .is_none()
            {
                self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                return None;
            }
            let ty = self.parse_type();
            fields.push(TypeRecordField { name, ty });
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RBrace) {
                        let r = self.bump();
                        return Some((fields, open.to(r.span)));
                    }
                }
                TokenKind::RBrace => {
                    let r = self.bump();
                    return Some((fields, open.to(r.span)));
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "记录字段之间要有 `,`，或以 `}` 结束");
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return None;
                }
            }
        }
    }

    /// 已消费 `(`：`()`、`(Int)`、`(a, b)`、`(x: Int, ...)`，后面可接箭头与返回类型。
    /// 没有箭头时：参数全部无名 → 一个参数是括号类型、多个是 tuple；参数有名字 → 省略了箭头
    /// 与返回类型的函数类型（顶层声明据此做成返回类型推断的函数声明，其余位置由检查器拒绝）。
    fn parse_paren_type(&mut self) -> Type {
        let open = self.bump();
        if self.at(&TokenKind::RParen) {
            let r = self.bump();
            if self.at_arrow() {
                return self.parse_fn_type(open.span, Vec::new());
            }
            return Type {
                kind: TypeKind::Unit,
                span: open.span.to(r.span),
            };
        }
        let mut params = Vec::new();
        let mut trailing_comma = false;
        loop {
            params.push(self.parse_type_param());
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                    if self.at(&TokenKind::RParen) {
                        self.bump();
                        trailing_comma = true;
                        break;
                    }
                }
                TokenKind::RParen => {
                    self.bump();
                    break;
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "参数之间要有 `,`，或以 `)` 结束");
                    self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
                    break;
                }
            }
        }
        if self.at_arrow() {
            return self.parse_fn_type(open.span, params);
        }
        if params.iter().all(|p| p.name.is_none()) {
            if params.len() == 1 {
                if trailing_comma {
                    let span = open.span.to(params[0].span);
                    self.error(codes::SYNTAX, span, "元组类型至少需要两个元素");
                    return self.error_type(span);
                }
                return params.remove(0).ty;
            }
            let span = open.span.to(params.last().map_or(open.span, |p| p.span));
            return Type {
                kind: TypeKind::Tuple(params.into_iter().map(|p| p.ty).collect()),
                span,
            };
        }
        if params.iter().all(|p| p.name.is_some()) && self.at_type_start() {
            // `f: (x: Int) Int = …`：省略了箭头却写着返回类型。
            let span = self.peek_span();
            self.error(
                codes::SYNTAX,
                span,
                "省略 `->` 时不能写返回类型：写 `(x: Int) -> Int`，或连箭头带返回类型一起省略 `(x: Int)`",
            );
            let _ = self.parse_type();
            return self.error_type(open.span.to(self.prev_span_end()));
        }
        Type {
            kind: TypeKind::Fn {
                params,
                ret: None,
                arrow: None,
            },
            span: open.span.to(self.prev_span_end()),
        }
    }

    /// 已消费参数表、当前 token 是箭头：`-> Ret` / `~> Ret` …。箭头后面必须紧跟返回类型：
    /// 效应箭头不能单独出现，纯函数要省就连箭头一起省（`double: (x: Int) = x * 2`）。
    fn parse_fn_type(&mut self, open: Span, params: Vec<TypeParam>) -> Type {
        let TokenKind::Arrow(arrow) = self.bump().kind else {
            return self.error_type(open);
        };
        let end = self.prev_span_end();
        if !self.at_type_start() {
            let span = self.peek_span();
            let found = self.peek().describe();
            let message = if arrow == ArrowKind::PURE {
                format!("`->` 后面要写返回类型，发现 {found}；纯函数可以连箭头带返回类型一起省略：`名字: (x: Int) = …`")
            } else {
                format!(
                    "`{arrow}` 后面要写返回类型，发现 {found}：效应箭头不能单独出现（只有纯函数可以连 `->` 和返回类型一起省略）"
                )
            };
            self.error(codes::SYNTAX, span, message);
            // 已报错：保留函数类型的形状，声明层面落成 Error 不再级联。
            return Type {
                kind: TypeKind::Fn {
                    params,
                    ret: None,
                    arrow: Some(arrow),
                },
                span: open.to(end),
            };
        }
        let ret = self.parse_type();
        let span = open.to(ret.span);
        Type {
            kind: TypeKind::Fn {
                params,
                ret: Some(Box::new(ret)),
                arrow: Some(arrow),
            },
            span,
        }
    }

    fn at_arrow(&self) -> bool {
        matches!(self.peek(), TokenKind::Arrow(_))
    }

    /// 当前 token 能否开始一个类型（`parse_type_atom` 接受的四种开头，含记录类型 `{`）。
    fn at_type_start(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(s) if s != "where")
            || matches!(
                self.peek(),
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace
            )
    }

    fn parse_type_param(&mut self) -> TypeParam {
        let span = self.peek_span();
        if matches!(self.peek(), TokenKind::Ident(_)) && matches!(self.peek_at(1), TokenKind::Colon)
        {
            let n = self.bump();
            self.bump(); // ':'
            let ty = self.parse_type();
            let TokenKind::Ident(s) = n.kind else {
                return TypeParam {
                    name: None,
                    span,
                    ty,
                };
            };
            TypeParam {
                name: Some(Ident {
                    name: s,
                    span: n.span,
                }),
                span: n.span.to(ty.span),
                ty,
            }
        } else {
            let ty = self.parse_type();
            TypeParam {
                name: None,
                span: ty.span,
                ty,
            }
        }
    }

    /// 最近一次 `bump` 取走的 token 的结束位置（该槽位现在放着占位 Eof）。
    fn prev_span_end(&self) -> Span {
        self.tokens[self.pos.saturating_sub(1)].span
    }
}

/// `x[…]` 里的内容：单个下标，或两端可省的切片。
enum Bracket {
    Index(Expr),
    Slice {
        start: Option<Expr>,
        end: Option<Expr>,
        inclusive: bool,
    },
}

/// 参数全部命名的函数类型 → 函数声明；`ret` 原样保留（`None` 是省略的返回类型），
/// `arrow` 是声明的箭头（省略时调用方传 `PURE`）。
fn func_decl(
    ty: Type,
    arrow: ArrowKind,
    body: Block,
    static_params: Vec<Ident>,
    bounds: Vec<WhereBound>,
) -> DeclKind {
    let TypeKind::Fn { params, ret, .. } = ty.kind else {
        return DeclKind::Error;
    };
    let params = params
        .into_iter()
        .map(|p| Param {
            name: p.name.unwrap_or(Ident {
                name: String::new(),
                span: p.span,
            }),
            ty: p.ty,
            span: p.span,
            local: None,
        })
        .collect();
    DeclKind::Func(FuncDecl {
        owner: None,
        static_params,
        bounds,
        params,
        ret: ret.map(|r| *r),
        arrow,
        body,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::Label;
    use crate::lexer::lex;

    fn tokens(src: &str) -> Vec<Token> {
        let (tokens, diags) = lex(src);
        assert!(diags.is_empty(), "{diags:#?}");
        tokens
    }

    fn parse_ok(src: &str) -> Program {
        let (program, diags) = parse(tokens(src));
        assert!(diags.is_empty(), "{diags:#?}");
        program
    }

    fn parse_diags(src: &str) -> Vec<Diagnostic> {
        let (_, diags) = parse(tokens(src));
        diags
    }

    /// 把表达式源码放进函数体，返回函数体的唯一表达式（多行源码按 4 空格缩进续行）。
    fn body_expr(src: &str) -> Expr {
        let program = parse_ok(&format!("f: (a: Int) -> Int =\n    {src}\n"));
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!("expected function")
        };
        match &f.body.items[..] {
            [BlockItem::Expr(e)] => (**e).clone(),
            _ => panic!("expected single expression, got {:#?}", f.body),
        }
    }

    fn func_body(program: &Program) -> &Block {
        match &program.decls[0].kind {
            DeclKind::Func(f) => &f.body,
            other => panic!("expected function, got {other:?}"),
        }
    }

    /// 忽略 Span 的结构描述，用来测优先级与结合性。
    fn shape(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Lit(Lit::Int(n)) => format!("Int({n})"),
            ExprKind::Lit(Lit::Bool(b)) => format!("Bool({b})"),
            ExprKind::Lit(Lit::Unit) => "()".to_string(),
            ExprKind::Lit(Lit::Str(parts)) => format!("Str({parts:?})"),
            ExprKind::Lit(Lit::Char(c)) => format!("Char({c})"),
            ExprKind::Name(i) => i.name.clone(),
            ExprKind::Var(v) => format!("{v:?}"),
            ExprKind::Unary { op, operand } => format!("{op:?}({})", shape(operand)),
            ExprKind::Binary { op, lhs, rhs } => format!("{op:?}({}, {})", shape(lhs), shape(rhs)),
            ExprKind::Call { callee, args } => format!(
                "Call({}, {})",
                shape(callee),
                args.iter().map(shape).collect::<Vec<_>>().join(", ")
            ),
            ExprKind::If { cond, then, else_ } => format!(
                "If({}, {}, {})",
                shape(cond),
                block_shape(then),
                else_
                    .as_ref()
                    .map(block_shape)
                    .unwrap_or_else(|| "None".to_string())
            ),
            ExprKind::Lambda { params, body } => format!(
                "Lambda(({}): {})",
                params
                    .iter()
                    .map(|p| p.name.name.clone())
                    .collect::<Vec<_>>()
                    .join(", "),
                block_shape(body)
            ),
            ExprKind::Block(b) => format!("Block({})", block_shape(b)),
            ExprKind::Tuple(elems) => format!(
                "Tuple({})",
                elems.iter().map(shape).collect::<Vec<_>>().join(", ")
            ),
            ExprKind::List(elems) => format!(
                "List({})",
                elems.iter().map(shape).collect::<Vec<_>>().join(", ")
            ),
            ExprKind::Record(fields) => format!(
                "Record({})",
                fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name.name, shape(&f.value)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ExprKind::Member { obj, name } => format!("{}.{}", shape(obj), name.name),
            ExprKind::With { obj, fields } => format!(
                "With({}, {})",
                shape(obj),
                fields
                    .iter()
                    .map(|f| format!("{}: {}", f.name.name, shape(&f.value)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ExprKind::Index { obj, index } => {
                format!("Index({}, {})", shape(obj), shape(index))
            }
            ExprKind::Slice {
                obj,
                start,
                end,
                inclusive,
            } => format!(
                "Slice({}, {:?}, {:?}, {inclusive})",
                shape(obj),
                start.as_ref().map(|e| shape(e)),
                end.as_ref().map(|e| shape(e))
            ),
            ExprKind::Case(case) => format!("Case({case:?})"),
            ExprKind::Error => "Error".to_string(),
        }
    }

    fn block_shape(b: &Block) -> String {
        let items: Vec<String> = b
            .items
            .iter()
            .map(|it| match it {
                BlockItem::Let(l) => format!(
                    "{} {} = {}",
                    if l.mutable { "var" } else { "let" },
                    l.name.name,
                    shape(&l.init)
                ),
                BlockItem::Assign(a) => {
                    format!("assign {} {:?} {}", a.name.name, a.op, shape(&a.value))
                }
                BlockItem::EarlyReturn(e) => format!("early {:?} <- {}", e.name, shape(&e.init)),
                BlockItem::Expr(e) => shape(e),
            })
            .collect();
        format!("[{}]", items.join("; "))
    }

    #[test]
    fn parses_double_example() {
        let program = parse_ok("double: (x: Int) -> Int = x * 2\n");
        assert_eq!(program.decls.len(), 1);
        let d = &program.decls[0];
        assert_eq!(d.name.name, "double");
        assert_eq!(d.span, Span::new(0, 31));
        let DeclKind::Func(f) = &d.kind else {
            panic!("expected function")
        };
        assert_eq!(f.params.len(), 1);
        assert_eq!(f.params[0].name.name, "x");
        assert!(matches!(&f.params[0].ty.kind, TypeKind::Name(i) if i.name == "Int"));
        assert!(matches!(&f.ret.as_ref().unwrap().kind, TypeKind::Name(i) if i.name == "Int"));
        assert_eq!(block_shape(&f.body), "[Mul(x, Int(2))]");
    }

    #[test]
    fn precedence_and_associativity() {
        assert_eq!(
            shape(&body_expr("1 + 2 * 3")),
            "Add(Int(1), Mul(Int(2), Int(3)))"
        );
        assert_eq!(
            shape(&body_expr("(1 + 2) * 3")),
            "Mul(Add(Int(1), Int(2)), Int(3))"
        );
        assert_eq!(
            shape(&body_expr("1 - 2 - 3")),
            "Sub(Sub(Int(1), Int(2)), Int(3))"
        );
        assert_eq!(
            shape(&body_expr("2 ^ 3 ^ 2")),
            "Pow(Int(2), Pow(Int(3), Int(2)))"
        );
        assert_eq!(shape(&body_expr("-2 ^ 2")), "Neg(Pow(Int(2), Int(2)))");
        assert_eq!(shape(&body_expr("-x * 2")), "Mul(Neg(x), Int(2))");
        assert_eq!(shape(&body_expr("3 - -2")), "Sub(Int(3), Neg(Int(2)))");
        assert_eq!(shape(&body_expr("a - 1")), "Sub(a, Int(1))");
        assert_eq!(
            shape(&body_expr("f(1) + g(2, 3) * 4")),
            "Add(Call(f, Int(1)), Mul(Call(g, Int(2), Int(3)), Int(4)))"
        );
        assert_eq!(
            shape(&body_expr("f(-1)(2)")),
            "Call(Call(f, Neg(Int(1))), Int(2))"
        );
        assert_eq!(shape(&body_expr("a || b && c")), "Or(a, And(b, c))");
        assert_eq!(
            shape(&body_expr("a == b && c != d || e < f")),
            "Or(And(Eq(a, b), Ne(c, d)), Lt(e, f))"
        );
        assert_eq!(
            shape(&body_expr("a <= b && b >= c || (a)")),
            "Or(And(Le(a, b), Ge(b, c)), a)"
        );
        assert_eq!(shape(&body_expr("()")), "()");
        assert_eq!(shape(&body_expr("a.b.c(1)")), "Call(a.b.c, Int(1))");
    }

    #[test]
    fn if_single_line_and_else_if_chain() {
        assert_eq!(
            shape(&body_expr("if a >= 18: \"adult\" else: \"kid\"")),
            "If(Ge(a, Int(18)), [Str([Text(\"adult\")])], [Str([Text(\"kid\")])])"
        );
        assert_eq!(
            shape(&body_expr("if a: 1 else: if b: 2 else: 3")),
            "If(a, [Int(1)], [If(b, [Int(2)], [Int(3)])])"
        );
        assert_eq!(shape(&body_expr("if a: 1")), "If(a, [Int(1)], None)");
        assert_eq!(
            shape(&body_expr("1 + if True: 2 else: 3")),
            "Add(Int(1), If(Bool(true), [Int(2)], [Int(3)]))"
        );
        assert_eq!(
            shape(&body_expr("if a: f(1, 2) else: g()")),
            "If(a, [Call(f, Int(1), Int(2))], [Call(g, )])"
        );
    }

    #[test]
    fn if_block_form() {
        let src = "if a:\n        1\n    else:\n        2";
        assert_eq!(shape(&body_expr(src)), "If(a, [Int(1)], [Int(2)])");
        let src = "if a:\n        x: Int = 1\n        x + 1";
        assert_eq!(
            shape(&body_expr(src)),
            "If(a, [let x = Int(1); Add(x, Int(1))], None)"
        );
        let src = "if a:\n        1\n    else: 0";
        assert_eq!(shape(&body_expr(src)), "If(a, [Int(1)], [Int(0)])");
        let src = "if a:\n        if b:\n            1\n        else:\n            2\n    else:\n        3";
        assert_eq!(
            shape(&body_expr(src)),
            "If(a, [If(b, [Int(1)], [Int(2)])], [Int(3)])"
        );
        let src = "if a:\n        1\n    else:\n        if b:\n            2\n        else:\n            3";
        assert_eq!(
            shape(&body_expr(src)),
            "If(a, [Int(1)], [If(b, [Int(2)], [Int(3)])])"
        );
    }

    #[test]
    fn block_followed_by_next_declaration() {
        let program = parse_ok(
            "f: () -> Int =\n    if True:\n        1\n    else:\n        2\ng: () -> Int = 3\n",
        );
        assert_eq!(program.decls.len(), 2);
        assert_eq!(
            block_shape(func_body(&program)),
            "[If(Bool(true), [Int(1)], [Int(2)])]"
        );
        assert_eq!(program.decls[1].span, Span::new(58, 74));
    }

    #[test]
    fn block_items_and_nested_binding_rhs() {
        let program = parse_ok(
            "f: (n: Int) -> Int =\n    a: Int = n * 2\n    b: Int =\n        a + 1\n    b * 10\n",
        );
        assert_eq!(
            block_shape(func_body(&program)),
            "[let a = Mul(n, Int(2)); let b = Block([Add(a, Int(1))]); Mul(b, Int(10))]"
        );
        let BlockItem::Let(second) = &func_body(&program).items[1] else {
            panic!("expected let")
        };
        assert_eq!(second.name.name, "b");
        assert_eq!(second.span, Span::new(44, 66));
    }

    #[test]
    fn var_bindings_and_assignments_parse_as_block_items() {
        let program = parse_ok(
            "main: () -> Int =\n    var x: Int = 1\n    var y := 2\n    x = y\n    x += 3\n    x\n",
        );
        let items = &func_body(&program).items;
        assert_eq!(items.len(), 5);
        let BlockItem::Let(x) = &items[0] else {
            panic!("expected var x")
        };
        let BlockItem::Let(y) = &items[1] else {
            panic!("expected var y")
        };
        assert!(x.mutable && x.ty.is_some());
        assert!(y.mutable && y.ty.is_none());
        assert!(matches!(
            &items[2],
            BlockItem::Assign(a) if a.op == AssignOp::Set && a.name.name == "x"
        ));
        assert!(matches!(
            &items[3],
            BlockItem::Assign(a) if a.op == AssignOp::Add && a.name.name == "x"
        ));
    }

    #[test]
    fn block_lambda_rhs_can_be_followed_by_block_items() {
        let program =
            parse_ok("main: () -> Int =\n    f: (Int) -> Int = (x):\n        x + 1\n    f(2)\n");
        assert_eq!(
            block_shape(func_body(&program)),
            "[let f = Lambda((x): [Add(x, Int(1))]); Call(f, Int(2))]"
        );

        // 同一个 RHS 也嵌套在另一个缩进绑定块里。
        let program = parse_ok(
            "main: () -> Int =\n    result: Int =\n        f: (Int) -> Int = (x):\n            x + 1\n        f(2)\n    result\n",
        );
        assert_eq!(
            block_shape(func_body(&program)),
            "[let result = Block([let f = Lambda((x): [Add(x, Int(1))]); Call(f, Int(2))]); result]"
        );
    }

    #[test]
    fn block_if_rhs_can_be_followed_by_block_items() {
        let program = parse_ok(
            "main: () -> Int =\n    x: Int = if True:\n        1\n    else:\n        2\n    x\n",
        );
        assert_eq!(
            block_shape(func_body(&program)),
            "[let x = If(Bool(true), [Int(1)], [Int(2)]); x]"
        );
    }

    #[test]
    fn string_interpolation_becomes_expressions() {
        let program = parse_ok("f: () -> Str = \"a {x + 1} b\"\n");
        let body = func_body(&program);
        let [BlockItem::Expr(e)] = &body.items[..] else {
            panic!()
        };
        let ExprKind::Lit(Lit::Str(parts)) = &e.kind else {
            panic!()
        };
        assert_eq!(parts.len(), 3);
        assert_eq!(parts[0], StrPart::Text("a ".to_string()));
        assert!(matches!(&parts[1], StrPart::Interp(inner) if shape(inner) == "Add(x, Int(1))"));
        assert_eq!(parts[2], StrPart::Text(" b".to_string()));
        assert_eq!(e.span, Span::new(15, 28));
    }

    #[test]
    fn if_parenthesized_condition_is_not_lambda() {
        assert_eq!(
            shape(&body_expr("if (True): 1 else: 2")),
            "If(Bool(true), [Int(1)], [Int(2)])"
        );
        assert_eq!(
            shape(&body_expr("if a < 2 || (a > 5): 1 else: 2")),
            "If(Or(Lt(a, Int(2)), Gt(a, Int(5))), [Int(1)], [Int(2)])"
        );
        let program =
            parse_ok("f: (n: Int) -> Int =\n    if (n < 2):\n        1\n    else:\n        2\n");
        assert_eq!(
            block_shape(func_body(&program)),
            "[If(Lt(n, Int(2)), [Int(1)], [Int(2)])]"
        );

        // 条件里的函数实参仍是独立表达式，真正的 lambda 不会被条件上下文吞掉。
        assert_eq!(
            shape(&body_expr("if f((x): x): 1 else: 2")),
            "If(Call(f, Lambda((x): [x])), [Int(1)], [Int(2)])"
        );
        // 内层 `(x): x` 是 lambda，不是外层 if 的条件括号；语法阶段应正常接受。
        let d = parse_diags("f: () -> Int = if ((x): x)(1) > 0: 1 else: 2\n");
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn lambda_shapes() {
        assert_eq!(
            shape(&body_expr("(x): x + 1")),
            "Lambda((x): [Add(x, Int(1))])"
        );
        assert_eq!(
            shape(&body_expr("(x, y): x * y")),
            "Lambda((x, y): [Mul(x, y)])"
        );
        assert_eq!(shape(&body_expr("(): 1")), "Lambda((): [Int(1)])");
        // lambda 吃掉整个右侧表达式，实参列表里的逗号与右括号除外
        assert_eq!(
            shape(&body_expr("f((n): n * 2, 21)")),
            "Call(f, Lambda((n): [Mul(n, Int(2))]), Int(21))"
        );
        // 嵌套 lambda
        assert_eq!(
            shape(&body_expr("(x): (y): x + y")),
            "Lambda((x): [Lambda((y): [Add(x, y)])])"
        );
        // 块体 lambda
        assert_eq!(
            shape(&body_expr("(x):\n        y: Int = x + 1\n        y * 2")),
            "Lambda((x): [let y = Add(x, Int(1)); Mul(y, Int(2))])"
        );
        // lambda 是声明的值
        let program = parse_ok("f: (Int) -> Int = (x): x + 1\n");
        let DeclKind::Binding(b) = &program.decls[0].kind else {
            panic!(
                "无名参数的类型注解是函数类型的值绑定: {:?}",
                program.decls[0].kind
            )
        };
        assert!(matches!(b.ty.as_ref().unwrap().kind, TypeKind::Fn { .. }));
        assert_eq!(block_shape(&b.init), "[Lambda((x): [Add(x, Int(1))])]");
        // 参数全部命名仍是函数声明；无参也是
        let program = parse_ok("f: (x: Int) -> Int = x\ng: () -> Int = 1\n");
        assert!(matches!(program.decls[0].kind, DeclKind::Func(_)));
        assert!(matches!(program.decls[1].kind, DeclKind::Func(_)));
    }

    #[test]
    fn lambda_syntax_errors_recover() {
        // 参数必须是名字
        let d = parse_diags("f: () -> Int = (1): 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("lambda 参数是名字"), "{d:#?}");
        // 参数类型注解未支持
        let d = parse_diags("f: () -> Int = (x: Int): x\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert!(d[0].message.contains("类型注解"), "{d:#?}");
        // M4 开放通配参数：不绑定名字，函数体不能引用 `_`
        let d = parse_diags("f: () -> Int = (_): 1\n");
        assert!(d.is_empty(), "{d:#?}");
        // 混合命名与无名参数的顶层签名
        let d = parse_diags("f: (x: Int, Int) -> Int = x\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED, "{d:#?}");
        // 错误恢复后下一个声明不受影响
        let (program, d) = parse(tokens("f: () -> Int = (1): 1\ng: () -> Int = 2\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(program.decls.len(), 2);
    }

    #[test]
    fn tuple_list_and_record_literals() {
        assert_eq!(
            shape(&body_expr("(1, \"a\", True)")),
            "Tuple(Int(1), Str([Text(\"a\")]), Bool(true))"
        );
        // `(a)` 是括号表达式，不是元组
        assert_eq!(shape(&body_expr("(a)")), "a");
        assert_eq!(
            shape(&body_expr("(1, 2) * 3")),
            "Mul(Tuple(Int(1), Int(2)), Int(3))"
        );
        assert_eq!(shape(&body_expr("[]")), "List()");
        assert_eq!(
            shape(&body_expr("[1, 2 + 3]")),
            "List(Int(1), Add(Int(2), Int(3)))"
        );
        assert_eq!(
            shape(&body_expr("{x: 1, y: f(2)}")),
            "Record(x: Int(1), y: Call(f, Int(2)))"
        );
        // 嵌套与字段访问、++ 同 + 一档左结合
        assert_eq!(
            shape(&body_expr("{p: (1, [2])}.p")),
            "Record(p: Tuple(Int(1), List(Int(2)))).p"
        );
        assert_eq!(
            shape(&body_expr("xs ++ [1] ++ [2]")),
            "Concat(Concat(xs, List(Int(1))), List(Int(2)))"
        );
        // 同档左结合：`xs ++ [1] + 2` 读作 `(xs ++ [1]) + 2`
        assert_eq!(
            shape(&body_expr("xs ++ [1] + 2")),
            "Add(Concat(xs, List(Int(1))), Int(2))"
        );
        // 元组 / list / 记录类型
        let program =
            parse_ok("f: (p: (Int, Str), xs: [Int], r: {x: Int}) -> (Int, Int) = (1, 2)\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(f.params[0].ty.kind, TypeKind::Tuple(_)));
        assert!(matches!(f.params[1].ty.kind, TypeKind::List(_)));
        assert!(matches!(f.params[2].ty.kind, TypeKind::Record(_)));
        assert!(matches!(f.ret.as_ref().unwrap().kind, TypeKind::Tuple(_)));
        // 函数字段：记录字段的类型可以是函数类型
        let program = parse_ok("f: (r: {g: (Int) -> Int}) -> Int = r.g(1)\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let TypeKind::Record(fields) = &f.params[0].ty.kind else {
            panic!()
        };
        assert!(matches!(fields[0].ty.kind, TypeKind::Fn { .. }));
    }

    #[test]
    fn data_literal_syntax_errors_recover() {
        // 缺逗号 / 缺冒号 / 多余逗号都是带位置的语法错误，且不影响后面的声明
        //（未闭合的括号由词法器报 E1006，不在这里）
        for src in [
            "f: () -> Int =\n    [1 2]\n",
            "f: () -> Int =\n    {x 1}\n",
            "f: () -> Int =\n    {1: 2}\n",
            "f: () -> Int =\n    (1,)\n",
            "f: () -> {x: Int y: Int} = 1\n",
        ] {
            let d = parse_diags(src);
            assert!(!d.is_empty(), "{src:?}");
            assert!(d.iter().all(|d| d.code == codes::SYNTAX), "{src:?}: {d:#?}");
        }
        let (program, d) = parse(tokens("f: () -> Int =\n    [1 2]\ng: () -> Int = 2\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(program.decls.len(), 2);
    }

    #[test]
    fn else_on_the_next_line_has_one_targeted_diagnostic() {
        let d = parse_diags("f: () -> Int =\n    if True: 1\n    else: 2\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("单行 then"), "{d:#?}");
    }

    #[test]
    fn syntax_errors_have_precise_spans_and_recover_per_declaration() {
        let d = parse_diags("f: () -> Int = 1\ng\nh: () -> Int = 2\ni: () -> Int\n");
        assert_eq!(
            d.iter().map(|x| x.code).collect::<Vec<_>>(),
            vec![codes::SYNTAX, codes::SYNTAX]
        );
        assert_eq!(d[0].span, Some(Span::new(18, 19)), "{}", d[0].message);
        assert_eq!(d[1].span, Some(Span::new(48, 49)), "{}", d[1].message);

        let d = parse_diags("f: () -> Int =");
        assert_eq!(d.len(), 1);
        assert_eq!((d[0].code, d[0].span), (codes::SYNTAX, Some(Span::at(14))));

        let d = parse_diags("f: () -> Int =\n    1 2\n");
        assert_eq!(d.len(), 1);
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::SYNTAX, Some(Span::new(21, 22)))
        );

        let d = parse_diags("f: () -> Int =\n    x: Int = 1\n");
        assert_eq!(d.len(), 1);
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::BLOCK_END, Some(Span::new(19, 20)))
        );

        // `(x)` 里的 x 被当作类型名：整条是函数类型的值绑定，parser 不再报错；
        // `x` 未绑定 / 未知类型由名称解析与类型检查报告（见 check 测试）。
        let d = parse_diags("f: (x) -> Int = x\n");
        assert!(d.is_empty(), "{d:#?}");

        // 错误在块里不影响后面的声明
        let program = parse_ok("f: () -> Int = 1\n");
        assert_eq!(program.decls.len(), 1);
    }

    #[test]
    fn unsupported_constructs_are_e4001_not_silently_parsed() {
        let cases: Vec<(&str, &str)> = vec![
            ("var n: Int = 1\n", "var"),
            ("f: () -> Int =\n    x, y: Int, _ = t\n", "元组解构"),
            ("f: () -> Int =\n    {}\n", "空记录"),
            ("f: () -> {} = 1\n", "空记录"),
            ("f: () -> Int =\n    #{1}\n", "dict"),
            ("f: (x: Int, Int) -> Int = x\n", "混合命名"),
            ("f: (x: Int, Int) = x\n", "混合命名"),
            ("Join<a>: type = extern\n", "extern"),
            ("test_x: test = 1\n", "test"),
            ("import core.{lex}\n", "选择性导入"),
            ("import core as c\n", "as"),
            ("_ = 1\n", "_"),
            ("_ := 1\n", "_"),
            ("f: () -> Int =\n    _ := 1\n    1\n", "_"),
        ];
        for (src, needle) in cases {
            let d = parse_diags(src);
            assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
            assert_eq!(d[0].code, codes::UNSUPPORTED, "{src:?}: {d:#?}");
            assert!(d[0].message.contains(needle), "{src:?}: {}", d[0].message);
        }
    }

    // ---- M7a：import 声明 ----

    #[test]
    fn import_declarations_parse_with_spans() {
        let program = parse_ok("import core, effects\nimport json\nf: () -> Int = 1\n");
        assert_eq!(program.imports.len(), 2);
        let names: Vec<&str> = program.imports[0]
            .names
            .iter()
            .map(|n| n.name.as_str())
            .collect();
        assert_eq!(names, vec!["core", "effects"]);
        assert_eq!(program.imports[0].span, Span::new(0, 20));
        assert_eq!(program.imports[0].names[0].span, Span::new(7, 11));
        assert_eq!(program.imports[0].names[1].span, Span::new(13, 20));
        assert_eq!(program.imports[1].names[0].name, "json");
        assert_eq!(program.imports[1].span, Span::new(21, 32));
        // 后续顶层声明照常解析。
        assert_eq!(program.decls.len(), 1);
        assert_eq!(program.decls[0].name.name, "f");
    }

    #[test]
    fn import_unsupported_forms_are_e4001() {
        let cases: Vec<(&str, &str)> = vec![
            ("import core.foo\n", "点路径"),
            ("import core.{lex}\n", "选择性导入"),
            ("import {lex}\n", "选择性导入"),
            ("import core as c\n", "as"),
        ];
        for (src, needle) in cases {
            let d = parse_diags(src);
            assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
            assert_eq!(d[0].code, codes::UNSUPPORTED, "{src:?}: {d:#?}");
            assert!(d[0].message.contains(needle), "{src:?}: {}", d[0].message);
        }
    }

    #[test]
    fn import_syntax_errors_are_clear() {
        let cases: Vec<(&str, &str)> = vec![
            ("import\n", "小写模块名"),
            ("import core,\n", "小写模块名"),
            ("import Core\n", "小写开头"),
            ("import core extra\n", "多余"),
        ];
        for (src, needle) in cases {
            let d = parse_diags(src);
            assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
            assert_eq!(d[0].code, codes::SYNTAX, "{src:?}: {d:#?}");
            assert!(d[0].message.contains(needle), "{src:?}: {}", d[0].message);
        }
    }

    #[test]
    fn import_errors_recover_and_keep_parsing() {
        // 诊断后恢复到行尾：后续 import 与顶层声明照常解析，不 panic / 不死循环。
        let (program, diags) = parse(tokens(
            "import core as c\nimport\nimport effects\nf: () -> Int = 1\n",
        ));
        assert_eq!(diags.len(), 2, "{diags:#?}");
        assert_eq!(program.imports.len(), 3);
        assert_eq!(program.imports[0].names[0].name, "core");
        assert!(program.imports[1].names.is_empty());
        assert_eq!(program.imports[2].names[0].name, "effects");
        assert_eq!(program.decls.len(), 1);
    }

    // ---- M7a：模块限定类型名与限定构造器模式 ----

    #[test]
    fn qualified_type_names_parse() {
        // 裸限定名 `core.Shape`：参数位与返回位
        let program = parse_ok("f: (s: core.Shape) -> core.Shape = s\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let TypeKind::Qualified { module, name, args } = &f.params[0].ty.kind else {
            panic!("{:?}", f.params[0].ty)
        };
        assert_eq!(
            (module.name.as_str(), name.name.as_str()),
            ("core", "Shape")
        );
        assert!(args.is_empty());
        assert_eq!(module.span, Span::new(7, 11));
        assert_eq!(name.span, Span::new(12, 17));
        assert_eq!(f.params[0].ty.span, Span::new(7, 17));
        assert!(
            matches!(&f.ret.as_ref().unwrap().kind, TypeKind::Qualified { module, name, args } if module.name == "core" && name.name == "Shape" && args.is_empty())
        );

        // `core.Box<Int>`：限定名带类型实参，与 `App` 同一口径
        let program = parse_ok("f: (b: core.Box<Int>) -> Int = 1\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let TypeKind::Qualified { module, name, args } = &f.params[0].ty.kind else {
            panic!("{:?}", f.params[0].ty)
        };
        assert_eq!((module.name.as_str(), name.name.as_str()), ("core", "Box"));
        assert_eq!(args.len(), 1);
        assert!(matches!(&args[0].kind, TypeKind::Name(i) if i.name == "Int"));
        assert_eq!(f.params[0].ty.span, Span::new(7, 20));

        // 嵌套：实参里的限定名、限定名的实参是限定应用、list / 变体载荷
        let program = parse_ok(
            "f: (xs: [core.Shape], o: Option<core.Shape>) -> core.Box<core.Pair<Int, Str>> = xs[0]\nT: type =\n    | Wrap core.Box<Int>\n",
        );
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let TypeKind::List(elem) = &f.params[0].ty.kind else {
            panic!()
        };
        assert!(matches!(&elem.kind, TypeKind::Qualified { name, .. } if name.name == "Shape"));
        let TypeKind::App { head, args } = &f.params[1].ty.kind else {
            panic!()
        };
        assert_eq!(head.name, "Option");
        assert!(matches!(&args[0].kind, TypeKind::Qualified { name, .. } if name.name == "Shape"));
        let TypeKind::Qualified { module, name, args } = &f.ret.as_ref().unwrap().kind else {
            panic!()
        };
        assert_eq!((module.name.as_str(), name.name.as_str()), ("core", "Box"));
        let TypeKind::Qualified {
            name,
            args: pair_args,
            ..
        } = &args[0].kind
        else {
            panic!()
        };
        assert_eq!(name.name, "Pair");
        assert_eq!(pair_args.len(), 2);
        let DeclKind::Type(t) = &program.decls[1].kind else {
            panic!()
        };
        let Some(VariantPayload::Positional(ty)) = &t.variants[0].payload else {
            panic!()
        };
        assert!(
            matches!(&ty.kind, TypeKind::Qualified { module, name, args } if module.name == "core" && name.name == "Box" && args.len() == 1)
        );
    }

    #[test]
    fn qualified_type_errors_are_clear_and_recover() {
        // 更长的点路径：一条 E4001，不错误解析成嵌套限定；后面的声明照常解析
        let (program, d) = parse(tokens("f: (s: a.b.C) -> Int = 1\ng: () -> Int = 2\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert!(d[0].message.contains("多段点路径"), "{d:#?}");
        assert_eq!(program.decls.len(), 2);
        assert!(matches!(program.decls[1].kind, DeclKind::Func(_)));
        // 点路径后面跟着类型实参也一起跳过，不级联
        let d = parse_diags("f: (s: a.b.C Int) -> Int = 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);

        // 模块名大写 / 类型名小写：针对性诊断，仍产出 Qualified 给后续阶段
        let d = parse_diags("f: (s: Core.Shape) -> Int = 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("模块名要小写开头"), "{d:#?}");
        let d = parse_diags("f: (s: core.shape) -> Int = 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("类型名要大写开头"), "{d:#?}");

        // `.` 后面不是名字
        let d = parse_diags("f: (s: core.) -> Int = 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("core.Shape"), "{d:#?}");
    }

    #[test]
    fn qualified_ctor_patterns_parse() {
        let program = parse_ok(
            "f: (s: core.Shape) -> Int =\n    case s:\n        core.Circle x -> x\n        core.Rect {w, ..} -> w\n        core.None -> 0\n",
        );
        let [BlockItem::Expr(e)] = &func_body(&program).items[..] else {
            panic!()
        };
        let ExprKind::Case(case) = &e.kind else {
            panic!()
        };
        assert_eq!(case.branches.len(), 3);
        // `core.Circle x`：模块 + 构造器名 + 位置实参
        let PatternKind::Ctor(c) = &case.branches[0].pattern.kind else {
            panic!("{:?}", case.branches[0].pattern)
        };
        assert_eq!(c.module.as_ref().map(|m| m.name.as_str()), Some("core"));
        assert_eq!(c.name.name, "Circle");
        assert!(c.ctor.is_none(), "名称解析前不填 CtorId");
        assert_eq!(c.args.len(), 1);
        assert!(matches!(&c.args[0].kind, PatternKind::Binding { name, .. } if name.name == "x"));
        // `core.Rect {w, ..}`：记录载荷与 `..` 收尾照常
        let PatternKind::Ctor(c) = &case.branches[1].pattern.kind else {
            panic!()
        };
        assert_eq!(c.module.as_ref().map(|m| m.name.as_str()), Some("core"));
        assert_eq!(c.name.name, "Rect");
        assert_eq!(c.fields.len(), 1);
        assert!(c.rest);
        // `core.None`：空构造器
        let PatternKind::Ctor(c) = &case.branches[2].pattern.kind else {
            panic!()
        };
        assert_eq!(c.module.as_ref().map(|m| m.name.as_str()), Some("core"));
        assert_eq!(c.name.name, "None");
        assert!(c.args.is_empty() && c.fields.is_empty());

        // 嵌套在其他构造器的实参里、类型分组模式里的限定类型
        let program = parse_ok(
            "f: (r: Result<Int, Int>) -> Int =\n    case r:\n        Err (core.NotFound n) -> n\n        e: core.ParseErr -> 1\n        _ -> 0\n",
        );
        let [BlockItem::Expr(e)] = &func_body(&program).items[..] else {
            panic!()
        };
        let ExprKind::Case(case) = &e.kind else {
            panic!()
        };
        let PatternKind::Ctor(outer) = &case.branches[0].pattern.kind else {
            panic!()
        };
        assert!(outer.module.is_none());
        let PatternKind::Ctor(inner) = &outer.args[0].kind else {
            panic!()
        };
        assert_eq!(inner.module.as_ref().map(|m| m.name.as_str()), Some("core"));
        assert_eq!(inner.name.name, "NotFound");
        let PatternKind::Typed { ty, .. } = &case.branches[1].pattern.kind else {
            panic!()
        };
        assert!(
            matches!(&ty.kind, TypeKind::Qualified { module, name, .. } if module.name == "core" && name.name == "ParseErr")
        );

        // 未限定的构造器模式不受影响：module 是 None
        let program = parse_ok(
            "f: (o: Option<Int>) -> Int =\n    case o:\n        Some x -> x\n        None -> 0\n",
        );
        let [BlockItem::Expr(e)] = &func_body(&program).items[..] else {
            panic!()
        };
        let ExprKind::Case(case) = &e.kind else {
            panic!()
        };
        let PatternKind::Ctor(c) = &case.branches[0].pattern.kind else {
            panic!()
        };
        assert!(c.module.is_none());
    }

    #[test]
    fn qualified_ctor_pattern_errors_are_clear_and_recover() {
        // 更长的点路径：一条 E4001，实参一起跳过，不级联“期望 ->”；后面的声明照常
        let (program, d) = parse(tokens(
            "f: (s: Int) -> Int =\n    case s:\n        a.b.C x -> 1\n        _ -> 0\ng: () -> Int = 2\n",
        ));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert!(d[0].message.contains("多段点路径"), "{d:#?}");
        assert_eq!(program.decls.len(), 2);
        assert!(matches!(program.decls[1].kind, DeclKind::Func(_)));

        // 大写模块名：针对性诊断，吃掉整段不级联
        let d = parse_diags(
            "f: (s: Int) -> Int =\n    case s:\n        Core.Circle x -> 1\n        _ -> 0\n",
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("模块名要小写开头"), "{d:#?}");

        // 构造器名小写：诊断后仍按限定构造器模式解析
        let (program, d) = parse(tokens(
            "f: (s: Int) -> Int =\n    case s:\n        core.circle x -> 1\n        _ -> 0\n",
        ));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("构造器名要大写开头"), "{d:#?}");
        let [BlockItem::Expr(e)] = &func_body(&program).items[..] else {
            panic!()
        };
        let ExprKind::Case(case) = &e.kind else {
            panic!()
        };
        let PatternKind::Ctor(c) = &case.branches[0].pattern.kind else {
            panic!()
        };
        assert_eq!(c.module.as_ref().map(|m| m.name.as_str()), Some("core"));
        assert_eq!(c.name.name, "circle");

        // `.` 后面不是名字
        let d =
            parse_diags("f: (s: Int) -> Int =\n    case s:\n        core. -> 1\n        _ -> 0\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("core.Circle"), "{d:#?}");
    }

    #[test]
    fn qualified_names_in_expressions_stay_member() {
        // 表达式位不新增 AST：`core.value` / `core.Circle` 仍是 `.` 后缀的 Member
        assert_eq!(shape(&body_expr("core.value")), "core.value");
        assert_eq!(shape(&body_expr("core.Circle")), "core.Circle");
        assert_eq!(
            shape(&body_expr("core.value + 1")),
            "Add(core.value, Int(1))"
        );
        assert_eq!(
            shape(&body_expr("Some core.Circle")),
            "Call(Some, core.Circle)"
        );
        assert_eq!(
            shape(&body_expr("core.Circle 3")),
            "Call(core.Circle, Int(3))"
        );
        assert_eq!(
            shape(&body_expr("f(core.Circle 3)")),
            "Call(f, Call(core.Circle, Int(3)))"
        );
    }

    #[test]
    fn non_generic_newtype_declarations_parse() {
        let program = parse_ok(
            "Meters: type = Int\nPt: type = {x: Int, y: Int}\nOp: type = (Int, Int) -> Int\n",
        );
        assert_eq!(program.decls.len(), 3);
        let DeclKind::Type(meters) = &program.decls[0].kind else {
            panic!()
        };
        assert!(meters.params.is_empty());
        assert!(meters.variants.is_empty());
        assert!(matches!(
            &meters.representation.as_ref().map(|t| &t.kind),
            Some(TypeKind::Name(name)) if name.name == "Int"
        ));
        let DeclKind::Type(point) = &program.decls[1].kind else {
            panic!()
        };
        assert!(matches!(
            point.representation.as_ref().map(|t| &t.kind),
            Some(TypeKind::Record(fields)) if fields.len() == 2
        ));
        let DeclKind::Type(op) = &program.decls[2].kind else {
            panic!()
        };
        assert!(matches!(
            op.representation.as_ref().map(|t| &t.kind),
            Some(TypeKind::Fn { .. })
        ));
    }

    // ---- M5：`:=`、可省略箭头与返回类型、用户泛型 ----

    #[test]
    fn inference_bindings_parse_at_top_level_and_in_blocks() {
        let program = parse_ok("n := 1\nxs := [n, 2]\n");
        assert_eq!(program.decls.len(), 2);
        let d = &program.decls[0];
        assert_eq!(d.span, Span::new(0, 6));
        let DeclKind::Binding(b) = &d.kind else {
            panic!("expected binding, got {:?}", d.kind)
        };
        assert!(b.ty.is_none(), "`:=` 没有注解类型");
        assert_eq!(block_shape(&b.init), "[Int(1)]");
        let DeclKind::Binding(b) = &program.decls[1].kind else {
            panic!()
        };
        assert!(b.ty.is_none());
        assert_eq!(block_shape(&b.init), "[List(n, Int(2))]");

        // `:=` 右边同样可以是缩进块（块有自己的作用域，见 resolve 测试）
        let program = parse_ok("total :=\n    a: Int = 1\n    b := a + 1\n    b * 10\n");
        let DeclKind::Binding(b) = &program.decls[0].kind else {
            panic!()
        };
        assert!(b.ty.is_none());
        assert_eq!(
            block_shape(&b.init),
            "[let a = Int(1); let b = Add(a, Int(1)); Mul(b, Int(10))]"
        );

        // 局部 `:=`：Let { ty: None }，后面的块项照常
        let program = parse_ok(
            "f: (n: Int) -> Int =\n    a := n * 2\n    b: Int = a + 1\n    c :=\n        b + 1\n    c\n",
        );
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let [a, b, c, last] = &f.body.items[..] else {
            panic!("{:?}", f.body)
        };
        let (BlockItem::Let(a), BlockItem::Let(b), BlockItem::Let(c), BlockItem::Expr(_)) =
            (a, b, c, last)
        else {
            panic!("{:?}", f.body)
        };
        assert!(a.ty.is_none() && c.ty.is_none());
        assert!(b.ty.is_some());
        assert_eq!(a.span, Span::new(25, 35));
        assert_eq!(c.span, Span::new(59, 77));
        assert_eq!(shape(&c.init), "Block([Add(b, Int(1))])");
    }

    #[test]
    fn annotated_bindings_and_early_returns_are_unchanged() {
        let program = parse_ok("n: Int = 1\n");
        let DeclKind::Binding(b) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(
            &b.ty.as_ref().unwrap().kind,
            TypeKind::Name(i) if i.name == "Int"
        ));
        let program = parse_ok(
            "f: () -> Option<Int> =\n    x <- Some 1\n    y: Int <- Some 2\n    _ <- Some 3\n    Some y\n",
        );
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        let [x, y, disc, _] = &f.body.items[..] else {
            panic!()
        };
        let (BlockItem::EarlyReturn(x), BlockItem::EarlyReturn(y), BlockItem::EarlyReturn(disc)) =
            (x, y, disc)
        else {
            panic!()
        };
        assert!(x.ty.is_none() && x.name.is_some());
        assert!(y.ty.is_some() && y.name.is_some());
        assert!(disc.ty.is_none() && disc.name.is_none());
    }

    #[test]
    fn pure_functions_may_omit_arrow_and_return_type() {
        // types.eko：参数表含 : 且是 -> 才可省箭头和返回类型
        let program = parse_ok("double: (x: Int) = x * 2\nid<a>: (x: a) = x\n");
        assert_eq!(program.decls.len(), 2);
        let DeclKind::Func(double) = &program.decls[0].kind else {
            panic!("got {:?}", program.decls[0].kind)
        };
        assert!(double.ret.is_none(), "返回类型省略");
        assert_eq!(double.arrow, ArrowKind::PURE);
        assert_eq!(double.params.len(), 1);
        assert_eq!(double.params[0].name.name, "x");
        assert!(matches!(
            &double.params[0].ty.kind,
            TypeKind::Name(i) if i.name == "Int"
        ));
        assert_eq!(block_shape(&double.body), "[Mul(x, Int(2))]");
        assert_eq!(program.decls[0].span, Span::new(0, 24));
        // 泛型参数：`a` 是类型变量（小写名字留在 TypeKind::Name，由检查器对照类型参数）
        let DeclKind::Func(id) = &program.decls[1].kind else {
            panic!()
        };
        assert!(id.ret.is_none());
        assert_eq!(id.arrow, ArrowKind::PURE);
        let TypeKind::Name(a) = &id.params[0].ty.kind else {
            panic!()
        };
        assert_eq!(a.name, "a");
        assert_eq!(
            (a.span, id.params[0].span),
            (Span::new(36, 37), Span::new(33, 37))
        );

        // 多参数、块体、lambda 体都一样
        let program = parse_ok("add: (a: Int, b: Int) = a + b\nconst: (x: Int) =\n    k: Int = 1\n    x + k\napply: (f: (Int) -> Int, x: Int) = f(x)\n");
        for decl in &program.decls {
            let DeclKind::Func(f) = &decl.kind else {
                panic!("got {:?}", decl.kind)
            };
            assert!(f.ret.is_none() && f.arrow == ArrowKind::PURE);
        }
        let DeclKind::Func(apply) = &program.decls[2].kind else {
            panic!()
        };
        assert!(matches!(
            &apply.params[0].ty.kind,
            TypeKind::Fn {
                arrow: Some(ArrowKind::PURE),
                ret: Some(_),
                ..
            }
        ));

        // 显式箭头与返回类型照旧；省略形式与非纯箭头不能混
        let program = parse_ok("f: (x: Int) -> Int = x\ng: (x: Int) ~> Int = x\n");
        for decl in &program.decls {
            let DeclKind::Func(f) = &decl.kind else {
                panic!()
            };
            assert!(f.ret.is_some());
        }
    }

    #[test]
    fn omitted_arrow_requires_named_nonempty_params() {
        // `()` 与 `(Int)` 没有箭头时是 `()` / `Int` 类型的值绑定，不是函数
        let program = parse_ok("u: () = ()\nn: (Int) = 1\nt: (Int, Str) = (1, \"a\")\n");
        for decl in &program.decls {
            let DeclKind::Binding(b) = &decl.kind else {
                panic!("got {:?}", decl.kind)
            };
            assert!(b.ty.is_some());
        }
        let DeclKind::Binding(u) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(&u.ty.as_ref().unwrap().kind, TypeKind::Unit));
        let DeclKind::Binding(n) = &program.decls[1].kind else {
            panic!()
        };
        assert!(matches!(
            &n.ty.as_ref().unwrap().kind,
            TypeKind::Name(i) if i.name == "Int"
        ));
        // 函数类型的值绑定：参数全部无名，必须写箭头
        let program = parse_ok("f: (Int) -> Int = (x): x\n");
        let DeclKind::Binding(f) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(&f.ty.as_ref().unwrap().kind, TypeKind::Fn { .. }));
    }

    #[test]
    fn malformed_signatures_get_targeted_diagnostics_and_recover() {
        // 省略箭头却写着返回类型
        let d = parse_diags("f: (x: Int) Int = x\ng: (x: Int) -> Int = x\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert_eq!(d[0].span, Some(Span::new(12, 15)), "{}", d[0].message);
        assert!(
            d[0].message.contains("省略 `->` 时不能写返回类型"),
            "{d:#?}"
        );
        // 箭头后面没有返回类型：纯箭头给出省略写法，效应箭头点明不能单独出现
        let d = parse_diags("f: (x: Int) -> = x\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::SYNTAX, Some(Span::new(15, 16)))
        );
        assert!(d[0].message.contains("`->` 后面要写返回类型"), "{d:#?}");
        assert!(d[0].message.contains("连箭头带返回类型一起省略"), "{d:#?}");
        for src in ["f: (x: Int) ~> = x\n", "f: (x: Int) !-> = x\n"] {
            let d = parse_diags(src);
            assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
            assert_eq!(d[0].code, codes::SYNTAX, "{src:?}: {d:#?}");
            assert!(
                d[0].message.contains("效应箭头不能单独出现"),
                "{src:?}: {}",
                d[0].message
            );
        }
        // 无参也一样
        let d = parse_diags("f: () -> = 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("后面要写返回类型"), "{d:#?}");
        // 嵌套在参数类型里
        let d = parse_diags("f: (g: (x: Int) Int) -> Int = g(1)\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message.contains("省略 `->` 时不能写返回类型"),
            "{d:#?}"
        );
        // 混合命名与无名的省略形式仍是 E4001，不是函数声明
        let (program, d) = parse(tokens("f: (x: Int, Int) = x\ng: (x: Int) = x\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert!(matches!(program.decls[0].kind, DeclKind::Error));
        assert!(matches!(program.decls[1].kind, DeclKind::Func(_)));
        // 出错的声明落成 Error，但函数体照常消费，下一个声明不受影响
        let (program, d) = parse(tokens("f: (x: Int) -> =\n    x\ng: (x: Int) = x\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(program.decls.len(), 2);
        assert!(matches!(program.decls[0].kind, DeclKind::Error));
        assert!(matches!(program.decls[1].kind, DeclKind::Func(_)));
        // 箭头后直接换行缩进：只报缺返回类型，不再追加“期望 =”与“意外的缩进”
        let (program, d) = parse(tokens("f: (x: Int) ->\n    x\ng: (x: Int) = x\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("后面要写返回类型"), "{d:#?}");
        assert_eq!(program.decls.len(), 2);
        assert!(matches!(program.decls[1].kind, DeclKind::Func(_)));
    }

    #[test]
    fn generic_type_declarations_keep_params_in_order() {
        let src = "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\nPair<a, b>: type =\n    | Pair {first: a, second: b}\nShape: type =\n    | Circle Float\n";
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 3);
        let params = |i: usize| match &program.decls[i].kind {
            DeclKind::Type(t) => t
                .params
                .iter()
                .map(|p| (p.name.as_str(), p.span))
                .collect::<Vec<_>>(),
            other => panic!("got {other:?}"),
        };
        assert_eq!(params(0), vec![("a", Span::new(5, 6))]);
        assert_eq!(
            params(1),
            vec![("a", Span::new(85, 86)), ("b", Span::new(88, 89))]
        );
        assert!(params(2).is_empty(), "非泛型：params 为空");
        let DeclKind::Type(tree) = &program.decls[0].kind else {
            panic!()
        };
        assert_eq!(tree.variants.len(), 2);
        // 载荷里的 `Tree a` 是泛型应用，`a` 是类型变量名：原样保留给检查器
        let DeclKind::Type(pair) = &program.decls[1].kind else {
            panic!()
        };
        let Some(VariantPayload::Record(fields)) = &pair.variants[0].payload else {
            panic!()
        };
        assert_eq!(
            fields
                .iter()
                .map(|f| f.name.name.as_str())
                .collect::<Vec<_>>(),
            vec!["first", "second"]
        );
        assert!(matches!(&fields[0].ty.kind, TypeKind::Name(i) if i.name == "a"));
        assert!(matches!(&fields[1].ty.kind, TypeKind::Name(i) if i.name == "b"));
        let DeclKind::Type(tree) = &program.decls[0].kind else {
            panic!()
        };
        let Some(VariantPayload::Record(fields)) = &tree.variants[1].payload else {
            panic!()
        };
        assert!(
            matches!(&fields[0].ty.kind, TypeKind::App { head, args } if head.name == "Tree" && args.len() == 1)
        );
        assert!(matches!(&fields[1].ty.kind, TypeKind::Name(i) if i.name == "a"));
        // 类型名仍要大写开头（报错但继续解析）
        let (program, d) = parse(tokens("tree<a>: type =\n    | Leaf\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("类型名要大写开头"), "{d:#?}");
        assert!(matches!(program.decls[0].kind, DeclKind::Type(_)));
    }

    #[test]
    fn m8_static_declaration_nodes_and_spans() {
        let src = "pub id<a, b>: (x: a, y: b) -> Result<a, b> where a <: Int = Ok x\nCallback<a>: alias = (a) -> Int\nPositive: opaque type = Int\n";
        let program = parse_ok(src);
        assert_eq!(program.decls.len(), 3);
        assert_eq!(program.decls[0].visibility, Visibility::Public);
        let DeclKind::Func(id) = &program.decls[0].kind else {
            panic!("got {:?}", program.decls[0].kind)
        };
        assert_eq!(
            id.static_params
                .iter()
                .map(|p| (p.name.as_str(), p.span))
                .collect::<Vec<_>>(),
            vec![("a", Span::new(7, 8)), ("b", Span::new(10, 11))]
        );
        assert_eq!(id.bounds.len(), 1);
        let bound = &id.bounds[0];
        assert_eq!(bound.var.span, Span::new(49, 50));
        assert_eq!(bound.upper.span, Span::new(54, 57));
        assert_eq!(bound.span, Span::new(49, 57));
        assert!(matches!(&bound.upper.kind, TypeKind::Name(i) if i.name == "Int"));
        assert!(matches!(
            &id.ret.as_ref().unwrap().kind,
            TypeKind::App { head, args } if head.name == "Result" && args.len() == 2
        ));

        let DeclKind::Alias(alias) = &program.decls[1].kind else {
            panic!("got {:?}", program.decls[1].kind)
        };
        assert_eq!(alias.params.len(), 1);
        assert!(matches!(alias.target.kind, TypeKind::Fn { .. }));
        let DeclKind::Opaque(opaque) = &program.decls[2].kind else {
            panic!("got {:?}", program.decls[2].kind)
        };
        assert!(
            matches!(&opaque.representation, Some(Type { kind: TypeKind::Name(i), .. }) if i.name == "Int")
        );
    }

    #[test]
    fn generic_type_params_are_lowercase_and_distinct() {
        // 重复参数：带第一次出现的位置，AST 里只留一份
        let (program, d) = parse(tokens("T<a, b, a>: type =\n    | A\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert_eq!(d[0].span, Some(Span::new(8, 9)));
        assert!(d[0].message.contains("类型参数 `a` 重复"), "{d:#?}");
        assert_eq!(
            d[0].labels,
            vec![Label {
                span: Span::new(2, 3),
                message: "第一次在这里声明".into()
            }]
        );
        let DeclKind::Type(t) = &program.decls[0].kind else {
            panic!()
        };
        assert_eq!(
            t.params.iter().map(|p| p.name.as_str()).collect::<Vec<_>>(),
            vec!["a", "b"]
        );
        // 大写开头是类型名，不是类型变量；`_` 开头也不行
        for (src, bad, span) in [
            ("T<A>: type =\n    | A\n", "A", Span::new(2, 3)),
            ("T<a, B>: type =\n    | A\n", "B", Span::new(5, 6)),
            ("T<_a>: type =\n    | A\n", "_a", Span::new(2, 4)),
            ("T<_>: type =\n    | A\n", "_", Span::new(2, 3)),
        ] {
            let d = parse_diags(src);
            assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
            assert_eq!(
                (d[0].code, d[0].span),
                (codes::SYNTAX, Some(span)),
                "{src:?}"
            );
            assert!(
                d[0].message
                    .contains(&format!("类型参数要小写开头：`{bad}`")),
                "{src:?}: {}",
                d[0].message
            );
        }
    }

    #[test]
    fn generic_type_decl_head_errors_recover_without_cascades() {
        // 缺 `=`：只有一条诊断，后面的缩进块一起跳过
        let d = parse_diags("T<a>: type\n    | A\nU: type =\n    | B\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::SYNTAX);
        assert!(d[0].message.contains("type 声明的 `=`"), "{d:#?}");
        // 缺 `=` 且紧跟 EOF
        let d = parse_diags("T: type");
        assert_eq!(d.len(), 1, "{d:#?}");
        // 变体仍要换行缩进（等号右边不换行按 newtype 拒绝，提示里说明要换行缩进）
        let d = parse_diags("T<a>: type = | A\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert!(d[0].message.contains("换行缩进"), "{d:#?}");
        // 没有变体
        let d = parse_diags("T<a>: type =\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("变体要换行后缩进"), "{d:#?}");
        let d = parse_diags("T<a>: type =\n    | A\nT<b>: type =\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("变体要换行后缩进"), "{d:#?}");
        // 关键字 / 标点不能做类型参数：停在它上面报缺 `=`
        let d = parse_diags("T<a>: type if =\n    | A\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("`if`"), "{d:#?}");
        // 静态参数在 `<...>` 里使用逗号分隔
        let d = parse_diags("T<a b>: type =\n    | A\nU: type =\n    | B\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].message.contains("静态参数之间"), "{d:#?}");
        // 变体里的错误不影响头部
        let (program, d) = parse(tokens("T<a>: type =\n    | 1\nU: type =\n    | B\n"));
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(program.decls.len(), 2);
    }

    #[test]
    fn parser_terminates_on_arbitrary_input() {
        let inputs = [
            "",
            "\n\n\n",
            "((((",
            "))))",
            ":",
            "= = =",
            "f:\n\n\n    1",
            "if if if",
            "    1",
            "x: Int = ",
            "\"unterminated",
            "f: () -> Int =\n    if:\n    else:\n",
            "f: () -> Int =\n    if True:\n        1\n    else\n",
            "@@@",
            "f: (\n",
            "f: () -> Int =\n    if True:\n            1\n        2\n",
            "f: () -> Int =\n    x: Int =\n        1\n    x\n",
            "f: () -> Int =\n    (",
            "f: () -> Int =\n    a.",
            "f: () -> Int =\n    f(1,\n",
            "f: () -> Int = (x):",
            "f: () -> Int = ():\n",
            "f: () -> Int = (x,): x\n",
            "f: () -> Int = ((x): x\n",
            "f: () -> Int = (x): (y):\n",
            "f: (Int) -> Int =\n    (x):\n",
            "x := ",
            "x :=\n    1\ny :=\n",
            "f: () -> Int =\n    x :=\n        1\n    x\n",
            "f: (x: Int) -> =\n",
            "f: (x: Int) ~> = x\n",
            "f: (x: Int) Int = x\n",
            "f: (x: Int) =\n",
            "f: (g: (x: Int) Int) -> Int =\n",
            "T: type",
            "T: type a",
            "T: type a b =",
            "T: type a a =\n    | A\n",
            "T: type A =\n    | A\n",
            "T: type a =\n    | A\n",
            "T: type a =\n    | A a a\n",
            "T: type a =\n    | A\n    |\n",
            "T: type a = Int\n",
            "T: type a b c d e f g h i j =\n    | A\n",
            "T: type a a a a a =\n    | A a a\nU: type a a =\n    | B\n",
            "T: type a, b =\n    | A\n",
        ];
        for src in inputs {
            let (tokens, _) = lex(src);
            let (_, diags) = parse(tokens);
            let _ = diags;
        }
    }
}
