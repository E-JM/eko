//! 递归下降（声明、类型、块）+ Pratt（表达式）。
//!
//! MVP parser 只接受 MVP 文法。认识但不支持的构造（`var`、`:=`、lambda、`case`、效应箭头……）
//! 给出带位置的 `E4001` 诊断，不悄悄按别的语义解析。错误恢复以声明 / 行为单位：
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
            ExprKind::Tuple(elems) | ExprKind::List(elems) => {
                stack.extend(elems.iter().map(|e| (e, d + 1)));
            }
            ExprKind::Record(fields) => {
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

    /// 跳到关闭当前块的 Dedent（不消费它）或 EOF。
    fn skip_rest_of_block(&mut self) {
        let mut depth = 0usize;
        loop {
            match self.peek() {
                TokenKind::Eof => break,
                TokenKind::Dedent if depth == 0 => break,
                TokenKind::Indent => {
                    depth += 1;
                    self.bump();
                }
                TokenKind::Dedent => {
                    depth -= 1;
                    self.bump();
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
                    let span = self.peek_span();
                    self.unsupported(span, "import 与多模块");
                    self.bump();
                    self.skip_to_line_end();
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
        Program { decls }
    }

    /// `名字: 类型 = 值`。类型是带名参数 + `->` + 返回类型的函数类型时就是函数声明。
    fn parse_decl(&mut self) -> Option<Decl> {
        let start = self.peek_span();
        if !matches!(self.peek(), TokenKind::Ident(_)) {
            let found = self.peek().describe();
            self.error(
                codes::SYNTAX,
                start,
                format!("期望顶层绑定 `名字: 类型 = 值`，发现 {found}"),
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
            let span = name_tok.span.to(self.peek_span_at(1));
            self.unsupported(
                span,
                format!(
                    "方法声明 `{}.{}`（UFCS）",
                    name.name,
                    Self::ident_text(self.peek_at(1))
                ),
            );
            self.skip_to_line_end();
            return Some(error_decl(name, name_tok.span));
        }
        if self.at(&TokenKind::ColonEq) {
            let span = self.peek_span();
            self.unsupported(span, "`:=` 类型推断：写 `名字: 类型 = 值`");
            self.skip_to_line_end();
            return Some(error_decl(name, name_tok.span));
        }
        if self.expect(&TokenKind::Colon, "类型注解的 `:`").is_none() {
            self.skip_to_line_end();
            return Some(error_decl(name, name_tok.span));
        }
        match self.peek() {
            TokenKind::Type => {
                let span = self.peek_span();
                self.unsupported(span, "`type` 声明");
                self.bump();
                self.skip_to_line_end();
                return Some(error_decl(name, name_tok.span));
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
        let decl_span = name_tok.span.to(ty.span);
        if self.expect(&TokenKind::Eq, "`=` 与函数体").is_none() {
            self.skip_to_line_end();
            return Some(error_decl(name, decl_span));
        }
        let body = self.parse_body();
        let span = name_tok.span.to(body.span);
        let arrow_text = arrow_symbol(&ty);
        let kind = match &ty.kind {
            TypeKind::Fn {
                params,
                ret: Some(_),
                arrow: Some(arrow),
            } if *arrow == ArrowKind::PURE => {
                if params.iter().all(|p| p.name.is_some()) {
                    // 参数全部命名（或无参）：函数声明。
                    let TypeKind::Fn {
                        params,
                        ret: Some(ret),
                        ..
                    } = ty.kind
                    else {
                        return Some(error_decl(name, decl_span));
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
                        params,
                        ret: *ret,
                        body,
                    })
                } else if !params.is_empty() && params.iter().all(|p| p.name.is_none()) {
                    // 参数全部无名：`f: (Int) -> Int = (x): …` 是函数类型的值绑定。
                    DeclKind::Binding(Binding { ty, init: body })
                } else {
                    self.unsupported(
                        ty.span,
                        "参数名混合命名与无名：函数声明写全 `名: 类型`，函数类型值绑定全部不写名",
                    );
                    DeclKind::Error
                }
            }
            TypeKind::Fn { arrow: Some(_), .. } => {
                self.unsupported(ty.span, format!("效应箭头 `{arrow_text}`（M4 / M7）"));
                DeclKind::Error
            }
            TypeKind::Fn { .. } => {
                self.unsupported(ty.span, "返回类型推断：请写 `-> 类型`");
                DeclKind::Error
            }
            TypeKind::Error => DeclKind::Error,
            _ => DeclKind::Binding(Binding { ty, init: body }),
        };
        Some(Decl { name, span, kind })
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
        if let Some(BlockItem::Let(last)) = items.last() {
            let name = last.name.name.clone();
            let span = last.name.span;
            self.error(
                codes::BLOCK_END,
                span,
                format!("块必须以表达式结尾：绑定 `{name}` 不是值"),
            );
        }
        // 只有最后一个表达式是块的值；前面的表达式语句 MVP 还不支持（E4001）。
        if let Some((_, rest)) = items.split_last() {
            for item in rest {
                match item {
                    BlockItem::Expr(e) if !matches!(e.kind, ExprKind::Error) => {
                        let span = e.span;
                        self.unsupported(span, "表达式语句（块里只有最后一个表达式是值）");
                    }
                    _ => {}
                }
            }
        }
        Block {
            items,
            span: Span::new(start.start, end),
        }
    }

    fn parse_item(&mut self) -> BlockItem {
        let span = self.peek_span();
        match self.peek() {
            TokenKind::Var => {
                self.unsupported(span, "`var` 可变绑定");
                self.bump();
                self.skip_to_line_end();
                BlockItem::Expr(Box::new(self.error_expr(span)))
            }
            TokenKind::Case => {
                self.unsupported(span, "`case` 模式匹配");
                self.skip_rest_of_block();
                BlockItem::Expr(Box::new(self.error_expr(span)))
            }
            TokenKind::Ident(_)
                if matches!(self.peek_at(1), TokenKind::Colon | TokenKind::ColonEq) =>
            {
                self.parse_let()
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

    /// `名字: 类型 = 右边`（块内绑定）。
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
                ty: p.error_type(name_tok.span),
                init: p.error_expr(init),
                span: name_tok.span,
                local: None,
            };
            BlockItem::Let(Box::new(error))
        };
        let sep = self.bump();
        let ty = if sep.kind == TokenKind::ColonEq {
            self.unsupported(sep.span, "`:=` 类型推断：写 `名字: 类型 = 值`");
            self.error_type(name_tok.span)
        } else {
            let ty = self.parse_type();
            if self.at(&TokenKind::Comma) {
                self.unsupported(name_tok.span.to(self.peek_span()), "元组解构绑定");
                return errored(self, name_tok.span);
            }
            if self.expect(&TokenKind::Eq, "绑定的 `=`").is_none() {
                return errored(self, name_tok.span);
            }
            ty
        };
        let init = self.parse_rhs();
        let span = name_tok.span.to(init.span);
        BlockItem::Let(Box::new(Let {
            name,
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
        let mut lhs = self.parse_prefix();
        let mut lhs_depth = expr_depth(&lhs);
        if lhs_depth as usize > self.nesting_limit {
            self.nesting_error(lhs.span);
            lhs = self.error_expr(lhs.span);
            lhs_depth = 1;
        }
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
                                return lhs;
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
                    let span = lhs.span.to(name.span);
                    self.node(lhs, lhs_depth, 0, span, move |obj| ExprKind::Member {
                        obj,
                        name,
                    })
                }
                _ => {
                    let Some((op, left_bp, right_bp)) = infix(self.peek()) else {
                        break;
                    };
                    if left_bp < min_bp {
                        break;
                    }
                    self.bump();
                    let rhs = self.parse_expr(right_bp);
                    let span = lhs.span.to(rhs.span);
                    let rhs_depth = expr_depth(&rhs);
                    self.node(lhs, lhs_depth, rhs_depth, span, move |lhs| {
                        ExprKind::Binary {
                            op,
                            lhs,
                            rhs: Box::new(rhs),
                        }
                    })
                }
            };
            lhs = next;
            lhs_depth = depth;
        }
        lhs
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
                Expr {
                    kind: ExprKind::Name(Ident {
                        name: s,
                        span: t.span,
                    }),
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
            TokenKind::Case => {
                self.unsupported(span, "`case` 模式匹配");
                self.skip_rest_of_block();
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
                if s == "_" {
                    self.unsupported(t.span, "lambda 的 `_` 通配参数");
                }
                if self.at(&TokenKind::Colon) {
                    let span = self.peek_span();
                    self.unsupported(span, "lambda 参数的类型注解：参数类型由期望的函数类型确定");
                    self.bump();
                    let _ = self.parse_type();
                }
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
        if let TypeKind::Name(name) = head.kind {
            let head_span = head.span;
            if self.at_type_atom() {
                let mut args = Vec::new();
                while self.at_type_atom() {
                    args.push(self.parse_type_atom());
                }
                let end = args.last().map_or(head_span, |a| a.span);
                return Type {
                    kind: TypeKind::App { head: name, args },
                    span: head_span.to(end),
                };
            }
            return Type {
                kind: TypeKind::Name(name),
                span: head_span,
            };
        }
        head
    }

    fn at_type_atom(&self) -> bool {
        matches!(
            self.peek(),
            TokenKind::Ident(_) | TokenKind::LParen | TokenKind::LBracket
        )
    }

    fn parse_type_atom(&mut self) -> Type {
        let span = self.peek_span();
        match self.peek() {
            TokenKind::Ident(_) => {
                let t = self.bump();
                let TokenKind::Ident(s) = t.kind else {
                    return self.error_type(t.span);
                };
                Type {
                    kind: TypeKind::Name(Ident {
                        name: s,
                        span: t.span,
                    }),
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

    /// 已消费 `{`：记录类型 `{x: Int, y: String}`。空记录类型 `{}` 在设计里不存在，明确拒绝。
    fn parse_record_type(&mut self, open: Span) -> Type {
        if self.at(&TokenKind::RBrace) {
            let span = open.to(self.peek_span());
            self.unsupported(span, "空记录类型 `{}`");
            self.bump();
            return self.error_type(span);
        }
        let mut fields = Vec::new();
        loop {
            let name = match self.peek() {
                TokenKind::Ident(_) => {
                    let t = self.bump();
                    let TokenKind::Ident(s) = t.kind else {
                        return self.error_type(t.span);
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
                        format!("记录类型的字段是 `名: 类型`，发现 {found}"),
                    );
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return self.error_type(open);
                }
            };
            if self
                .expect(&TokenKind::Colon, "记录字段名后面的 `:`")
                .is_none()
            {
                self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                return self.error_type(open);
            }
            let ty = self.parse_type();
            fields.push(TypeRecordField { name, ty });
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
                }
                TokenKind::RBrace => {
                    let r = self.bump();
                    return Type {
                        kind: TypeKind::Record(fields),
                        span: open.to(r.span),
                    };
                }
                _ => {
                    let span = self.peek_span();
                    self.error(codes::SYNTAX, span, "记录字段之间要有 `,`，或以 `}` 结束");
                    self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                    return self.error_type(open);
                }
            }
        }
    }

    /// 已消费 `(`：`()`、`(Int)`、`(a, b)`、`(x: Int, ...)`，后面可接箭头与返回类型。
    fn parse_paren_type(&mut self) -> Type {
        let open = self.bump();
        if self.at(&TokenKind::RParen) {
            let r = self.bump();
            if let Some(arrow) = self.parse_arrow() {
                let ret = self.parse_type();
                let span = open.span.to(ret.span);
                return Type {
                    kind: TypeKind::Fn {
                        params: Vec::new(),
                        ret: Some(Box::new(ret)),
                        arrow: Some(arrow),
                    },
                    span,
                };
            }
            return Type {
                kind: TypeKind::Unit,
                span: open.span.to(r.span),
            };
        }
        let mut params = Vec::new();
        loop {
            params.push(self.parse_type_param());
            match self.peek() {
                TokenKind::Comma => {
                    self.bump();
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
        if let Some(arrow) = self.parse_arrow() {
            let ret = self.parse_type();
            let span = open.span.to(ret.span);
            return Type {
                kind: TypeKind::Fn {
                    params,
                    ret: Some(Box::new(ret)),
                    arrow: Some(arrow),
                },
                span,
            };
        }
        if params.iter().all(|p| p.name.is_none()) {
            if params.len() == 1 {
                return params.remove(0).ty;
            }
            let span = open.span.to(params.last().map_or(open.span, |p| p.span));
            return Type {
                kind: TypeKind::Tuple(params.into_iter().map(|p| p.ty).collect()),
                span,
            };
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

    fn parse_arrow(&mut self) -> Option<ArrowKind> {
        match self.peek() {
            TokenKind::Arrow(k) => {
                let k = *k;
                self.bump();
                Some(k)
            }
            _ => None,
        }
    }

    /// 最近一次 `bump` 取走的 token 的结束位置（该槽位现在放着占位 Eof）。
    fn prev_span_end(&self) -> Span {
        self.tokens[self.pos.saturating_sub(1)].span
    }
}

fn arrow_symbol(ty: &Type) -> String {
    match &ty.kind {
        TypeKind::Fn {
            arrow: Some(arrow), ..
        } => arrow.to_string(),
        _ => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
            ExprKind::Error => "Error".to_string(),
        }
    }

    fn block_shape(b: &Block) -> String {
        let items: Vec<String> = b
            .items
            .iter()
            .map(|it| match it {
                BlockItem::Let(l) => format!("let {} = {}", l.name.name, shape(&l.init)),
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
        assert!(matches!(&f.ret.kind, TypeKind::Name(i) if i.name == "Int"));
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
        let program = parse_ok("f: () -> String = \"a {x + 1} b\"\n");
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
        assert_eq!(e.span, Span::new(18, 31));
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
        assert!(matches!(b.ty.kind, TypeKind::Fn { .. }));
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
        // 通配参数未支持
        let d = parse_diags("f: () -> Int = (_): 1\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED, "{d:#?}");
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
            parse_ok("f: (p: (Int, String), xs: [Int], r: {x: Int}) -> (Int, Int) = (1, 2)\n");
        let DeclKind::Func(f) = &program.decls[0].kind else {
            panic!()
        };
        assert!(matches!(f.params[0].ty.kind, TypeKind::Tuple(_)));
        assert!(matches!(f.params[1].ty.kind, TypeKind::List(_)));
        assert!(matches!(f.params[2].ty.kind, TypeKind::Record(_)));
        assert!(matches!(f.ret.kind, TypeKind::Tuple(_)));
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
            "f: () -> Int =\n    [1,]\n",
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
            ("f: () -> Int =\n    x := 1\n    x\n", ":="),
            ("x := 1\n", ":="),
            ("f: () -> Int =\n    var x: Int = 1\n    x\n", "var"),
            ("var n: Int = 1\n", "var"),
            ("f: () -> Int =\n    x, y: Int, _ = t\n", "元组解构"),
            ("f: () -> Int =\n    case x:\n        _ -> 1\n", "case"),
            ("f: () -> Int =\n    {}\n", "空记录"),
            ("f: () -> {} = 1\n", "空记录"),
            ("f: () -> Int =\n    #{1}\n", "dict"),
            ("f: (x: Int) = x\n", "返回类型"),
            ("f: (x: Int) ~> Int = x\n", "效应"),
            ("Point: type = {x: Float}\n", "type"),
            ("test_x: test = 1\n", "test"),
            ("import core\n", "import"),
            ("Shape.area: (s: Shape) -> Float = 1\n", "方法"),
            ("_ = 1\n", "_"),
        ];
        for (src, needle) in cases {
            let d = parse_diags(src);
            assert_eq!(d.len(), 1, "{src:?}: {d:#?}");
            assert_eq!(d[0].code, codes::UNSUPPORTED, "{src:?}: {d:#?}");
            assert!(d[0].message.contains(needle), "{src:?}: {}", d[0].message);
        }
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
        ];
        for src in inputs {
            let (tokens, _) = lex(src);
            let (_, diags) = parse(tokens);
            let _ = diags;
        }
    }
}
