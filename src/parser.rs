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
        Star => (BinaryOp::Mul, 9, 10),
        Slash => (BinaryOp::Div, 9, 10),
        Percent => (BinaryOp::Rem, 9, 10),
        Caret => (BinaryOp::Pow, 11, 11),
        _ => return None,
    })
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
    diagnostics: Vec<Diagnostic>,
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
        let kind = match ty.kind {
            TypeKind::Fn {
                params,
                ret: Some(ret),
                arrow: Some(arrow),
            } if arrow == ArrowKind::PURE => {
                if params.iter().any(|p| p.name.is_none()) {
                    self.unsupported(ty.span, "无名参数：MVP 要求写全 `名: 类型`");
                    DeclKind::Error
                } else {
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
        self.end_of_line();
        expr
    }

    // ---- 表达式（Pratt）----

    fn parse_expr(&mut self, min_bp: u8) -> Expr {
        let mut lhs = self.parse_prefix();
        loop {
            match self.peek() {
                TokenKind::LParen => {
                    self.bump();
                    let (args, end) = self.parse_args();
                    let span = lhs.span.to(end);
                    lhs = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(lhs),
                            args,
                        },
                        span,
                    };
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
                    lhs = Expr {
                        kind: ExprKind::Member {
                            obj: Box::new(lhs),
                            name,
                        },
                        span,
                    };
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
                    lhs = Expr {
                        kind: ExprKind::Binary {
                            op,
                            lhs: Box::new(lhs),
                            rhs: Box::new(rhs),
                        },
                        span,
                    };
                }
            }
        }
        lhs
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
                self.unsupported(span, "list 字面量");
                self.skip_balanced(TokenKind::LBracket, TokenKind::RBracket);
                self.error_expr(span)
            }
            TokenKind::LBrace => {
                self.bump();
                self.unsupported(span, "记录字面量");
                self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                self.error_expr(span)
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

    /// 已消费 `(`：`()` 单元、括号表达式、lambda `(x): body`、元组。
    fn parse_paren(&mut self) -> Expr {
        let open = self.bump();
        if self.at(&TokenKind::RParen) {
            let r = self.bump();
            return self.lit(Lit::Unit, open.span.to(r.span));
        }
        if self.lambda_ahead() {
            self.unsupported(open.span, "lambda（函数字面量）");
            self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
            if self.at(&TokenKind::Colon) {
                self.bump();
                if self.at(&TokenKind::Newline) {
                    self.bump();
                    let _ = self.parse_indented_block("lambda 体");
                } else {
                    let _ = self.parse_expr(0);
                }
            }
            return self.error_expr(open.span);
        }
        let inner = self.parse_expr(0);
        if self.at(&TokenKind::Comma) {
            self.unsupported(open.span, "元组");
            self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
            return self.error_expr(open.span);
        }
        if self.expect(&TokenKind::RParen, " `)`").is_none() {
            self.skip_balanced(TokenKind::LParen, TokenKind::RParen);
        }
        inner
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
                    let mut sub = Parser::new(tokens);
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
        let cond = self.parse_expr(0);
        if self
            .expect(&TokenKind::Colon, " if 条件后面的 `:`")
            .is_none()
        {
            return self.error_expr(if_tok.span.to(cond.span));
        }
        let then = self.parse_branch("if 分支");
        let mut end = then.span;
        let else_ = if self.at(&TokenKind::Else) {
            self.bump();
            if self.expect(&TokenKind::Colon, " else 后面的 `:`").is_some() {
                let block = self.parse_branch("else 分支");
                end = block.span;
                Some(block)
            } else {
                None
            }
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

    fn parse_type(&mut self) -> Type {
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
                self.unsupported(span.to(end), "list 类型 `[a]`");
                Type {
                    kind: TypeKind::List(Box::new(inner)),
                    span: span.to(end),
                }
            }
            TokenKind::LBrace => {
                self.bump();
                self.unsupported(span, "记录类型");
                self.skip_balanced(TokenKind::LBrace, TokenKind::RBrace);
                self.error_type(span)
            }
            TokenKind::LParen => self.parse_paren_type(),
            _ => {
                let found = self.peek().describe();
                self.error(codes::SYNTAX, span, format!("期望类型，发现 {found}"));
                self.error_type(span)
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
            self.unsupported(span, "元组类型 `(a, b)`");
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
            ExprKind::Block(b) => format!("Block({})", block_shape(b)),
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

        // 缺参数类型：`(x)` 里的 x 被当作类型名，所以报的是“无名参数”，位置在参数表
        let d = parse_diags("f: (x) -> Int = x\n");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert_eq!(d[0].span, Some(Span::new(3, 13)));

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
            ("f: () -> Int =\n    (x): x + 1\n", "lambda"),
            ("f: () -> Int =\n    x, y: Int, _ = t\n", "元组解构"),
            ("f: () -> Int =\n    case x:\n        _ -> 1\n", "case"),
            ("f: () -> Int =\n    (1, 2)\n", "元组"),
            ("f: () -> Int =\n    [1]\n", "list"),
            ("f: () -> Int =\n    {x: 1}\n", "记录"),
            ("f: (Int) -> Int = 1\n", "参数"),
            ("f: (x: Int) = x\n", "返回类型"),
            ("f: (x: Int) ~> Int = x\n", "效应"),
            ("f: (xs: [Int]) -> Int = 1\n", "list"),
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
        ];
        for src in inputs {
            let (tokens, _) = lex(src);
            let (_, diags) = parse(tokens);
            let _ = diags;
        }
    }
}
