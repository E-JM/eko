//! 手写词法分析器：标识符、十进制整数、字符串（含结构化插值）、字符、注释、关键字、
//! MVP 运算符与全部易混符号；按 Python 风格产生 Newline / Indent / Dedent，括号内换行被吸收。
//!
//! 任何输入都会终止：每个分支要么消费至少一个字节，要么到达 EOF。

use std::collections::VecDeque;

use crate::ast::ArrowKind;
use crate::diagnostic::{codes, Diagnostic};
use crate::span::Span;
use crate::token::{RawStrPart, Token, TokenKind};

/// 插值嵌套上限，防止递归子词法器撑爆 Rust 栈。
const MAX_INTERP_DEPTH: u32 = 32;

/// 词法分析入口。返回的 token 序列以恰好一个 `Eof` 结尾。
pub fn lex(src: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lexer = Lexer::new(src, 0, 0, false);
    let mut tokens = Vec::new();
    loop {
        let tok = lexer.next_token();
        let eof = tok.kind == TokenKind::Eof;
        tokens.push(tok);
        if eof {
            break;
        }
    }
    (tokens, lexer.diagnostics)
}

struct Lexer<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    /// 缩进栈，栈底恒为 0。
    indents: Vec<usize>,
    /// 未闭合的开括号及其位置。
    brackets: Vec<(TokenKind, Span)>,
    at_line_start: bool,
    /// 作为字符串插值的子词法器运行：遇到深度为 0 的 `}` 即结束，不报“多余的 `}`”。
    in_interpolation: bool,
    depth: u32,
    /// 已经确定但还没交出的布局 token（Dedent、EOF 前的收尾）。
    pending: VecDeque<Token>,
    diagnostics: Vec<Diagnostic>,
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn keyword(text: &str) -> Option<TokenKind> {
    Some(match text {
        "if" => TokenKind::If,
        "else" => TokenKind::Else,
        "case" => TokenKind::Case,
        "var" => TokenKind::Var,
        "type" => TokenKind::Type,
        "test" => TokenKind::Test,
        "import" => TokenKind::Import,
        "True" => TokenKind::True,
        "False" => TokenKind::False,
        _ => return None,
    })
}

impl<'a> Lexer<'a> {
    fn new(src: &'a str, pos: usize, depth: u32, in_interpolation: bool) -> Lexer<'a> {
        Lexer {
            src,
            bytes: src.as_bytes(),
            pos,
            indents: vec![0],
            brackets: Vec::new(),
            at_line_start: pos == 0 && !in_interpolation,
            in_interpolation,
            depth,
            pending: VecDeque::new(),
            diagnostics: Vec::new(),
        }
    }

    fn token(&self, kind: TokenKind, start: usize) -> Token {
        Token {
            kind,
            span: Span::new(start, self.pos),
        }
    }

    fn diag(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.diagnostics
            .push(Diagnostic::error(code, span, message));
    }

    fn peek_byte(&self, ahead: usize) -> Option<u8> {
        self.bytes.get(self.pos + ahead).copied()
    }

    /// 若接下来是 `s`（ASCII）则消费并返回 true。
    fn eat(&mut self, s: &str) -> bool {
        if self.src[self.pos..].starts_with(s) {
            self.pos += s.len();
            true
        } else {
            false
        }
    }

    fn next_token(&mut self) -> Token {
        if let Some(tok) = self.pending.pop_front() {
            return tok;
        }
        if self.at_line_start && self.brackets.is_empty() {
            if let Some(tok) = self.start_of_line() {
                return tok;
            }
        }
        self.lex_token()
    }

    /// 行首：跳过空行与纯注释行，再按缩进产生 Indent / Dedent。
    /// 返回 `None` 表示缩进未变（或到了 EOF），调用方继续读普通 token。
    fn start_of_line(&mut self) -> Option<Token> {
        loop {
            let line_start = self.pos;
            let width = self.measure_indent();
            match self.peek_byte(0) {
                None => return None,
                Some(b'\n') | Some(b'\r') => self.skip_newline(),
                Some(b'/') if self.peek_byte(1) == Some(b'/') => self.skip_comment(),
                _ => {
                    self.at_line_start = false;
                    return self.adjust_indent(width, line_start);
                }
            }
        }
    }

    /// 只数空格；Tab 不算缩进，由 `lex_token` 在任何位置（含括号内）统一报 `E1005`。
    fn measure_indent(&mut self) -> usize {
        let mut width = 0;
        while self.peek_byte(0) == Some(b' ') {
            width += 1;
            self.pos += 1;
        }
        width
    }

    fn skip_newline(&mut self) {
        while matches!(self.peek_byte(0), Some(b'\n') | Some(b'\r')) {
            self.pos += 1;
        }
    }

    fn skip_comment(&mut self) {
        while !matches!(self.peek_byte(0), None | Some(b'\n')) {
            self.pos += 1;
        }
    }

    fn adjust_indent(&mut self, width: usize, line_start: usize) -> Option<Token> {
        let current = self.indents.last().copied().unwrap_or(0);
        if width > current {
            self.indents.push(width);
            return Some(self.token(TokenKind::Indent, line_start));
        }
        if width < current {
            while self.indents.last().copied().unwrap_or(0) > width {
                self.indents.pop();
                self.pending
                    .push_back(self.token(TokenKind::Dedent, line_start));
            }
            if self.indents.last().copied().unwrap_or(0) != width {
                self.diag(
                    codes::BAD_INDENT,
                    Span::new(line_start, self.pos),
                    "缩进与任何外层块都不一致",
                );
                self.indents.push(width);
            }
            return self.pending.pop_front();
        }
        None
    }

    fn lex_token(&mut self) -> Token {
        loop {
            while matches!(self.peek_byte(0), Some(b' ') | Some(b'\r') | Some(b'\t')) {
                if self.peek_byte(0) == Some(b'\t') {
                    let at = self.pos;
                    self.diag(codes::BAD_INDENT, Span::at(at), "不要用 Tab，只用空格");
                }
                self.pos += 1;
            }
            let start = self.pos;
            let b = match self.peek_byte(0) {
                None => return self.finish(start),
                Some(b) => b,
            };
            match b {
                b'\n' => {
                    self.pos += 1;
                    if self.brackets.is_empty() {
                        self.at_line_start = true;
                        return self.token(TokenKind::Newline, start);
                    }
                }
                b'/' if self.peek_byte(1) == Some(b'/') => self.skip_comment(),
                b'0'..=b'9' => return self.lex_number(start),
                _ if is_ident_start(b) => return self.lex_ident(start),
                b'"' => return self.lex_string(start),
                b'\'' => return self.lex_char(start),
                _ => {
                    if let Some(tok) = self.lex_symbol(start) {
                        return tok;
                    }
                }
            }
        }
    }

    /// 处理数字、标识符、字符串以外的全部字节。非法字符记诊断并返回 `None`。
    fn lex_symbol(&mut self, start: usize) -> Option<Token> {
        use TokenKind::*;
        let kind = match self.peek_byte(0) {
            Some(b'(') => {
                self.pos += 1;
                self.brackets.push((LParen, Span::new(start, self.pos)));
                LParen
            }
            Some(b'[') => {
                self.pos += 1;
                self.brackets.push((LBracket, Span::new(start, self.pos)));
                LBracket
            }
            Some(b'{') => {
                self.pos += 1;
                self.brackets.push((LBrace, Span::new(start, self.pos)));
                LBrace
            }
            Some(b')') => {
                self.pos += 1;
                self.close_bracket(RParen, start);
                RParen
            }
            Some(b']') => {
                self.pos += 1;
                self.close_bracket(RBracket, start);
                RBracket
            }
            Some(b'}') => {
                self.pos += 1;
                if self.brackets.is_empty() {
                    if !self.in_interpolation {
                        self.diag(
                            codes::UNMATCHED_BRACKET,
                            Span::new(start, self.pos),
                            "多余的右花括号",
                        );
                    }
                } else {
                    self.close_bracket(RBrace, start);
                }
                RBrace
            }
            Some(b',') => {
                self.pos += 1;
                Comma
            }
            Some(b':') => {
                if self.eat(":=") {
                    ColonEq
                } else {
                    self.pos += 1;
                    Colon
                }
            }
            Some(b'.') => {
                if self.eat("..=") {
                    DotDotEq
                } else if self.eat("..") {
                    DotDot
                } else {
                    self.pos += 1;
                    Dot
                }
            }
            Some(b'-') => {
                if self.eat("->") {
                    Arrow(ArrowKind::PURE)
                } else {
                    self.pos += 1;
                    Minus
                }
            }
            Some(b'~') => {
                if self.eat("~>") {
                    Arrow(ArrowKind::ABORT)
                } else {
                    return self.invalid_char(start);
                }
            }
            Some(b'!') => {
                if self.eat("!?~>") {
                    Arrow(ArrowKind::VARIABLE_WORLD_ABORT)
                } else if self.eat("!?->") {
                    Arrow(ArrowKind::VARIABLE_WORLD)
                } else if self.eat("!~>") {
                    Arrow(ArrowKind::WORLD_ABORT)
                } else if self.eat("!->") {
                    Arrow(ArrowKind::WORLD)
                } else if self.eat("!=") {
                    NotEq
                } else {
                    self.pos += 1;
                    Bang
                }
            }
            Some(b'?') => {
                if self.eat("?~>") {
                    Arrow(ArrowKind::VARIABLE_ABORT)
                } else if self.eat("?->") {
                    Arrow(ArrowKind::VARIABLE)
                } else {
                    self.pos += 1;
                    Question
                }
            }
            Some(b'<') => {
                if self.eat("<-") {
                    ArrowLeft
                } else if self.eat("<=") {
                    Le
                } else {
                    self.pos += 1;
                    Lt
                }
            }
            Some(b'=') => {
                if self.eat("==") {
                    EqEq
                } else {
                    self.pos += 1;
                    Eq
                }
            }
            Some(b'>') => {
                if self.eat(">=") {
                    Ge
                } else {
                    self.pos += 1;
                    Gt
                }
            }
            Some(b'#') => {
                if self.eat("#{") {
                    self.brackets.push((HashBrace, Span::new(start, self.pos)));
                    HashBrace
                } else {
                    self.pos += 1;
                    Hash
                }
            }
            Some(b'+') => {
                if self.eat("++") {
                    PlusPlus
                } else if self.eat("+=") {
                    PlusEq
                } else {
                    self.pos += 1;
                    Plus
                }
            }
            Some(b'*') => {
                self.pos += 1;
                Star
            }
            Some(b'/') => {
                self.pos += 1;
                Slash
            }
            Some(b'%') => {
                self.pos += 1;
                Percent
            }
            Some(b'^') => {
                self.pos += 1;
                Caret
            }
            Some(b'&') => {
                if self.eat("&&") {
                    AndAnd
                } else {
                    return self.invalid_char(start);
                }
            }
            Some(b'|') => {
                if self.eat("||") {
                    OrOr
                } else {
                    self.pos += 1;
                    Pipe
                }
            }
            _ => return self.invalid_char(start),
        };
        Some(self.token(kind, start))
    }

    fn close_bracket(&mut self, closer: TokenKind, at: usize) {
        use TokenKind::*;
        let close_span = Span::new(at, self.pos);
        match self.brackets.pop() {
            None => self.diag(
                codes::UNMATCHED_BRACKET,
                close_span,
                format!("多余的 {}", closer.describe()),
            ),
            Some((opener, open_span)) => {
                let paired = matches!(
                    (&opener, &closer),
                    (LParen, RParen)
                        | (LBracket, RBracket)
                        | (LBrace, RBrace)
                        | (HashBrace, RBrace)
                );
                if !paired {
                    let open = opener.describe();
                    let close = closer.describe();
                    self.diagnostics.push(
                        Diagnostic::error(
                            codes::UNMATCHED_BRACKET,
                            close_span,
                            format!("括号不匹配：{open} 以 {close} 关闭"),
                        )
                        .with_label(open_span, "这里打开"),
                    );
                }
            }
        }
    }

    fn invalid_char(&mut self, start: usize) -> Option<Token> {
        let ch = self.src[self.pos..].chars().next().unwrap_or('\u{fffd}');
        self.pos += ch.len_utf8();
        let message = if ch.is_control() {
            format!("非法字符（码点 U+{:04X}）", ch as u32)
        } else {
            format!("非法字符 `{ch}`")
        };
        self.diag(codes::INVALID_CHAR, Span::new(start, self.pos), message);
        None
    }

    fn lex_number(&mut self, start: usize) -> Token {
        while matches!(self.peek_byte(0), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let text = self.src[start..self.pos].to_string();
        if self.peek_byte(0) == Some(b'.') && matches!(self.peek_byte(1), Some(b'0'..=b'9')) {
            self.pos += 1;
            self.skip_digits();
            self.eat_exponent();
            self.diag(
                codes::UNSUPPORTED,
                Span::new(start, self.pos),
                "Float 字面量：尚未支持（MVP 只有任意精度 Int）",
            );
        } else if self.eat_exponent() {
            self.diag(
                codes::UNSUPPORTED,
                Span::new(start, self.pos),
                "Float 字面量：尚未支持（MVP 只有任意精度 Int）",
            );
        } else if matches!(self.peek_byte(0), Some(b) if is_ident_char(b)) {
            while matches!(self.peek_byte(0), Some(b) if is_ident_char(b)) {
                self.pos += 1;
            }
            self.diag(
                codes::INVALID_INT,
                Span::new(start, self.pos),
                format!("整数 `{text}` 后面有意外的字符"),
            );
        }
        self.token(TokenKind::Int(text), start)
    }

    fn skip_digits(&mut self) {
        while matches!(self.peek_byte(0), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
    }

    /// `e3` / `E+3` / `e-3`：后面必须是数字（可带正负号）的指数才算，`1eq` 仍按非法整数报。
    fn eat_exponent(&mut self) -> bool {
        let is_exponent = matches!(self.peek_byte(0), Some(b'e') | Some(b'E'))
            && (matches!(self.peek_byte(1), Some(b'0'..=b'9'))
                || (matches!(self.peek_byte(1), Some(b'+') | Some(b'-'))
                    && matches!(self.peek_byte(2), Some(b'0'..=b'9'))));
        if !is_exponent {
            return false;
        }
        self.pos += 1;
        if matches!(self.peek_byte(0), Some(b'+') | Some(b'-')) {
            self.pos += 1;
        }
        self.skip_digits();
        true
    }

    fn lex_ident(&mut self, start: usize) -> Token {
        while matches!(self.peek_byte(0), Some(b) if is_ident_char(b)) {
            self.pos += 1;
        }
        let text = &self.src[start..self.pos];
        let kind = keyword(text).unwrap_or_else(|| TokenKind::Ident(text.to_string()));
        self.token(kind, start)
    }

    /// `pos` 在开引号上。
    fn lex_string(&mut self, start: usize) -> Token {
        self.pos += 1;
        let mut parts: Vec<RawStrPart> = Vec::new();
        let mut text = String::new();
        loop {
            match self.peek_byte(0) {
                None => {
                    self.diag(
                        codes::UNTERMINATED_STRING,
                        Span::new(start, self.pos),
                        "字符串没有收尾引号",
                    );
                    break;
                }
                Some(b'"') => {
                    self.pos += 1;
                    break;
                }
                Some(b'\\') => {
                    self.pos += 1;
                    if let Some(c) = self.lex_escape(self.pos - 1) {
                        text.push(c);
                    }
                }
                // M8：未转义的 `{` 一律开始插值；字面 `{` 写成 `\{`。
                Some(b'{') => {
                    if self.depth >= MAX_INTERP_DEPTH {
                        let at = self.pos;
                        self.pos += 1;
                        self.diag(
                            codes::UNSUPPORTED,
                            Span::at(at),
                            format!("字符串插值嵌套超过 {MAX_INTERP_DEPTH} 层"),
                        );
                        text.push('{');
                        continue;
                    }
                    if !text.is_empty() {
                        parts.push(RawStrPart::Text(std::mem::take(&mut text)));
                    }
                    self.pos += 1;
                    let tokens = self.lex_interpolation();
                    parts.push(RawStrPart::Interp(tokens));
                }
                Some(b'\n') => {
                    self.diag(
                        codes::UNTERMINATED_STRING,
                        Span::new(start, self.pos),
                        "字符串字面量不能跨行（换行写 \\n）",
                    );
                    break;
                }
                Some(_) => {
                    let c = self.src[self.pos..].chars().next().unwrap_or('\u{fffd}');
                    text.push(c);
                    self.pos += c.len_utf8();
                }
            }
        }
        if !text.is_empty() || parts.is_empty() {
            parts.push(RawStrPart::Text(text));
        }
        self.token(TokenKind::Str(parts), start)
    }

    /// `pos` 在反斜杠之后，`backslash` 是反斜杠自己的位置（诊断从它开始）；返回解码出的字符。
    fn lex_escape(&mut self, backslash: usize) -> Option<char> {
        let simple = match self.peek_byte(0) {
            // 反斜杠后面直接结束或换行：不单独报，外层字符串会报“没有收尾引号 / 不能跨行”。
            None | Some(b'\n') | Some(b'\r') => return None,
            Some(b'n') => Some('\n'),
            Some(b't') => Some('\t'),
            Some(b'r') => Some('\r'),
            Some(b'\\') => Some('\\'),
            Some(b'"') => Some('"'),
            Some(b'\'') => Some('\''),
            Some(b'/') => Some('/'),
            Some(b'{') => Some('{'),
            Some(b'u') => return self.lex_unicode_escape(backslash),
            Some(_) => None,
        };
        match simple {
            Some(c) => {
                self.pos += 1;
                Some(c)
            }
            None => {
                let c = self.src[self.pos..].chars().next().unwrap_or('\u{fffd}');
                self.pos += c.len_utf8();
                self.diag(
                    codes::INVALID_ESCAPE,
                    Span::new(backslash, self.pos),
                    format!("不支持的转义 `\\{c}`"),
                );
                None
            }
        }
    }

    /// `pos` 在 `u` 之后：`\u{十六进制}`，1 到 6 位，必须是合法 Unicode 标量值。
    fn lex_unicode_escape(&mut self, backslash: usize) -> Option<char> {
        self.pos += 1;
        if self.peek_byte(0) != Some(b'{') {
            self.diag(
                codes::INVALID_ESCAPE,
                Span::new(backslash, self.pos),
                "Unicode 转义要写成反斜杠 u 加花括号包住的十六进制",
            );
            return None;
        }
        self.pos += 1;
        let hex_start = self.pos;
        while matches!(
            self.peek_byte(0),
            Some(b'0'..=b'9') | Some(b'a'..=b'f') | Some(b'A'..=b'F')
        ) {
            self.pos += 1;
        }
        let hex = self.src[hex_start..self.pos].to_string();
        let closed = self.peek_byte(0) == Some(b'}');
        if closed {
            self.pos += 1;
        }
        let valid_len = (1..=6).contains(&hex.len());
        match (
            closed,
            valid_len,
            u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32),
        ) {
            (true, true, Some(c)) => Some(c),
            _ => {
                self.diag(
                    codes::INVALID_ESCAPE,
                    Span::new(backslash, self.pos),
                    format!("非法的 Unicode 转义 `\\u{{{hex}}}`（1 到 6 位十六进制，最大 10FFFF）"),
                );
                None
            }
        }
    }

    /// `pos` 在 `'` 上：恰好一个字符，转义集与字符串共用。
    fn lex_char(&mut self, start: usize) -> Token {
        self.pos += 1;
        let mut value = None;
        match self.peek_byte(0) {
            None | Some(b'\'') | Some(b'\n') => {
                self.diag(
                    codes::UNTERMINATED_STRING,
                    Span::new(start, self.pos),
                    "字符字面量要恰好一个字符，如 'a'",
                );
            }
            Some(b'\\') => {
                self.pos += 1;
                value = self.lex_escape(start + 1);
            }
            Some(_) => {
                let c = self.src[self.pos..].chars().next().unwrap_or('\u{fffd}');
                self.pos += c.len_utf8();
                value = Some(c);
            }
        }
        if self.peek_byte(0) == Some(b'\'') {
            self.pos += 1;
        } else {
            self.diag(
                codes::UNTERMINATED_STRING,
                Span::new(start, self.pos),
                "字符字面量缺少收尾引号 `'`",
            );
        }
        self.token(TokenKind::Char(value.unwrap_or('\u{fffd}')), start)
    }

    /// `pos` 在插值的 `{` 之后。返回插值内部的 token；`self.pos` 停在配对 `}` 之后，
    /// 或停在让外层字符串报错的位置（EOF、换行）。
    fn lex_interpolation(&mut self) -> Vec<Token> {
        let mut sub = Lexer::new(self.src, self.pos, self.depth + 1, true);
        let mut tokens = Vec::new();
        let closed = loop {
            while matches!(sub.peek_byte(0), Some(b' ') | Some(b'\r')) {
                sub.pos += 1;
            }
            // 只有括号栈为空时的 `}` 才是插值的结尾，记录字面量 `{x: 1}` 里的不算。
            if sub.brackets.is_empty() && sub.peek_byte(0) == Some(b'}') {
                sub.pos += 1;
                self.pos = sub.pos;
                break true;
            }
            let tok = sub.next_token();
            if matches!(tok.kind, TokenKind::Eof | TokenKind::Newline) {
                // 没闭合：让外层字符串报“没有收尾引号”，不重复报插值里面的错误。
                self.pos = tok.span.start;
                break false;
            }
            tokens.push(tok);
        };
        if closed {
            self.diagnostics.append(&mut sub.diagnostics);
        }
        tokens
    }

    /// EOF：先补上最后一行的 Newline 与各级 Dedent，再交出 Eof；重复调用只会再给 Eof。
    fn finish(&mut self, start: usize) -> Token {
        if !self.at_line_start {
            self.at_line_start = true;
            self.pending
                .push_back(self.token(TokenKind::Newline, start));
        }
        while self.indents.len() > 1 {
            self.indents.pop();
            self.pending.push_back(self.token(TokenKind::Dedent, start));
        }
        self.pending.push_back(Token {
            kind: TokenKind::Eof,
            span: Span::at(start),
        });
        if let Some((_, open_span)) = self.brackets.pop() {
            self.diag(codes::UNMATCHED_BRACKET, open_span, "括号没有闭合");
        }
        self.brackets.clear();
        self.pending.pop_front().unwrap_or(Token {
            kind: TokenKind::Eof,
            span: Span::at(start),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::ArrowKind;

    fn kinds(src: &str) -> Vec<TokenKind> {
        let (tokens, diags) = lex(src);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:#?}");
        tokens.into_iter().map(|t| t.kind).collect()
    }

    fn diags(src: &str) -> Vec<Diagnostic> {
        let (_, diags) = lex(src);
        diags
    }

    fn ident(s: &str) -> TokenKind {
        TokenKind::Ident(s.to_string())
    }

    fn int(s: &str) -> TokenKind {
        TokenKind::Int(s.to_string())
    }

    fn text(s: &str) -> RawStrPart {
        RawStrPart::Text(s.to_string())
    }

    fn interp_kinds(part: &RawStrPart) -> Vec<TokenKind> {
        match part {
            RawStrPart::Interp(tokens) => tokens.iter().map(|t| t.kind.clone()).collect(),
            RawStrPart::Text(_) => panic!("expected interpolation"),
        }
    }

    #[test]
    fn double_example() {
        assert_eq!(
            kinds("double: (x: Int) -> Int = x * 2\n"),
            vec![
                ident("double"),
                TokenKind::Colon,
                TokenKind::LParen,
                ident("x"),
                TokenKind::Colon,
                ident("Int"),
                TokenKind::RParen,
                TokenKind::Arrow(ArrowKind::PURE),
                ident("Int"),
                TokenKind::Eq,
                ident("x"),
                TokenKind::Star,
                int("2"),
                TokenKind::Newline,
                TokenKind::Eof,
            ]
        );
    }

    #[test]
    fn eof_without_trailing_newline_still_closes_the_line() {
        assert_eq!(
            kinds("x"),
            vec![ident("x"), TokenKind::Newline, TokenKind::Eof]
        );
        assert_eq!(
            kinds("x\n"),
            vec![ident("x"), TokenKind::Newline, TokenKind::Eof]
        );
        assert_eq!(kinds(""), vec![TokenKind::Eof]);
        let mut lexer = Lexer::new("x", 0, 0, false);
        let mut got = Vec::new();
        for _ in 0..5 {
            got.push(lexer.next_token().kind);
        }
        assert_eq!(
            got,
            vec![
                ident("x"),
                TokenKind::Newline,
                TokenKind::Eof,
                TokenKind::Eof,
                TokenKind::Eof
            ]
        );
    }

    #[test]
    fn arrows_and_confusable_symbols() {
        use TokenKind::*;
        assert_eq!(
            kinds("-> ~> !-> !~> ?-> ?~> !?-> !?~>\n"),
            vec![
                Arrow(ArrowKind::PURE),
                Arrow(ArrowKind::ABORT),
                Arrow(ArrowKind::WORLD),
                Arrow(ArrowKind::WORLD_ABORT),
                Arrow(ArrowKind::VARIABLE),
                Arrow(ArrowKind::VARIABLE_ABORT),
                Arrow(ArrowKind::VARIABLE_WORLD),
                Arrow(ArrowKind::VARIABLE_WORLD_ABORT),
                Newline,
                Eof
            ]
        );
        // `#{` 没闭合会有 E1006，所以直接看 token，不走 kinds()
        let (tokens, _) = lex("<- := .. ..= #{ != <= >= == && || ++ +=\n");
        assert_eq!(
            tokens.into_iter().map(|t| t.kind).collect::<Vec<_>>(),
            vec![
                ArrowLeft, ColonEq, DotDot, DotDotEq, HashBrace, NotEq, Le, Ge, EqEq, AndAnd, OrOr,
                PlusPlus, PlusEq, Newline, Eof
            ]
        );
        assert_eq!(
            kinds("a.b -1 x<-y"),
            vec![
                ident("a"),
                Dot,
                ident("b"),
                Minus,
                int("1"),
                ident("x"),
                ArrowLeft,
                ident("y"),
                Newline,
                Eof
            ]
        );
        assert_eq!(
            kinds("? ! # |"),
            vec![Question, Bang, Hash, Pipe, Newline, Eof]
        );
    }

    #[test]
    fn comments_blank_lines_and_indentation() {
        use TokenKind::*;
        let src = "// header\nf: () -> Int =\n    // inner\n\n    1\n\ng: () -> Int = 2\n";
        assert_eq!(
            kinds(src),
            vec![
                ident("f"),
                Colon,
                LParen,
                RParen,
                Arrow(ArrowKind::PURE),
                ident("Int"),
                Eq,
                Newline,
                Indent,
                int("1"),
                Newline,
                Dedent,
                ident("g"),
                Colon,
                LParen,
                RParen,
                Arrow(ArrowKind::PURE),
                ident("Int"),
                Eq,
                int("2"),
                Newline,
                Eof,
            ]
        );
    }

    #[test]
    fn nested_dedents_come_one_per_level() {
        use TokenKind::*;
        let src = "a:\n    b:\n        1\n    2\nc: 3\n";
        assert_eq!(
            kinds(src),
            vec![
                ident("a"),
                Colon,
                Newline,
                Indent,
                ident("b"),
                Colon,
                Newline,
                Indent,
                int("1"),
                Newline,
                Dedent,
                int("2"),
                Newline,
                Dedent,
                ident("c"),
                Colon,
                int("3"),
                Newline,
                Eof,
            ]
        );
        let src = "a:\n    b:\n        1\nc: 2\n";
        assert_eq!(
            kinds(src),
            vec![
                ident("a"),
                Colon,
                Newline,
                Indent,
                ident("b"),
                Colon,
                Newline,
                Indent,
                int("1"),
                Newline,
                Dedent,
                Dedent,
                ident("c"),
                Colon,
                int("2"),
                Newline,
                Eof
            ]
        );
    }

    #[test]
    fn newlines_inside_brackets_are_absorbed() {
        use TokenKind::*;
        assert_eq!(
            kinds("f(\n    1,\n    2,\n)\n"),
            vec![
                ident("f"),
                LParen,
                int("1"),
                Comma,
                int("2"),
                Comma,
                RParen,
                Newline,
                Eof
            ]
        );
        assert_eq!(
            kinds("[\n1\n]\n"),
            vec![LBracket, int("1"), RBracket, Newline, Eof]
        );
    }

    #[test]
    fn bracket_errors_have_precise_spans() {
        let d = diags("f(1]\n");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::UNMATCHED_BRACKET);
        assert_eq!(d[0].span, Some(Span::new(3, 4)));
        assert_eq!(d[0].labels[0].span, Span::new(1, 2));

        let d = diags("f(1\n");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::UNMATCHED_BRACKET);
        assert_eq!(d[0].span, Some(Span::new(1, 2)));

        let d = diags(")\n}");
        assert_eq!(
            d.iter().map(|x| x.code).collect::<Vec<_>>(),
            vec![codes::UNMATCHED_BRACKET, codes::UNMATCHED_BRACKET]
        );
    }

    #[test]
    fn string_escapes() {
        let (tokens, d) = lex("\"a\\n\\\"\\\\\\u{4e2d}\\t\\/\"\"\"");
        assert!(d.is_empty(), "{d:#?}");
        assert_eq!(tokens[0].span, Span::new(0, 21));
        assert_eq!(tokens[0].kind, TokenKind::Str(vec![text("a\n\"\\中\t/")]));
        // 紧跟一个空串
        assert_eq!(tokens[1].span, Span::new(21, 23));
        assert_eq!(tokens[1].kind, TokenKind::Str(vec![text("")]));
    }

    #[test]
    fn string_interpolation_keeps_structure() {
        let (tokens, d) = lex("\"a {x + 1} b\"");
        assert!(d.is_empty(), "{d:#?}");
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(parts.len(), 3);
        assert_eq!(parts[0], text("a "));
        assert_eq!(
            interp_kinds(&parts[1]),
            vec![ident("x"), TokenKind::Plus, int("1")]
        );
        assert_eq!(parts[2], text(" b"));
        assert_eq!(tokens[0].span, Span::new(0, 13));

        // 嵌套插值：插值里的字符串再插值
        let (tokens, d) = lex("\"{f(\"{x}\")}\"");
        assert!(d.is_empty(), "{d:#?}");
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(parts.len(), 1);
        let inner = match &parts[0] {
            RawStrPart::Interp(tokens) => tokens,
            RawStrPart::Text(_) => panic!("expected interpolation"),
        };
        // f ( "{x}" ) ：内层字符串自己带一个插值
        assert_eq!(inner.len(), 4);
        assert!(
            matches!(&inner[2].kind, TokenKind::Str(inner_parts) if matches!(&inner_parts[0], RawStrPart::Interp(deepest) if deepest.len() == 1))
        );
    }

    #[test]
    fn list_literal_can_start_an_interpolation() {
        // `{[…` 是插值：容器字面量直接插值（M4）；其他 `{` 仍是字面量
        let (tokens, d) = lex("\"{[1, 2]} {[Dog \"a\", Horse]} {x}\"");
        assert!(d.is_empty(), "{d:#?}");
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(parts.len(), 5);
        for i in [0, 2, 4] {
            assert!(matches!(&parts[i], RawStrPart::Interp(_)), "{parts:#?}");
        }
        assert_eq!(parts[1], text(" "));
        assert_eq!(parts[3], text(" "));
        let (tokens, _) = lex("\"{[1, 2]}\"");
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(
            interp_kinds(&parts[0]),
            vec![
                TokenKind::LBracket,
                int("1"),
                TokenKind::Comma,
                int("2"),
                TokenKind::RBracket
            ]
        );
        // M8：`{1}` 与 `{ {…` 同样是插值；字面 `{` 用 `\{`
        let (tokens, d) = lex("\"{1}\" \"\\{ \\{\"");
        assert!(d.is_empty());
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(interp_kinds(&parts[0]), vec![int("1")]);
        assert_eq!(tokens[1].kind, TokenKind::Str(vec![text("{ {")]));
    }

    #[test]
    fn braces_inside_interpolation_are_not_its_end() {
        let (tokens, d) = lex("\"{f({x: 1})}{ {y: 2} } tail\"");
        assert!(d.is_empty(), "{d:#?}");
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        // M8：第二个 `{` 紧跟 `}` 也开启新插值，里面的 `{y: 2}` 靠 record 括号配对，不提前收尾
        assert_eq!(parts.len(), 3);
        assert_eq!(
            interp_kinds(&parts[0]),
            vec![
                ident("f"),
                TokenKind::LParen,
                TokenKind::LBrace,
                ident("x"),
                TokenKind::Colon,
                int("1"),
                TokenKind::RBrace,
                TokenKind::RParen
            ]
        );
        assert_eq!(
            interp_kinds(&parts[1]),
            vec![
                TokenKind::LBrace,
                ident("y"),
                TokenKind::Colon,
                int("2"),
                TokenKind::RBrace
            ]
        );
        assert_eq!(parts[2], text(" tail"));
    }

    #[test]
    fn whitespace_interpolation_is_supported() {
        let (tokens, d) = lex("\"{ name }\" \"{ x + 1 }\" \"{ }\"");
        assert!(d.is_empty(), "{d:#?}");
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(parts.len(), 1);
        assert_eq!(interp_kinds(&parts[0]), vec![ident("name")]);

        let TokenKind::Str(parts) = &tokens[1].kind else {
            panic!("expected string")
        };
        assert_eq!(parts.len(), 1);
        assert_eq!(
            interp_kinds(&parts[0]),
            vec![ident("x"), TokenKind::Plus, int("1")]
        );

        // 纯空白插值词法上合法，空的 token 序列交给 parser 报语法错误
        let TokenKind::Str(parts) = &tokens[2].kind else {
            panic!("expected string")
        };
        assert_eq!(interp_kinds(&parts[0]), Vec::<TokenKind>::new());
    }

    #[test]
    fn escaped_left_brace_is_literal() {
        let (tokens, d) = lex("\"\\{name}\" \"\\{\" \"a\\\\{x}\" \"\\u{7b}\"");
        assert!(d.is_empty(), "{d:#?}");
        assert_eq!(tokens[0].kind, TokenKind::Str(vec![text("{name}")]));
        assert_eq!(tokens[1].kind, TokenKind::Str(vec![text("{")]));
        let TokenKind::Str(parts) = &tokens[2].kind else {
            panic!("expected string")
        };
        // `\\` 是字面反斜杠，后面的 `{` 未转义，仍是插值
        assert_eq!(parts.len(), 2);
        assert_eq!(parts[0], text("a\\"));
        assert_eq!(interp_kinds(&parts[1]), vec![ident("x")]);
        assert_eq!(tokens[3].kind, TokenKind::Str(vec![text("{")]));

        let (tokens, d) = lex("'\\{'");
        assert!(d.is_empty(), "{d:#?}");
        assert_eq!(tokens[0].kind, TokenKind::Char('{'));
    }

    #[test]
    fn json_style_unescaped_brace_enters_interpolation() {
        // `{` 后紧跟引号字段：未转义 `{` 进入插值，反斜杠报非法字符，末尾 `}` 闭合插值。
        let (tokens, d) = lex("\"{\\\"name\": 1}\"");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::INVALID_CHAR);
        assert_eq!(d[0].span, Some(Span::new(2, 3)));
        let TokenKind::Str(parts) = &tokens[0].kind else {
            panic!("expected string")
        };
        assert_eq!(parts.len(), 1);
        assert_eq!(
            interp_kinds(&parts[0]),
            vec![
                TokenKind::Str(vec![text("name")]),
                TokenKind::Colon,
                int("1")
            ]
        );

        // 直接把 JSON `{\"name\": 1}` 写进字符串：未转义 `{` 同样进入插值，
        // 内部 `\"` 干扰嵌套字符串引号导致插值未闭合，外层只报字符串未闭合。
        let d = diags("\"{\\\"name\\\": 1}\"");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);

        // JSON 风格 `{\n}`：未转义 `{` 进入插值，闭合 `}` 保留内部的反斜杠非法字符诊断
        let d = diags("\"{\\n}\"");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::INVALID_CHAR);
        assert_eq!(d[0].span, Some(Span::new(2, 3)));

        // 没有闭合 `}` 的 JSON 风格 `{\n`：内部吞到换行 / EOF，外层只报字符串未闭合，不重复报内部错误
        let d = diags("\"{\\n\"");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);

        let d = diags("\"{\"");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);

        let d = diags("\"{\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);
        assert!(d[0].message.contains("不能跨行"));
    }

    #[test]
    fn interpolation_depth_limit_is_preserved() {
        let src = format!("\"{}{}", "{\"".repeat(33), "}\"".repeat(32));
        let d = diags(&src);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNSUPPORTED);
        assert_eq!(d[0].span, Some(Span::at(1 + 32 * 2)));
        assert!(d[0].message.contains("超过 32 层"));
    }

    #[test]
    fn string_errors() {
        let d = diags("\"abc");
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::UNTERMINATED_STRING, Some(Span::new(0, 4)))
        );

        let d = diags("\"a\n");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);

        let d = diags("\"a\\qb\"");
        assert_eq!(d.len(), 1);
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::INVALID_ESCAPE, Some(Span::new(2, 4)))
        );

        let d = diags("\"\\u{110000}\" \"\\u4e2d\" \"\\u{}\"");
        assert_eq!(
            d.iter().map(|x| x.code).collect::<Vec<_>>(),
            vec![
                codes::INVALID_ESCAPE,
                codes::INVALID_ESCAPE,
                codes::INVALID_ESCAPE
            ]
        );

        let d = diags("\"\\u{00004e2d}\"");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::INVALID_ESCAPE);

        // 反斜杠后 EOF：外层“字符串没有收尾引号”已经覆盖，不重复报转义错误。
        let d = diags("\"abc\\");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);

        // 插值没闭合：只有一条“字符串没有收尾引号”
        let d = diags("\"{x +\"");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);

        let d = diags("'ab'");
        assert_eq!(d[0].code, codes::UNTERMINATED_STRING);
        let (tokens, _) = lex("'\\n'");
        assert_eq!(tokens[0].kind, TokenKind::Char('\n'));
    }

    #[test]
    fn numbers() {
        use TokenKind::*;
        assert_eq!(
            kinds("9223372036854775807"),
            vec![int("9223372036854775807"), Newline, Eof]
        );
        assert_eq!(
            kinds("x = -1"),
            vec![ident("x"), Eq, Minus, int("1"), Newline, Eof]
        );
        for source in ["1.5e3", "1e3", "1E-3", "1e+3"] {
            let (tokens, d) = lex(source);
            assert_eq!(d.len(), 1, "{source}: {d:#?}");
            assert_eq!(d[0].code, codes::UNSUPPORTED);
            assert!(matches!(tokens[0].kind, TokenKind::Int(_)));
        }
        let (_, d) = lex("12abc");
        assert_eq!(d[0].code, codes::INVALID_INT);
    }

    #[test]
    fn keywords_and_idents() {
        use TokenKind::*;
        assert_eq!(
            kinds("if else case var type test import True False foo_1 _"),
            vec![
                If,
                Else,
                Case,
                Var,
                Type,
                Test,
                Import,
                True,
                False,
                ident("foo_1"),
                ident("_"),
                Newline,
                Eof
            ]
        );
    }

    #[test]
    fn invalid_characters_and_bad_indentation() {
        let d = diags("@");
        assert_eq!(d[0].code, codes::INVALID_CHAR);
        let d = diags("x = 1 & y");
        assert_eq!(d[0].code, codes::INVALID_CHAR);
        let d = diags("\tx = 1");
        assert_eq!(d[0].code, codes::BAD_INDENT);
        let d = diags("f(\n\t1\n)\n");
        assert_eq!(d.len(), 1, "{d:#?}");
        assert_eq!(d[0].code, codes::BAD_INDENT);
        let d = diags("a:\n    1\n   2\n");
        assert_eq!(d.len(), 1);
        assert_eq!(
            (d[0].code, d[0].span),
            (codes::BAD_INDENT, Some(Span::new(9, 12)))
        );
    }

    #[test]
    fn spans_are_byte_offsets() {
        let (tokens, _) = lex("// 中\nx");
        assert_eq!(tokens[0].kind, ident("x"));
        assert_eq!(tokens[0].span, Span::new(7, 8));
        // 非 ASCII 不是标识符字符：整个码点算一个非法字符
        let (_, d) = lex("  中");
        assert_eq!(d[0].code, codes::INVALID_CHAR);
        assert_eq!(d[0].span, Some(Span::new(2, 5)));
        let (tokens, d) = lex("x = \"中\"");
        assert!(d.is_empty());
        assert_eq!(tokens[2].kind, TokenKind::Str(vec![text("中")]));
        assert_eq!(tokens[2].span, Span::new(4, 9));
    }
}
