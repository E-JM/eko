//! Token 与词法类别。词法器认识设计里出现的全部易混符号（`<-`、七种箭头、`..`、`..=`、
//! `#{`……），但“认识 token”不等于“支持该语言特性”：不支持的构造由 parser / 类型检查给
//! 明确的 `E4001` 诊断。

use crate::ast::ArrowKind;
use crate::span::Span;

/// 字符串字面量的原始片段。插值内部保留的是 token 序列，由 parser 再解析成表达式。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RawStrPart {
    Text(String),
    Interp(Vec<Token>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    Int(String),
    Char(char),
    Str(Vec<RawStrPart>),

    // 关键字
    If,
    Else,
    Case,
    Var,
    Type,
    Test,
    Import,
    True,
    False,

    // 括号与标点
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Colon,
    Dot,
    DotDot,
    DotDotEq,
    Arrow(ArrowKind),
    ArrowLeft,
    ColonEq,
    Eq,
    EqEq,
    NotEq,
    Lt,
    Gt,
    Le,
    Ge,
    Plus,
    PlusEq,
    PlusPlus,
    Minus,
    Star,
    Slash,
    Percent,
    Caret,
    AndAnd,
    OrOr,
    Bang,
    Question,
    Hash,
    HashBrace,
    Pipe,

    // 布局：换行与缩进
    Newline,
    Indent,
    Dedent,
    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl TokenKind {
    /// 诊断里的人话描述。
    pub fn describe(&self) -> String {
        use TokenKind::*;
        match self {
            Ident(s) => format!("标识符 `{s}`"),
            Int(s) => format!("整数 `{s}`"),
            Char(c) => format!("字符字面量 `{c}`"),
            Str(_) => "字符串字面量".to_string(),
            Arrow(k) => format!("箭头 `{k}`"),
            Newline => "换行".to_string(),
            Indent => "缩进".to_string(),
            Dedent => "缩进减少".to_string(),
            Eof => "文件末尾".to_string(),
            If => "`if`".to_string(),
            Else => "`else`".to_string(),
            Case => "`case`".to_string(),
            Var => "`var`".to_string(),
            Type => "`type`".to_string(),
            Test => "`test`".to_string(),
            Import => "`import`".to_string(),
            True => "`True`".to_string(),
            False => "`False`".to_string(),
            LParen => "`(`".to_string(),
            RParen => "`)`".to_string(),
            LBracket => "`[`".to_string(),
            RBracket => "`]`".to_string(),
            LBrace => "左花括号".to_string(),
            RBrace => "右花括号".to_string(),
            Comma => "`,`".to_string(),
            Colon => "`:`".to_string(),
            Dot => "`.`".to_string(),
            DotDot => "`..`".to_string(),
            DotDotEq => "`..=`".to_string(),
            ArrowLeft => "`<-`".to_string(),
            ColonEq => "`:=`".to_string(),
            Eq => "`=`".to_string(),
            EqEq => "`==`".to_string(),
            NotEq => "`!=`".to_string(),
            Lt => "`<`".to_string(),
            Gt => "`>`".to_string(),
            Le => "`<=`".to_string(),
            Ge => "`>=`".to_string(),
            Plus => "`+`".to_string(),
            PlusEq => "`+=`".to_string(),
            PlusPlus => "`++`".to_string(),
            Minus => "`-`".to_string(),
            Star => "`*`".to_string(),
            Slash => "`/`".to_string(),
            Percent => "`%`".to_string(),
            Caret => "`^`".to_string(),
            AndAnd => "`&&`".to_string(),
            OrOr => "`||`".to_string(),
            Bang => "`!`".to_string(),
            Question => "`?`".to_string(),
            Hash => "`#`".to_string(),
            HashBrace => "井号花括号 `#{`".to_string(),
            Pipe => "`|`".to_string(),
        }
    }
}
