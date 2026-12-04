//! VM 运行时值。语义优先：`Int` 从第一天起就是任意精度，String 是平铺 UTF-8（NOTES 允许）。

use std::fmt;
use std::rc::Rc;

use num_bigint::BigInt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(BigInt),
    Str(Rc<str>),
}

impl fmt::Display for Value {
    /// `eko run` 打印入口返回值时的样子；String 不带引号（与插值 `{s}` 一致）。
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Value::Unit => f.write_str("()"),
            Value::Bool(b) => f.write_str(if *b { "True" } else { "False" }),
            Value::Int(n) => write!(f, "{n}"),
            Value::Str(s) => f.write_str(s),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn display_matches_eko_spelling() {
        assert_eq!(Value::Unit.to_string(), "()");
        assert_eq!(Value::Bool(true).to_string(), "True");
        assert_eq!(Value::Bool(false).to_string(), "False");
        assert_eq!(Value::Int(42.into()).to_string(), "42");
        assert_eq!(Value::Int((-7).into()).to_string(), "-7");
        assert_eq!(Value::Str("eko".into()).to_string(), "eko");
        assert_eq!(Value::Str("中文".into()), Value::Str(Rc::from("中文")));
        assert_ne!(Value::Str("a".into()), Value::Str("b".into()));
        assert_eq!(
            Value::Int(BigInt::from(1) + BigInt::from(2)),
            Value::Int(3.into())
        );
    }
}
