//! VM 运行时值。语义优先：`Int` 从第一天起就是任意精度，String 是平铺 UTF-8（NOTES 允许）。

use std::fmt;
use std::rc::Rc;

use num_bigint::BigInt;

/// 闭包（PLAN 3.3）：字节码函数 + 捕获环境。捕获只读；创建后不可变。
#[derive(Clone, Debug)]
pub struct Closure {
    /// `BytecodeProgram.functions` 的下标。
    pub func: usize,
    /// 按 `LocalId` 顺序排列的捕获值，调用时接在实参之后的槽位。
    pub captures: Vec<Value>,
}

#[derive(Clone, Debug)]
pub enum Value {
    Unit,
    Bool(bool),
    Int(BigInt),
    Str(Rc<str>),
    Closure(Rc<Closure>),
}

/// 函数值的相等设计未定义，类型检查明确拒绝（E4001）；这里的 `PartialEq` 只服务
/// 常量池去重与测试，闭包按指针区分，VM 的比较指令会先拒绝闭包操作数。
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Unit, Value::Unit) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Eq for Value {}

impl fmt::Display for Value {
    /// `eko run` 打印入口返回值时的样子；String 不带引号（与插值 `{s}` 一致）。
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Value::Unit => f.write_str("()"),
            Value::Bool(b) => f.write_str(if *b { "True" } else { "False" }),
            Value::Int(n) => write!(f, "{n}"),
            Value::Str(s) => f.write_str(s),
            Value::Closure(_) => f.write_str("<closure>"),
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
