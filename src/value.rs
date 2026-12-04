//! VM 运行时值。语义优先：`Int` 从第一天起就是任意精度，String 是平铺 UTF-8（NOTES 允许）。
//! tuple / list / record 是不可变的持久化值：`++` 与记录构造都产生新值，原值不动；
//! 初期允许复制实现（PLAN 3.3），复杂度承诺以后再用持久化结构替换。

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
    /// Unicode 标量值；比较与相等按码点。
    Char(char),
    Tuple(Rc<Vec<Value>>),
    List(Rc<Vec<Value>>),
    /// 字段按名字排序存放（`MakeRecord` 保证），结构相等与字面量字段顺序无关。
    Record(Rc<Vec<(String, Value)>>),
    Closure(Rc<Closure>),
}

impl Value {
    /// 值里是否（递归地）含闭包。函数值不可比较：VM 的相等指令与插值据此拒绝，
    /// 容器不能绕过类型检查把闭包变成指针比较。
    pub fn contains_closure(&self) -> bool {
        match self {
            Value::Closure(_) => true,
            Value::Tuple(elems) | Value::List(elems) => elems.iter().any(Value::contains_closure),
            Value::Record(fields) => fields.iter().any(|(_, v)| v.contains_closure()),
            Value::Unit | Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Char(_) => false,
        }
    }
}

/// 函数值的相等设计未定义，类型检查明确拒绝（E4001），VM 的相等指令也会先拒绝任何
/// （递归）含闭包的操作数；这里的 `PartialEq` 只服务常量池去重与测试，闭包按指针区分。
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Unit, Value::Unit) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) => a == b,
            (Value::Char(a), Value::Char(b)) => a == b,
            (Value::Tuple(a), Value::Tuple(b)) | (Value::List(a), Value::List(b)) => a == b,
            (Value::Record(a), Value::Record(b)) => a == b,
            (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Eq for Value {}

/// 容器内部的显示：String 加引号并转义，Char 加单引号，其余与顶层一致。
fn fmt_nested(value: &Value, f: &mut fmt::Formatter) -> fmt::Result {
    match value {
        Value::Str(s) => write!(f, "\"{}\"", escape(s, '"')),
        Value::Char(c) => write!(f, "'{}'", escape(&c.to_string(), '\'')),
        other => write!(f, "{other}"),
    }
}

/// 与字面量转义集一致的最小转义：引号、反斜杠与空白控制符；其余控制符用 `\u{…}`。
fn escape(text: &str, quote: char) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if c.is_control() => out.push_str(&format!("\\u{{{:X}}}", c as u32)),
            c => out.push(c),
        }
    }
    out
}

impl fmt::Display for Value {
    /// `eko run` 打印入口返回值与字符串插值共用的显示：String / Char 不带引号，
    /// 容器内部的 String / Char 带引号（`[1, "a"]`、`{x: 'c'}`）。函数值在插值与
    /// 相等里都被类型检查拒绝，这里的 `<closure>` 只是开发期工具的占位显示。
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Value::Unit => f.write_str("()"),
            Value::Bool(b) => f.write_str(if *b { "True" } else { "False" }),
            Value::Int(n) => write!(f, "{n}"),
            Value::Str(s) => f.write_str(s),
            Value::Char(c) => write!(f, "{c}"),
            Value::Tuple(elems) => {
                f.write_str("(")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    fmt_nested(e, f)?;
                }
                f.write_str(")")
            }
            Value::List(elems) => {
                f.write_str("[")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    fmt_nested(e, f)?;
                }
                f.write_str("]")
            }
            Value::Record(fields) => {
                f.write_str("{")?;
                for (i, (name, value)) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{name}: ")?;
                    fmt_nested(value, f)?;
                }
                f.write_str("}")
            }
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
        assert_eq!(Value::Char('中').to_string(), "中");
        assert_eq!(Value::Str("中文".into()), Value::Str(Rc::from("中文")));
        assert_ne!(Value::Str("a".into()), Value::Str("b".into()));
        assert_eq!(
            Value::Int(BigInt::from(1) + BigInt::from(2)),
            Value::Int(3.into())
        );
    }

    #[test]
    fn containers_display_with_nested_quoting() {
        let list = Value::List(Rc::new(vec![
            Value::Int(1.into()),
            Value::Str("a\"b".into()),
            Value::Char('\n'),
        ]));
        assert_eq!(list.to_string(), "[1, \"a\\\"b\", '\\n']");
        let record = Value::Record(Rc::new(vec![
            ("x".to_string(), Value::Int(1.into())),
            (
                "y".to_string(),
                Value::Tuple(Rc::new(vec![
                    Value::Bool(true),
                    Value::List(Rc::new(vec![])),
                ])),
            ),
        ]));
        assert_eq!(record.to_string(), "{x: 1, y: (True, [])}");
    }

    #[test]
    fn structural_equality_and_closure_detection() {
        let a = Value::List(Rc::new(vec![Value::Int(1.into())]));
        let b = Value::List(Rc::new(vec![Value::Int(1.into())]));
        assert_eq!(a, b);
        assert!(!a.contains_closure());
        let with_closure = Value::Record(Rc::new(vec![(
            "f".to_string(),
            Value::Closure(Rc::new(Closure {
                func: 0,
                captures: vec![],
            })),
        )]));
        assert!(with_closure.contains_closure());
        assert!(Value::Tuple(Rc::new(vec![with_closure])).contains_closure());
    }
}
