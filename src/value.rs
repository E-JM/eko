//! VM 运行时值。语义优先：`Int` 从第一天起就是任意精度，String 是平铺 UTF-8（NOTES 允许）。
//! tuple / list / record 是不可变的持久化值：`++` 与记录构造都产生新值，原值不动；
//! 初期允许复制实现（PLAN 3.3），复杂度承诺以后再用持久化结构替换。
//! 和类型的值是构造器标签 + 载荷（M4）：标签是全程序唯一的构造器编号，运行时没有类型信息。

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;

use num_bigint::BigInt;

use crate::ast::CapabilityKind;

/// 闭包（PLAN 3.3）：字节码函数 + 捕获环境。环境本身不可变；外层 `var` 以共享
/// `Cell` 捕获，闭包可以按效应规则读写 cell 的内容。
#[derive(Clone, Debug)]
pub struct Closure {
    /// `BytecodeProgram.functions` 的下标。
    pub func: usize,
    /// 按 `LocalId` 顺序排列的捕获值，调用时接在实参之后的槽位。
    pub captures: Vec<Value>,
}

/// 和类型的运行时值（M4）：`Some 3`、`Rect {w: 3, h: 4}`、`Horse`。
#[derive(Clone, Debug)]
pub struct Variant {
    /// 构造器编号（`ast::CtorId`），相等比较用它；名字只给显示。
    pub ctor: u32,
    pub name: Rc<str>,
    /// 位置载荷就是那个值；记录载荷是排序字段的 `Record`；空构造器是 `None`。
    pub payload: Option<Value>,
}

/// `Fs.open` 创建的文件资源。`File.with` / `Fs.with_open` 把 `file` 取走即关闭；
/// 逃逸出来的句柄之后只能得到正常的 `FsErr`，不能继续使用已关闭资源。
#[derive(Debug)]
pub struct FileHandle {
    pub path: String,
    pub file: Option<std::fs::File>,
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
    Variant(Rc<Variant>),
    /// 运行时注入的不透明根能力句柄；源码不能构造（M7b）。
    Capability(CapabilityKind),
    /// `Fs.open` 创建的不透明文件能力。
    File(Rc<RefCell<FileHandle>>),
    /// 局部 `var` 的共享存储。只能由局部槽与闭包捕获环境持有；源码读取时由
    /// `LoadCell` 解引用，不作为普通数据值暴露。
    Cell(Rc<RefCell<Value>>),
}

impl Value {
    /// 构造一个和类型值。
    pub fn variant(ctor: u32, name: &str, payload: Option<Value>) -> Value {
        Value::Variant(Rc::new(Variant {
            ctor,
            name: Rc::from(name),
            payload,
        }))
    }

    /// 值里是否（递归地）含闭包。函数值不可比较：VM 的相等指令与插值据此拒绝，
    /// 容器不能绕过类型检查把闭包变成指针比较。
    pub fn contains_closure(&self) -> bool {
        match self {
            Value::Closure(_) => true,
            Value::Tuple(elems) | Value::List(elems) => elems.iter().any(Value::contains_closure),
            Value::Record(fields) => fields.iter().any(|(_, v)| v.contains_closure()),
            Value::Variant(v) => v.payload.as_ref().is_some_and(Value::contains_closure),
            Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Char(_)
            | Value::Capability(_)
            | Value::File(_)
            | Value::Cell(_) => false,
        }
    }

    pub fn contains_capability(&self) -> bool {
        match self {
            Value::Capability(_) | Value::File(_) => true,
            Value::Tuple(elems) | Value::List(elems) => {
                elems.iter().any(Value::contains_capability)
            }
            Value::Record(fields) => fields.iter().any(|(_, v)| v.contains_capability()),
            Value::Variant(v) => v.payload.as_ref().is_some_and(Value::contains_capability),
            Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Str(_)
            | Value::Char(_)
            | Value::Closure(_)
            | Value::Cell(_) => false,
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
            // 和类型：标签与载荷都相等。名字由编号决定，不参与。
            (Value::Variant(a), Value::Variant(b)) => a.ctor == b.ctor && a.payload == b.payload,
            (Value::Closure(a), Value::Closure(b)) => Rc::ptr_eq(a, b),
            (Value::Capability(a), Value::Capability(b)) => a == b,
            (Value::File(a), Value::File(b)) => Rc::ptr_eq(a, b),
            (Value::Cell(a), Value::Cell(b)) => Rc::ptr_eq(a, b),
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
        // 和类型值的载荷是构造器的直接载荷：容器嵌套不给它加引号（`[Dog a, Horse]`）。
        Value::Variant(v) => write!(f, "{v}"),
        other => write!(f, "{other}"),
    }
}

/// 和类型值的显示，与源码里的构造器写法同形：`Horse`、`Some 3`、`Ok [1, 2]`、
/// `Rect {w: 3, h: 4}`。载荷是构造器的**直接**载荷，按顶层规则显示、不加引号
///（tour.eko `test_char` 的 `Ok 中`、effects.eko 的 `Some "Al (30)"` 显示为 `Some Al (30)`）；
/// 载荷本身是带载荷的构造器应用时加括号（`Err (Msg x)`、`Ok (Some 3)`），空构造器不加
///（`Err DivByZero`）——与源码里“本身是应用才括起来”同一条规则。
impl fmt::Display for Variant {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match &self.payload {
            None => f.write_str(&self.name),
            Some(Value::Variant(inner)) if inner.payload.is_some() => {
                write!(f, "{} ({inner})", self.name)
            }
            Some(inner) => write!(f, "{} {inner}", self.name),
        }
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
            Value::Variant(v) => write!(f, "{v}"),
            Value::Capability(capability) => write!(f, "<{}>", capability.name()),
            Value::File(_) => f.write_str("<File>"),
            Value::Cell(_) => f.write_str("<cell>"),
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
    fn variants_display_like_source_and_compare_structurally() {
        assert_eq!(Value::variant(3, "Horse", None).to_string(), "Horse");
        assert_eq!(
            Value::variant(1, "Some", Some(Value::Int(3.into()))).to_string(),
            "Some 3"
        );
        // 直接载荷按顶层规则：String / Char 不加引号（tour.eko `Ok 中`）
        assert_eq!(
            Value::variant(1, "Some", Some(Value::Str("a b".into()))).to_string(),
            "Some a b"
        );
        assert_eq!(
            Value::variant(2, "Ok", Some(Value::Char('中'))).to_string(),
            "Ok 中"
        );
        let rect = Value::Record(Rc::new(vec![
            ("h".to_string(), Value::Int(4.into())),
            ("w".to_string(), Value::Int(3.into())),
        ]));
        assert_eq!(
            Value::variant(9, "Rect", Some(rect)).to_string(),
            "Rect {h: 4, w: 3}"
        );
        // 嵌套的构造器应用加括号；列表载荷不加
        // 空构造器作载荷不加括号（errors.eko：`Err DivByZero`）
        assert_eq!(
            Value::variant(3, "Err", Some(Value::variant(4, "DivByZero", None))).to_string(),
            "Err DivByZero"
        );
        let ok_some = Value::variant(
            2,
            "Ok",
            Some(Value::variant(1, "Some", Some(Value::Int(3.into())))),
        );
        assert_eq!(ok_some.to_string(), "Ok (Some 3)");
        assert_eq!(
            Value::variant(
                2,
                "Ok",
                Some(Value::List(Rc::new(vec![
                    Value::Int(1.into()),
                    Value::Int(2.into())
                ])))
            )
            .to_string(),
            "Ok [1, 2]"
        );
        assert_eq!(
            Value::List(Rc::new(vec![Value::variant(0, "None", None)])).to_string(),
            "[None]"
        );
        // 容器里的和类型值：载荷仍不加引号；载荷里的容器按容器规则加引号
        assert_eq!(
            Value::List(Rc::new(vec![
                Value::variant(9, "Dog", Some(Value::Str("a".into()))),
                Value::variant(3, "Horse", None)
            ]))
            .to_string(),
            "[Dog a, Horse]"
        );
        assert_eq!(
            Value::variant(
                1,
                "Some",
                Some(Value::List(Rc::new(vec![Value::Str("a".into())])))
            )
            .to_string(),
            "Some [\"a\"]"
        );
        assert_eq!(
            Value::variant(1, "Some", Some(Value::Str("eko".into()))).to_string(),
            "Some eko"
        );
        // 相等看标签与载荷，不看名字
        assert_eq!(
            Value::variant(1, "Some", Some(Value::Int(3.into()))),
            Value::variant(1, "别的名字", Some(Value::Int(3.into())))
        );
        assert_ne!(
            Value::variant(1, "Some", Some(Value::Int(3.into()))),
            Value::variant(1, "Some", Some(Value::Int(4.into())))
        );
        assert_ne!(
            Value::variant(0, "None", None),
            Value::variant(1, "Some", None)
        );
        // 容器里含闭包的载荷同样不能比较 / 插值
        let holds_closure = Value::variant(
            1,
            "Some",
            Some(Value::Closure(Rc::new(Closure {
                func: 0,
                captures: vec![],
            }))),
        );
        assert!(holds_closure.contains_closure());
        assert!(!Value::variant(0, "None", None).contains_closure());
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
