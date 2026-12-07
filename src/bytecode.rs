//! 字节码：每个顶层声明（函数或值绑定的 thunk）一个 `Chunk`。栈式 VM：局部变量住在
//! 帧的底部，操作数压在它们上面。MVP 指令集只够 PLAN 5.6 列出的那些；M4 加入和类型、
//! 模式匹配、索引 / 切片、`/` `%`、`<-`、`abort` / `assert` 与内建函数所需的指令。

use std::fmt;

use crate::ast::Builtin;
use crate::span::Span;
use crate::value::Value;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instr {
    /// 压入常量池 `idx`。
    Const(u32),
    /// 压入当前帧的局部变量槽。
    LoadLocal(u32),
    /// 弹出栈顶存入局部变量槽。
    StoreLocal(u32),
    /// 弹出初始值，压入一个新的共享 `var` cell。
    MakeCell,
    /// 读取局部槽里的 cell，压入它当前的值。
    LoadCell(u32),
    /// 弹出值并写入局部槽里的 cell；槽中的共享引用保持不变。
    StoreCell(u32),
    Add,
    Sub,
    Mul,
    Neg,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    /// 持久化连接（`++`）：弹出两个 String 或两个 list，压入拼接结果；原值不动。
    Concat,
    /// 弹出 n 个元素（先压的在下），组成 tuple 压栈。
    MakeTuple(u32),
    /// 弹出 n 个元素（先压的在下），组成 list 压栈。
    MakeList(u32),
    /// 弹出 2n 个值（字段名 Str 常量与字段值交替，先压的在下），组成记录压栈；
    /// 字段按名字排序，结构相等与字面量字段顺序无关。
    MakeRecord(u32),
    /// 弹出记录与 2n 个字段名 / 新值，生成不可变更新后的记录（M6 `with`）。
    UpdateRecord(u32),
    /// 弹出记录，压入字段的值；操作数是字段名（Str）在常量池里的下标。
    GetField(u32),
    /// 弹出 n 个值（先压的在下），按插值显示规则格式化成 String 并拼接。
    MakeStr(u32),
    /// 弹出栈顶丢弃（类型为 `()` 的表达式语句、`_ <- …` 的载荷）。
    Pop,
    /// `/`：弹出除数与被除数；除数为 0 时中止（E5002），不是 `Err`。
    Div,
    /// `%`：同上，取余的除数为 0 时中止。商与余数都向零截断。
    Rem,
    /// 弹出下标与 list / String，压入元素（String 按码点）。负下标从末尾数；越界中止。
    Index,
    /// 弹出 end、start 与 list / String，压入切片。缺省的端点是 `()`；两端 clamp 不中止；
    /// `inclusive` 为真时 end 含在内（`a..=b`）。
    Slice {
        inclusive: bool,
    },
    /// 弹出条件（Bool）；为 `False` 时中止（assert 失败）。不压值。
    Assert,
    /// 弹出消息（String）并中止：`abort(msg)`。
    Abort,
    /// 构造和类型值：`payload` 为真时弹出一个载荷（位置值或排序的记录），
    /// 压入标签为 `ctor`、名字取自常量池 `name` 的构造器应用。
    MakeVariant {
        ctor: u32,
        name: u32,
        payload: bool,
    },
    /// 弹出值，压入 Bool：它是否是构造器 `ctor` 的应用（模式匹配的标签测试）。
    TestCtor(u32),
    /// 弹出和类型值，压入载荷（空构造器给 `()`）。
    GetPayload,
    /// 弹出元组，压入第 `i` 个元素（元组模式 / 位置访问）。
    TupleAt(u32),
    /// `<-`：弹出 `Option` / `Result` 值；是 `None` / `Err` 时把它当作当前帧的返回值
    /// （提前返回），否则压入载荷。只出现在非 memoize 帧（检查器拒绝顶层值里的 `<-`）。
    EarlyReturn,
    /// 内建函数：弹出 `argc` 个实参，压入结果（见 `Builtin`）。
    Builtin {
        op: Builtin,
        argc: u32,
    },
    Jump(u32),
    /// 弹出条件；为 `False` 时跳转，否则顺序执行。
    JumpIfFalse(u32),
    /// 调用函数 `target`（按 `DefId`）；实参已在栈顶，数量必须等于 `Chunk.params`。
    Call {
        target: u32,
        argc: u32,
    },
    /// 求值顶层值 thunk；一次 VM 执行中每个值只求值一次，后续引用读取缓存。
    CallValue {
        target: u32,
    },
    /// 弹出 `n_captures` 个捕获值（先压的在下），与函数 `target` 组成闭包压栈。
    MakeClosure {
        target: u32,
        n_captures: u32,
    },
    /// 间接调用：栈顶是实参，实参之下是闭包值。闭包的捕获接在实参后的槽位。
    CallIndirect {
        argc: u32,
    },
    /// 尾调用：实参已在栈顶，复用当前帧（不增长调用栈）。
    /// 只出现在非 memoize 帧的尾位置（lower 保证；违反是编译器 bug）。
    TailCall {
        target: u32,
        argc: u32,
    },
    /// 通过闭包值的尾调用：栈顶是实参，实参之下是闭包值；复用当前帧。
    TailCallIndirect {
        argc: u32,
    },
    /// 弹出返回值，结束当前帧。
    Return,
}

impl fmt::Display for Instr {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Instr::Const(i) => write!(f, "const #{i}"),
            Instr::LoadLocal(s) => write!(f, "load {s}"),
            Instr::StoreLocal(s) => write!(f, "store {s}"),
            Instr::MakeCell => f.write_str("make_cell"),
            Instr::LoadCell(s) => write!(f, "load_cell {s}"),
            Instr::StoreCell(s) => write!(f, "store_cell {s}"),
            Instr::Add => f.write_str("add"),
            Instr::Sub => f.write_str("sub"),
            Instr::Mul => f.write_str("mul"),
            Instr::Neg => f.write_str("neg"),
            Instr::Eq => f.write_str("eq"),
            Instr::Ne => f.write_str("ne"),
            Instr::Lt => f.write_str("lt"),
            Instr::Gt => f.write_str("gt"),
            Instr::Le => f.write_str("le"),
            Instr::Ge => f.write_str("ge"),
            Instr::Concat => f.write_str("concat"),
            Instr::MakeTuple(n) => write!(f, "make_tuple {n}"),
            Instr::MakeList(n) => write!(f, "make_list {n}"),
            Instr::MakeRecord(n) => write!(f, "make_record {n}"),
            Instr::UpdateRecord(n) => write!(f, "update_record {n}"),
            Instr::GetField(i) => write!(f, "get_field #{i}"),
            Instr::MakeStr(n) => write!(f, "make_str {n}"),
            Instr::Pop => f.write_str("pop"),
            Instr::Div => f.write_str("div"),
            Instr::Rem => f.write_str("rem"),
            Instr::Index => f.write_str("index"),
            Instr::Slice { inclusive } => {
                write!(f, "slice{}", if *inclusive { "_inclusive" } else { "" })
            }
            Instr::Assert => f.write_str("assert"),
            Instr::Abort => f.write_str("abort"),
            Instr::MakeVariant {
                ctor,
                name,
                payload,
            } => {
                write!(f, "make_variant ctor={ctor} name=#{name} payload={payload}")
            }
            Instr::TestCtor(ctor) => write!(f, "test_ctor {ctor}"),
            Instr::GetPayload => f.write_str("get_payload"),
            Instr::TupleAt(i) => write!(f, "tuple_at {i}"),
            Instr::EarlyReturn => f.write_str("early_return"),
            Instr::Builtin { op, argc } => write!(f, "builtin {op:?} argc={argc}"),
            Instr::Jump(t) => write!(f, "jump {t}"),
            Instr::JumpIfFalse(t) => write!(f, "jump_if_false {t}"),
            Instr::Call { target, argc } => write!(f, "call fn{target} argc={argc}"),
            Instr::CallValue { target } => write!(f, "call_value fn{target}"),
            Instr::MakeClosure { target, n_captures } => {
                write!(f, "make_closure fn{target} captures={n_captures}")
            }
            Instr::CallIndirect { argc } => write!(f, "call_indirect argc={argc}"),
            Instr::TailCall { target, argc } => write!(f, "tail_call fn{target} argc={argc}"),
            Instr::TailCallIndirect { argc } => write!(f, "tail_call_indirect argc={argc}"),
            Instr::Return => f.write_str("return"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chunk {
    pub name: String,
    /// 参数个数，调用时实参数必须等于它。
    pub params: u32,
    /// 闭包捕获个数；捕获住在参数之后的槽位。顶层声明的 chunk 恒为 0。
    pub captures: u32,
    /// 局部变量槽总数（含参数与捕获），帧建立时全部初始化为 `()`。
    pub n_locals: u32,
    pub code: Vec<Instr>,
    /// 与 `code` 平行，运行时错误回到源码用。
    pub spans: Vec<Span>,
    pub constants: Vec<Value>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BytecodeProgram {
    /// 下标即 `DefId`。
    pub functions: Vec<Chunk>,
    pub entry: Option<u32>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instr_display() {
        assert_eq!(Instr::Const(3).to_string(), "const #3");
        assert_eq!(
            Instr::Call { target: 7, argc: 2 }.to_string(),
            "call fn7 argc=2"
        );
        assert_eq!(Instr::JumpIfFalse(12).to_string(), "jump_if_false 12");
        assert_eq!(Instr::CallValue { target: 7 }.to_string(), "call_value fn7");
    }
}
