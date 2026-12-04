//! 字节码：每个顶层声明（函数或值绑定的 thunk）一个 `Chunk`。栈式 VM：局部变量住在
//! 帧的底部，操作数压在它们上面。MVP 指令集只够 PLAN 5.6 列出的那些。

use std::fmt;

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
    /// 弹出记录，压入字段的值；操作数是字段名（Str）在常量池里的下标。
    GetField(u32),
    /// 弹出 n 个值（先压的在下），按插值显示规则格式化成 String 并拼接。
    MakeStr(u32),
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
            Instr::GetField(i) => write!(f, "get_field #{i}"),
            Instr::MakeStr(n) => write!(f, "make_str {n}"),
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
