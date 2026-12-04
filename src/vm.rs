//! 栈式 VM。局部变量住在帧的底部（建立帧时全部初始化为 `()`），操作数压在它们上面；
//! 调用不消耗 Rust 栈，递归深度只受 `MAX_CALL_DEPTH` 限制（MVP 没有尾调用优化，这是
//! 编译器限制而不是语言承诺）。
//!
//! 两种失败分开：`Runtime` 是类型正确的程序也可能碰到的（调用深度超限），渲染成普通诊断；
//! `Internal` 是 VM 不变量被破坏，只可能来自编译器 bug。

use crate::bytecode::{BytecodeProgram, Chunk, Instr};
use crate::span::Span;
use crate::value::Value;

pub const MAX_CALL_DEPTH: usize = 100_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    Runtime { message: String, span: Option<Span> },
    Internal { message: String, span: Option<Span> },
}

fn internal(message: impl Into<String>, span: Option<Span>) -> RunError {
    RunError::Internal {
        message: message.into(),
        span,
    }
}

struct Frame {
    func: usize,
    pc: usize,
    base: usize,
}

/// 从 `entry` 开始执行，返回它的返回值。
pub fn run(program: &BytecodeProgram, entry: u32) -> Result<Value, RunError> {
    let functions = &program.functions;
    let chunk = functions
        .get(entry as usize)
        .ok_or_else(|| internal("入口函数索引越界", None))?;
    let mut stack: Vec<Value> = vec![Value::Unit; chunk.n_locals as usize];
    let mut frames = vec![Frame {
        func: entry as usize,
        pc: 0,
        base: 0,
    }];

    loop {
        let frame = frames
            .last_mut()
            .ok_or_else(|| internal("没有调用帧", None))?;
        let chunk: &Chunk = functions
            .get(frame.func)
            .ok_or_else(|| internal("函数索引越界", None))?;
        let (instr, span) = match chunk.code.get(frame.pc) {
            Some(instr) => (*instr, chunk.spans.get(frame.pc).copied()),
            None => return Err(internal("pc 越界", None)),
        };
        frame.pc += 1;

        match instr {
            Instr::Const(i) => {
                let value = chunk
                    .constants
                    .get(i as usize)
                    .cloned()
                    .ok_or_else(|| internal("常量索引越界", span))?;
                stack.push(value);
            }
            Instr::LoadLocal(slot) => {
                let at = frame.base + slot as usize;
                let value = stack
                    .get(at)
                    .cloned()
                    .ok_or_else(|| internal("局部变量槽越界", span))?;
                stack.push(value);
            }
            Instr::StoreLocal(slot) => {
                let at = frame.base + slot as usize;
                let value = stack.pop().ok_or_else(|| internal("栈下溢", span))?;
                let target = stack
                    .get_mut(at)
                    .ok_or_else(|| internal("局部变量槽越界", span))?;
                *target = value;
            }
            Instr::Add
            | Instr::Sub
            | Instr::Mul
            | Instr::Eq
            | Instr::Ne
            | Instr::Lt
            | Instr::Gt
            | Instr::Le
            | Instr::Ge => {
                let rhs = stack
                    .pop()
                    .ok_or_else(|| internal("二元运算缺少右操作数", span))?;
                let lhs = stack
                    .pop()
                    .ok_or_else(|| internal("二元运算缺少左操作数", span))?;
                let value = binary(instr, lhs, rhs).map_err(|m| internal(m, span))?;
                stack.push(value);
            }
            Instr::Neg => {
                let operand = stack
                    .pop()
                    .ok_or_else(|| internal("一元运算缺少操作数", span))?;
                match operand {
                    Value::Int(n) => stack.push(Value::Int(-n)),
                    other => return Err(internal(format!("`-` 需要 Int，得到 {other:?}"), span)),
                }
            }
            Instr::Jump(target) => frame.pc = target as usize,
            Instr::JumpIfFalse(target) => match stack.pop() {
                Some(Value::Bool(false)) => frame.pc = target as usize,
                Some(Value::Bool(true)) => {}
                other => return Err(internal(format!("条件跳转需要 Bool，得到 {other:?}"), span)),
            },
            Instr::Call { target, argc } => {
                let callee = functions
                    .get(target as usize)
                    .ok_or_else(|| internal("函数索引越界", span))?;
                if callee.params != argc {
                    return Err(internal(
                        format!(
                            "`{}` 需要 {} 个实参，得到 {argc}",
                            callee.name, callee.params
                        ),
                        span,
                    ));
                }
                if frames.len() >= MAX_CALL_DEPTH {
                    return Err(RunError::Runtime {
                        message: format!(
                            "调用深度超过 {MAX_CALL_DEPTH} 层：MVP 虚拟机没有尾调用优化，递归太深"
                        ),
                        span,
                    });
                }
                let base = stack
                    .len()
                    .checked_sub(argc as usize)
                    .ok_or_else(|| internal("实参数量超过栈深", span))?;
                for _ in argc..callee.n_locals {
                    stack.push(Value::Unit);
                }
                frames.push(Frame {
                    func: target as usize,
                    pc: 0,
                    base,
                });
            }
            Instr::Return => {
                let value = stack.pop().ok_or_else(|| internal("返回时栈为空", span))?;
                let frame = frames
                    .pop()
                    .ok_or_else(|| internal("返回时没有调用帧", None))?;
                if frames.is_empty() {
                    return Ok(value);
                }
                stack.truncate(frame.base);
                stack.push(value);
            }
        }
    }
}

/// 类型检查保证过的运算；类型不对只可能是编译器 bug。
fn binary(op: Instr, lhs: Value, rhs: Value) -> Result<Value, String> {
    use Instr::*;
    use Value::*;
    Ok(match (op, lhs, rhs) {
        (Add, Int(a), Int(b)) => Int(a + b),
        (Sub, Int(a), Int(b)) => Int(a - b),
        (Mul, Int(a), Int(b)) => Int(a * b),
        (Eq, a, b) => Bool(a == b),
        (Ne, a, b) => Bool(a != b),
        (Lt, Int(a), Int(b)) => Bool(a < b),
        (Lt, Str(a), Str(b)) => Bool(a < b),
        (Gt, Int(a), Int(b)) => Bool(a > b),
        (Gt, Str(a), Str(b)) => Bool(a > b),
        (Le, Int(a), Int(b)) => Bool(a <= b),
        (Le, Str(a), Str(b)) => Bool(a <= b),
        (Ge, Int(a), Int(b)) => Bool(a >= b),
        (Ge, Str(a), Str(b)) => Bool(a >= b),
        (op, a, b) => return Err(format!("{op:?} 的操作数类型不对：{a:?}、{b:?}")),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytecode::Chunk;
    use crate::driver;
    use num_bigint::BigInt;

    fn int(n: i64) -> Value {
        Value::Int(n.into())
    }

    fn big(text: &str) -> BigInt {
        BigInt::parse_bytes(text.as_bytes(), 10).unwrap()
    }

    #[test]
    fn double_21_is_42_end_to_end() {
        let src = "double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(21)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
    }

    #[test]
    fn ints_are_arbitrary_precision() {
        assert_eq!(
            driver::run_source("main: () -> Int = 9223372036854775807 + 1\n").unwrap(),
            Value::Int(big("9223372036854775808"))
        );
        let src = "big: Int = 9223372036854775807\nfactorial: (n: Int) -> Int = if n <= 1: 1 else: n * factorial(n - 1)\nmain: () -> Int = big * big - factorial(25)\n";
        let expected = big("9223372036854775807") * big("9223372036854775807")
            - big("15511210043330985984000000");
        assert_eq!(driver::run_source(src).unwrap(), Value::Int(expected));
    }

    #[test]
    fn recursion_if_locals_and_calls() {
        let src = "\
fib: (n: Int) -> Int =
    if n < 2: n else: fib(n - 1) + fib(n - 2)
max: (a: Int, b: Int) -> Int = if a > b: a else: b
main: () -> Int =
    ten: Int = fib(10)
    max(ten, -3) * (if ten >= 55: 10 else: 0 - 1)
";
        assert_eq!(driver::run_source(src).unwrap(), int(550));
        let src = "classify: (n: Int) -> String =\n    if n < 0: \"negative\" else: if n == 0: \"zero\" else: \"positive\"\nmain: () -> String = classify(0 - 5)\n";
        assert_eq!(
            driver::run_source(src).unwrap(),
            Value::Str("negative".into())
        );
        // 分支里的局部绑定与嵌套块右边
        let src = "f: (n: Int) -> Int =\n    if n > 0:\n        a: Int =\n            n * 2\n        a + 1\n    else:\n        0 - n\nmain: () -> Int = f(3) + f(0 - 1)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(8));
    }

    #[test]
    fn comparisons_strings_bools_and_short_circuit() {
        let src = "\
spin: () -> Bool = spin()
main: () -> Bool =
    \"abc\" < \"abd\" && \"a\" == \"a\" && False != True && (True || spin()) && (False && spin()) == False
";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        assert_eq!(
            driver::run_source(
                "main: () -> Bool = \"b\" > \"a\" && \"ab\" <= \"ab\" && \"z\" >= \"z\"\n"
            )
            .unwrap(),
            Value::Bool(true)
        );
        assert_eq!(
            driver::run_source("main: () -> Bool = () == ()\n").unwrap(),
            Value::Bool(true)
        );
        // -(3 - 10) * -2 = 7 * -2
        assert_eq!(
            driver::run_source("main: () -> Int = -(3 - 10) * -2\n").unwrap(),
            int(-14)
        );
        assert_eq!(
            driver::run_source("main: () -> () =\n    if True: ()\n").unwrap(),
            Value::Unit
        );
    }

    #[test]
    fn call_depth_limit_is_a_runtime_error_not_internal() {
        let src = "spin: (n: Int) -> Int = spin(n + 1)\nmain: () -> Int = spin(0)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        match run(&bytecode, entry) {
            Err(RunError::Runtime { message, span }) => {
                assert!(message.contains("调用深度"), "{message}");
                assert!(span.is_some());
            }
            other => panic!("expected runtime error, got {other:?}"),
        }
        // 上限之内正常返回（不冒充 TCO：这里只是深度 50001 < 100000）
        let src = "count: (n: Int, acc: Int) -> Int = if n == 0: acc else: count(n - 1, acc + 1)\nmain: () -> Int = count(50000, 0)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        assert_eq!(run(&bytecode, entry).unwrap(), int(50000));
    }

    #[test]
    fn broken_bytecode_is_an_internal_error() {
        let chunk = |code: Vec<Instr>, constants: Vec<Value>| BytecodeProgram {
            functions: vec![Chunk {
                name: "t".into(),
                params: 0,
                n_locals: 0,
                code,
                spans: Vec::new(),
                constants,
            }],
            entry: Some(0),
        };
        // Add 作用在 Bool 上：类型检查不可能放过，只能是编译器 bug
        let bad = chunk(
            vec![Instr::Const(0), Instr::Const(0), Instr::Add, Instr::Return],
            vec![Value::Bool(true)],
        );
        assert!(matches!(run(&bad, 0), Err(RunError::Internal { .. })));
        // 栈下溢、条件不是 Bool、入口越界
        assert!(matches!(
            run(&chunk(vec![Instr::Return], vec![]), 0),
            Err(RunError::Internal { .. })
        ));
        let not_bool = chunk(
            vec![Instr::Const(0), Instr::JumpIfFalse(0), Instr::Return],
            vec![Value::Unit],
        );
        assert!(matches!(run(&not_bool, 0), Err(RunError::Internal { .. })));
        assert!(matches!(
            run(&chunk(vec![Instr::Return], vec![]), 7),
            Err(RunError::Internal { .. })
        ));
    }
}
