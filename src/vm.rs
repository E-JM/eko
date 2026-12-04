//! 栈式 VM。局部变量住在帧的底部（建立帧时全部初始化为 `()`），操作数压在它们上面；
//! 调用不消耗 Rust 栈。尾调用（`TailCall` / `TailCallIndirect`）复用当前帧，真正的尾递归
//! 不增长调用栈；非尾递归深度只受 `MAX_CALL_DEPTH` 限制（编译器限制，不是语言承诺）。
//!
//! 闭包是 `Value::Closure`（函数下标 + 捕获环境）；间接调用把捕获接在实参之后的槽位。
//!
//! 两种失败分开：`Runtime` 是类型正确的程序也可能碰到的（调用深度超限），渲染成普通诊断；
//! `Internal` 是 VM 不变量被破坏，只可能来自编译器 bug。

use std::rc::Rc;

use crate::bytecode::{BytecodeProgram, Chunk, Instr};
use crate::span::Span;
use crate::value::{Closure, Value};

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
    /// 此帧返回时是否写入顶层值缓存。
    memoize: bool,
}

#[derive(Clone)]
enum TopValueState {
    Unevaluated,
    Evaluating,
    Evaluated(Value),
}

/// 从 `entry` 开始执行，返回它的返回值。每次执行都有独立的顶层值缓存。
pub fn run(program: &BytecodeProgram, entry: u32) -> Result<Value, RunError> {
    execute(program, entry, None)
}

#[cfg(test)]
fn run_counting(program: &BytecodeProgram, entry: u32) -> (Result<Value, RunError>, Vec<usize>) {
    let mut counts = vec![0; program.functions.len()];
    let result = execute(program, entry, Some(&mut counts));
    (result, counts)
}

fn execute(
    program: &BytecodeProgram,
    entry: u32,
    mut eval_counts: Option<&mut [usize]>,
) -> Result<Value, RunError> {
    let functions = &program.functions;
    let chunk = functions
        .get(entry as usize)
        .ok_or_else(|| internal("入口函数索引越界", None))?;
    let mut stack: Vec<Value> = vec![Value::Unit; chunk.n_locals as usize];
    let mut top_values = vec![TopValueState::Unevaluated; functions.len()];
    let mut frames = vec![Frame {
        func: entry as usize,
        pc: 0,
        base: 0,
        memoize: false,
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
                if callee.params != argc || callee.captures != 0 {
                    return Err(internal(
                        format!(
                            "`{}` 需要 {} 个实参，得到 {argc}",
                            callee.name, callee.params
                        ),
                        span,
                    ));
                }
                if frames.len() >= MAX_CALL_DEPTH {
                    return Err(call_depth_error(span));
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
                    memoize: false,
                });
            }
            Instr::MakeClosure { target, n_captures } => {
                if functions.get(target as usize).is_none() {
                    return Err(internal("闭包函数索引越界", span));
                }
                let n = n_captures as usize;
                if stack.len() < n {
                    return Err(internal("闭包捕获值不足", span));
                }
                let captures = stack.split_off(stack.len() - n);
                stack.push(Value::Closure(Rc::new(Closure {
                    func: target as usize,
                    captures,
                })));
            }
            Instr::CallIndirect { argc } => {
                let (closure, callee, args) = pop_closure_call(&mut stack, argc, functions, span)?;
                if frames.len() >= MAX_CALL_DEPTH {
                    return Err(call_depth_error(span));
                }
                let base = stack.len();
                stack.extend(args);
                stack.extend(closure.captures.iter().cloned());
                for _ in (callee.params + callee.captures)..callee.n_locals {
                    stack.push(Value::Unit);
                }
                frames.push(Frame {
                    func: closure.func,
                    pc: 0,
                    base,
                    memoize: false,
                });
            }
            Instr::TailCall { target, argc } => {
                let callee = functions
                    .get(target as usize)
                    .ok_or_else(|| internal("尾调用函数索引越界", span))?;
                if callee.params != argc || callee.captures != 0 {
                    return Err(internal(
                        format!(
                            "尾调用 `{}` 需要 {} 个实参，得到 {argc}",
                            callee.name, callee.params
                        ),
                        span,
                    ));
                }
                if frame.memoize {
                    return Err(internal("值 thunk 里不应出现尾调用指令", span));
                }
                let args = pop_args(&mut stack, argc, span)?;
                stack.truncate(frame.base);
                stack.extend(args);
                for _ in callee.params..callee.n_locals {
                    stack.push(Value::Unit);
                }
                frame.func = target as usize;
                frame.pc = 0;
            }
            Instr::TailCallIndirect { argc } => {
                let (closure, callee, args) = pop_closure_call(&mut stack, argc, functions, span)?;
                if frame.memoize {
                    return Err(internal("值 thunk 里不应出现尾调用指令", span));
                }
                stack.truncate(frame.base);
                stack.extend(args);
                stack.extend(closure.captures.iter().cloned());
                for _ in (callee.params + callee.captures)..callee.n_locals {
                    stack.push(Value::Unit);
                }
                frame.func = closure.func;
                frame.pc = 0;
            }
            Instr::CallValue { target } => {
                let index = target as usize;
                let callee = functions
                    .get(index)
                    .ok_or_else(|| internal("顶层值函数索引越界", span))?;
                if callee.params != 0 {
                    return Err(internal("顶层值 thunk 不能有参数", span));
                }
                let cached = match top_values.get(index) {
                    Some(TopValueState::Evaluated(value)) => Some(value.clone()),
                    Some(TopValueState::Evaluating) => {
                        return Err(internal(
                            "顶层值缓存出现求值环：resolver 应在代码生成前拒绝它",
                            span,
                        ));
                    }
                    Some(TopValueState::Unevaluated) => None,
                    None => return Err(internal("顶层值缓存索引越界", span)),
                };
                if let Some(value) = cached {
                    stack.push(value);
                    continue;
                }
                if frames.len() >= MAX_CALL_DEPTH {
                    return Err(call_depth_error(span));
                }
                if let Some(counts) = eval_counts.as_deref_mut() {
                    counts[index] += 1;
                }
                top_values[index] = TopValueState::Evaluating;
                let base = stack.len();
                for _ in 0..callee.n_locals {
                    stack.push(Value::Unit);
                }
                frames.push(Frame {
                    func: index,
                    pc: 0,
                    base,
                    memoize: true,
                });
            }
            Instr::Return => {
                let value = stack.pop().ok_or_else(|| internal("返回时栈为空", span))?;
                let frame = frames
                    .pop()
                    .ok_or_else(|| internal("返回时没有调用帧", None))?;
                if frame.memoize {
                    let slot = top_values
                        .get_mut(frame.func)
                        .ok_or_else(|| internal("返回时顶层值缓存索引越界", span))?;
                    if !matches!(&*slot, TopValueState::Evaluating) {
                        return Err(internal("顶层值返回时缓存不在求值状态", span));
                    }
                    *slot = TopValueState::Evaluated(value.clone());
                }
                if frames.is_empty() {
                    return Ok(value);
                }
                stack.truncate(frame.base);
                stack.push(value);
            }
        }
    }
}

fn call_depth_error(span: Option<Span>) -> RunError {
    RunError::Runtime {
        message: format!(
            "调用深度超过 {MAX_CALL_DEPTH} 层：非尾递归太深（尾调用不增长栈，不受此限制）"
        ),
        span,
    }
}

/// 弹出栈顶 `argc` 个实参（保持顺序）。
fn pop_args(stack: &mut Vec<Value>, argc: u32, span: Option<Span>) -> Result<Vec<Value>, RunError> {
    let n = argc as usize;
    if stack.len() < n {
        return Err(internal("实参数量超过栈深", span));
    }
    Ok(stack.split_off(stack.len() - n))
}

/// 间接调用：栈布局是 [闭包, 实参…]。弹出并校验闭包与实参，返回闭包、它的 chunk 和实参。
fn pop_closure_call<'a>(
    stack: &mut Vec<Value>,
    argc: u32,
    functions: &'a [Chunk],
    span: Option<Span>,
) -> Result<(Rc<Closure>, &'a Chunk, Vec<Value>), RunError> {
    let n = argc as usize;
    if stack.len() < n + 1 {
        return Err(internal("间接调用缺少闭包值或实参", span));
    }
    let args = stack.split_off(stack.len() - n);
    let value = stack
        .pop()
        .ok_or_else(|| internal("间接调用缺少闭包值", span))?;
    let Value::Closure(closure) = value else {
        return Err(internal(
            format!("间接调用需要函数值，得到 {value:?}"),
            span,
        ));
    };
    let callee = functions
        .get(closure.func)
        .ok_or_else(|| internal("闭包函数索引越界", span))?;
    if callee.params as usize != n {
        return Err(internal(
            format!(
                "闭包 `{}` 需要 {} 个实参，得到 {n}",
                callee.name, callee.params
            ),
            span,
        ));
    }
    if callee.captures as usize != closure.captures.len() {
        return Err(internal("闭包捕获数量与函数不匹配", span));
    }
    Ok((closure, callee, args))
}

/// 类型检查保证过的运算；类型不对只可能是编译器 bug。
fn binary(op: Instr, lhs: Value, rhs: Value) -> Result<Value, String> {
    use Instr::*;
    use Value::*;
    Ok(match (op, lhs, rhs) {
        (Add, Int(a), Int(b)) => Int(a + b),
        (Sub, Int(a), Int(b)) => Int(a - b),
        (Mul, Int(a), Int(b)) => Int(a * b),
        // 函数相等设计未定义：类型检查拒绝（E4001），走到这里只能是编译器 bug。
        (Eq | Ne, Closure(_), _) | (Eq | Ne, _, Closure(_)) => {
            return Err("函数值不能比较相等".to_string())
        }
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
    fn top_level_values_are_evaluated_once_per_run() {
        // 若每次引用都重新调用 thunk，这个程序会进行 2^40 次求值；缓存后每条链只跑一次。
        let mut src = "a0: Int = 1\n".to_string();
        for i in 1..=40 {
            src.push_str(&format!("a{i}: Int = a{} + a{}\n", i - 1, i - 1));
        }
        src.push_str("main: () -> Int = a40\n");
        let (bytecode, entry) = driver::compile_source(&src).unwrap();
        let (result, counts) = run_counting(&bytecode, entry);
        assert_eq!(
            result.unwrap(),
            Value::Int(BigInt::from(1u8) << 40),
            "缓存不能改变顶层值"
        );
        assert!(
            counts.iter().take(41).all(|count| *count == 1),
            "每个顶层值恰好求值一次：{counts:?}"
        );
        assert_eq!(counts[41], 0, "main 是普通函数，不是值 thunk");
    }

    #[test]
    fn call_depth_limit_is_a_runtime_error_not_internal() {
        // 非尾递归（结果还要加 1）才受深度限制；尾递归自旋见 tco 测试。
        let src = "spin: (n: Int) -> Int = 1 + spin(n + 1)\nmain: () -> Int = spin(0)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        match run(&bytecode, entry) {
            Err(RunError::Runtime { message, span }) => {
                assert!(message.contains("调用深度"), "{message}");
                assert!(span.is_some());
            }
            other => panic!("expected runtime error, got {other:?}"),
        }
    }

    #[test]
    fn function_values_and_closures_end_to_end() {
        // 任务书要求的用例：lambda 传给高阶函数
        let src = "apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\nmain: () -> Int = apply((n): n * 2, 21)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
        // 顶层函数作为值
        let src = "apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\ndouble: (x: Int) -> Int = x * 2\nmain: () -> Int = apply(double, 21)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
        // 函数类型值绑定（无名参数注解 + lambda），并被调用
        let src = "square: (Int) -> Int = (x): x * x\nmain: () -> Int = square(9)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(81));
        // 局部不可变绑定持有函数值
        let src = "make_adder: (n: Int) -> (Int) -> Int = (x): x + n\nmain: () -> Int =\n    add2: (Int) -> Int = make_adder(2)\n    add2(40)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
    }

    #[test]
    fn closures_capture_immutably_and_lexically() {
        // 捕获外层参数与局部绑定（多个捕获）
        let src = "f: (a: Int) -> (Int) -> Int =\n    b: Int = a * 10\n    (x): a + b + x\nmain: () -> Int = f(1)(2)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(13));
        // 返回闭包、嵌套闭包：每层捕获自己的与外层传下来的
        let src = "curry_add: (n: Int) -> (Int) -> (Int) -> Int =\n    (a): (b): n + a + b\nmain: () -> Int = curry_add(1)(2)(3)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(6));
        // 两个闭包捕获同一不可变值，互不影响
        let src = "main: () -> Int =\n    n: Int = 5\n    f: (Int) -> Int = (x): x + n\n    g: (Int) -> Int = (x): x * n\n    f(1) + g(1)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(11));
        // 词法作用域：闭包看到的是定义点的绑定
        let src = "apply_twice: (f: (Int) -> Int, x: Int) -> Int = f(f(x))\nmain: () -> Int =\n    n: Int = 3\n    apply_twice((x): x + n, 0)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(6));
        // if 分支返回闭包；块体 lambda
        let src = "choose: (b: Bool) -> (Int) -> Int =\n    if b: (x): x + 1 else: (x): x * 2\nmain: () -> Int =\n    h: (Int) -> Int =\n        (x):\n            y: Int = x * 10\n            y + 1\n    choose(True)(h(4))\n";
        // h(4) = 41，choose(True) 是 (x): x + 1 → 42
        assert_eq!(driver::run_source(src).unwrap(), int(42));
    }

    #[test]
    fn closures_are_immutable_values() {
        // 闭包是值：可以传递、存储、多次调用，捕获不会被调用修改
        let src = "counter: (f: (Int) -> Int) -> Int = f(1) + f(2) + f(3)\nmain: () -> Int =\n    n: Int = 10\n    counter((x): x + n)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(36));
        // main 返回闭包：开发期工具打印占位（不是语言语义）
        assert_eq!(
            driver::run_source("main: () -> (Int) -> Int = (x): x\n")
                .unwrap()
                .to_string(),
            "<closure>"
        );
    }

    #[test]
    fn tail_calls_reuse_the_frame() {
        // 真正的 TCO：一百万层尾递归不增长调用栈（远低于 MAX_CALL_DEPTH 也远超它）。
        let src = "count_down: (n: Int, acc: Int) -> Int = if n == 0: acc else: count_down(n - 1, acc + 1)\nmain: () -> Int = count_down(1000000, 0)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        assert_eq!(run(&bytecode, entry).unwrap(), int(1000000));

        // 间接尾调用：通过函数值互相递归，直接 / 间接两种尾调用交替也不增长栈。
        let src = "tail_apply: (f: (Int) -> Int, x: Int) -> Int = f(x)\ncount: (n: Int) -> Int = if n == 0: 0 else: tail_apply(count, n - 1)\nmain: () -> Int = count(100000)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        assert_eq!(run(&bytecode, entry).unwrap(), int(0));

        // 闭包尾调用函数值：loop2 的尾位置是 count_via（直接），count_via 的尾位置是
        // 闭包值 f（间接），两种尾调用交替也不增长栈。
        let src = "count_via: (f: (Int) -> Int, n: Int) -> Int = if n == 0: 0 else: f(n - 1)\nloop2: (n: Int) -> Int = count_via(loop2, n)\nmain: () -> Int = loop2(100000)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        assert_eq!(run(&bytecode, entry).unwrap(), int(0));
    }

    #[test]
    fn broken_bytecode_is_an_internal_error() {
        let chunk = |code: Vec<Instr>, constants: Vec<Value>| BytecodeProgram {
            functions: vec![Chunk {
                name: "t".into(),
                params: 0,
                captures: 0,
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
        // 即使 resolver 漏掉了值环，VM 也不能递归到栈上限。
        let cyclic = chunk(vec![Instr::CallValue { target: 0 }, Instr::Return], vec![]);
        assert!(matches!(run(&cyclic, 0), Err(RunError::Internal { .. })));
        // 函数值相等：类型检查应已拒绝，VM 不偷偷按指针比较
        let closure_eq = chunk(
            vec![
                Instr::MakeClosure {
                    target: 0,
                    n_captures: 0,
                },
                Instr::MakeClosure {
                    target: 0,
                    n_captures: 0,
                },
                Instr::Eq,
                Instr::Return,
            ],
            vec![],
        );
        assert!(matches!(
            run(&closure_eq, 0),
            Err(RunError::Internal { .. })
        ));
        // 间接调用非闭包值
        let bad_indirect = chunk(
            vec![
                Instr::Const(0),
                Instr::CallIndirect { argc: 0 },
                Instr::Return,
            ],
            vec![Value::Unit],
        );
        assert!(matches!(
            run(&bad_indirect, 0),
            Err(RunError::Internal { .. })
        ));
        // memoize 帧里出现尾调用指令：lower 不应生成
        let mut program = chunk(vec![Instr::CallValue { target: 1 }, Instr::Return], vec![]);
        program.functions.push(Chunk {
            name: "thunk".into(),
            params: 0,
            captures: 0,
            n_locals: 0,
            code: vec![Instr::TailCall { target: 0, argc: 0 }, Instr::Return],
            spans: Vec::new(),
            constants: Vec::new(),
        });
        assert!(matches!(run(&program, 0), Err(RunError::Internal { .. })));
    }
}
