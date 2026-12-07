//! 栈式 VM。局部变量住在帧的底部（建立帧时全部初始化为 `()`），操作数压在它们上面；
//! 调用不消耗 Rust 栈。尾调用（`TailCall` / `TailCallIndirect`）复用当前帧，真正的尾递归
//! 不增长调用栈；非尾递归深度只受 `MAX_CALL_DEPTH` 限制（编译器限制，不是语言承诺）。
//!
//! 闭包是 `Value::Closure`（函数下标 + 捕获环境）；间接调用把捕获接在实参之后的槽位。
//!
//! 三种失败分开：`Runtime` 是类型正确的程序也可能碰到的（调用深度超限），渲染成普通诊断；
//! `Panic` 是 `~>` 通道真的停了（M4：`/ 0`、`% 0`、索引越界、`assert` 失败、`abort`）——
//! 不在函数边界捕获、不是 `Err`，渲染成 `panic[E5002]`，退出码 1；
//! `Internal` 是 VM 不变量被破坏，只可能来自编译器 bug。

use std::cell::RefCell;
use std::io::{BufRead, Read as IoRead, Write as IoWrite};
use std::rc::Rc;

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};

use crate::ast::{builtin_ctor, Builtin, CapabilityKind};
use crate::bytecode::{BytecodeProgram, Chunk, Instr};
use crate::span::Span;
use crate::value::{Closure, FileHandle, Value};

pub const MAX_CALL_DEPTH: usize = 100_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    Runtime {
        message: String,
        span: Option<Span>,
    },
    /// VM 中止：用户可见的运行时失败，带位置；不是 `Err`，也不是内部错误。
    Panic {
        message: String,
        span: Option<Span>,
    },
    Internal {
        message: String,
        span: Option<Span>,
    },
}

fn internal(message: impl Into<String>, span: Option<Span>) -> RunError {
    RunError::Internal {
        message: message.into(),
        span,
    }
}

/// 中止：消息以“中止：”开头，位置是出错的那条指令。
fn panic(message: impl Into<String>, span: Option<Span>) -> RunError {
    RunError::Panic {
        message: message.into(),
        span,
    }
}

/// `Return` 的共同部分：弹出当前帧（memoize 帧写缓存）；返回 `Some(value)` 表示整个程序结束。
fn return_from_frame(
    frames: &mut Vec<Frame>,
    stack: &mut Vec<Value>,
    top_values: &mut [TopValueState],
    value: Value,
    span: Option<Span>,
) -> Result<Option<Value>, RunError> {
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
        return Ok(Some(value));
    }
    stack.truncate(frame.base);
    stack.push(value);
    Ok(None)
}

/// 负下标从末尾数：`-1` 是最后一个；落在外面就是越界。
fn resolve_index(idx: &BigInt, len: usize) -> Option<usize> {
    let len_big = BigInt::from(len);
    let resolved = if idx.is_negative() {
        idx + &len_big
    } else {
        idx.clone()
    };
    if resolved.is_negative() || resolved >= len_big {
        return None;
    }
    resolved.to_usize()
}

/// 切片端点：缺省用 `default`，负数从末尾数，结果 clamp 到 `[0, len]`。
fn clamp_bound(bound: Option<&BigInt>, len: usize, default: usize) -> usize {
    let Some(bound) = bound else {
        return default;
    };
    let len_big = BigInt::from(len);
    let resolved = if bound.is_negative() {
        bound + &len_big
    } else {
        bound.clone()
    };
    if resolved.is_negative() {
        0
    } else if resolved >= len_big {
        len
    } else {
        resolved.to_usize().unwrap_or(default)
    }
}

fn slice_bounds(
    start: Option<&BigInt>,
    end: Option<&BigInt>,
    inclusive: bool,
    len: usize,
) -> (usize, usize) {
    let s = clamp_bound(start, len, 0);
    let e = clamp_bound(end, len, len);
    let e = if inclusive { (e + 1).min(len) } else { e };
    (s, e.max(s))
}

/// `x[i]`：list 元素 / String 的码点；越界中止（不是 `Err`）。
fn index_value(obj: Value, idx: &BigInt, span: Option<Span>) -> Result<Value, RunError> {
    match obj {
        Value::List(items) => match resolve_index(idx, items.len()) {
            Some(i) => Ok(items[i].clone()),
            None => Err(panic(
                format!(
                    "中止：索引越界：list 长度 {}，下标 {idx}（有效范围 -{} 到 {}）",
                    items.len(),
                    items.len(),
                    items.len() as i128 - 1
                ),
                span,
            )),
        },
        Value::Str(text) => {
            let chars: Vec<char> = text.chars().collect();
            match resolve_index(idx, chars.len()) {
                Some(i) => Ok(Value::Char(chars[i])),
                None => Err(panic(
                    format!(
                        "中止：索引越界：String 有 {} 个码点，下标 {idx}（有效范围 -{} 到 {}）",
                        chars.len(),
                        chars.len(),
                        chars.len() as i128 - 1
                    ),
                    span,
                )),
            }
        }
        other => Err(internal(
            format!("索引需要 list 或 String，得到 {other:?}"),
            span,
        )),
    }
}

/// `x[a:b]`：两端 clamp，不中止；String 按码点。
fn slice_value(
    obj: Value,
    start: Option<&BigInt>,
    end: Option<&BigInt>,
    inclusive: bool,
) -> Result<Value, String> {
    match obj {
        Value::List(items) => {
            let (s, e) = slice_bounds(start, end, inclusive, items.len());
            Ok(Value::List(Rc::new(items[s..e].to_vec())))
        }
        Value::Str(text) => {
            let chars: Vec<char> = text.chars().collect();
            let (s, e) = slice_bounds(start, end, inclusive, chars.len());
            let out: String = chars[s..e].iter().collect();
            Ok(Value::Str(Rc::from(out.as_str())))
        }
        other => Err(format!("切片需要 list 或 String，得到 {other:?}")),
    }
}

/// `Int.div` / `Int.rem` 失败时的载荷：`DivByZero` / `RemByZero`。
fn int_err(ctor: crate::ast::CtorId, name: &str) -> Value {
    Value::variant(ctor.0, name, None)
}

/// 容器的“长度”：list 元素数或 String 码点数。
fn container_len(obj: &Value) -> usize {
    match obj {
        Value::List(items) => items.len(),
        Value::Str(s) => s.chars().count(),
        _ => 0,
    }
}

/// 从内建高阶函数调用 eko 闭包。生成一个很小的 trampoline chunk，实参与捕获仍由
/// 普通 `CallIndirect` 处理；回调里的 panic / internal error 原样传播。
#[allow(clippy::too_many_arguments)]
fn execute_callback(
    program: &BytecodeProgram,
    closure: &Rc<Closure>,
    args: Vec<Value>,
    span: Option<Span>,
    current_depth: usize,
    callback_depth: usize,
    top_values: &mut [TopValueState],
    eval_counts: Option<&mut [usize]>,
) -> Result<Value, RunError> {
    if callback_depth >= MAX_CALLBACK_NESTING {
        return Err(RunError::Runtime {
            message: format!("嵌套内建回调超过 {MAX_CALLBACK_NESTING} 层（编译器健壮性限制）"),
            span,
        });
    }
    let mut constants = vec![Value::Closure(closure.clone())];
    let argc = args.len() as u32;
    constants.extend(args);
    let mut code: Vec<Instr> = (0..constants.len() as u32).map(Instr::Const).collect();
    code.extend([Instr::CallIndirect { argc }, Instr::Return]);
    let spans = vec![Span::default(); code.len()];
    let chunk = Chunk {
        name: "builtin.callback".to_string(),
        params: 0,
        captures: 0,
        n_locals: 0,
        code,
        spans,
        constants,
    };
    // trampoline 是独立入口，不修改也不克隆原 program；顶层值缓存与调用预算共享。
    execute_inner(
        program,
        CALLBACK_ENTRY,
        eval_counts,
        current_depth,
        callback_depth + 1,
        top_values,
        Some(&chunk),
        Vec::new(),
    )
}

fn fs_record(ctor: crate::ast::CtorId, name: &str, fields: Vec<(&str, Value)>) -> Value {
    let mut fields = fields
        .into_iter()
        .map(|(name, value)| (name.to_string(), value))
        .collect::<Vec<_>>();
    fields.sort_by(|a, b| a.0.cmp(&b.0));
    Value::variant(ctor.0, name, Some(Value::Record(Rc::new(fields))))
}

fn fs_io(path: &str, message: impl Into<String>) -> Value {
    fs_record(
        builtin_ctor::IO,
        "Io",
        vec![
            ("path", Value::Str(Rc::from(path))),
            ("msg", Value::Str(Rc::from(message.into().as_str()))),
        ],
    )
}

fn fs_from_io(error: &std::io::Error, path: &str) -> Value {
    let path_value = || Value::Str(Rc::from(path));
    match error.kind() {
        std::io::ErrorKind::NotFound => fs_record(
            builtin_ctor::NOT_FOUND,
            "NotFound",
            vec![("path", path_value())],
        ),
        std::io::ErrorKind::PermissionDenied => fs_record(
            builtin_ctor::PERMISSION,
            "Permission",
            vec![("path", path_value())],
        ),
        _ => fs_io(path, error.to_string()),
    }
}

/// 路径是 C API 的边界：含 NUL 必须失败，不能被 `fopen` 静默截断。
fn fs_open(path: &str, mode: &str) -> Result<Rc<RefCell<FileHandle>>, Value> {
    if path.contains('\0') {
        return Err(fs_io(path, "路径含 U+0000，不能传给文件系统"));
    }
    let mut options = std::fs::OpenOptions::new();
    match mode {
        "r" => {
            options.read(true);
        }
        "w" => {
            options.write(true).create(true).truncate(true);
        }
        _ => {
            return Err(fs_io(
                path,
                format!("不支持的打开模式 `{mode}`（只支持 `r` / `w`）"),
            ))
        }
    }
    options
        .open(path)
        .map(|file| {
            Rc::new(RefCell::new(FileHandle {
                path: path.to_string(),
                file: Some(file),
            }))
        })
        .map_err(|error| fs_from_io(&error, path))
}

fn close_file(file: &Rc<RefCell<FileHandle>>) {
    // close 失败按设计不暴露；取走 File 后 Drop 负责关闭 OS 句柄。
    let _ = file.borrow_mut().file.take();
}

/// 内建函数：实参类型由检查器保证，不对只可能是编译器 bug。
#[allow(clippy::too_many_arguments)]
fn builtin(
    program: &BytecodeProgram,
    op: Builtin,
    args: Vec<Value>,
    span: Option<Span>,
    current_depth: usize,
    callback_depth: usize,
    top_values: &mut [TopValueState],
    mut eval_counts: Option<&mut [usize]>,
) -> Result<Value, RunError> {
    let some = |v: Value| Value::variant(builtin_ctor::SOME.0, "Some", Some(v));
    let none = || Value::variant(builtin_ctor::NONE.0, "None", None);
    let ok = |v: Value| Value::variant(builtin_ctor::OK.0, "Ok", Some(v));
    let err = |e: Value| Value::variant(builtin_ctor::ERR.0, "Err", Some(e));
    let mut callback = |f: &Rc<Closure>, args| {
        execute_callback(
            program,
            f,
            args,
            span,
            current_depth,
            callback_depth,
            top_values,
            eval_counts.as_deref_mut(),
        )
    };
    match (op, args.as_slice()) {
        (Builtin::OutPrintln, [Value::Capability(CapabilityKind::Out), Value::Str(text)]) => {
            // String 是 (ptr, len) 语义：NUL 只是普通字符，不能按 C 字符串截断。
            let _ = writeln!(std::io::stdout().lock(), "{text}");
            Ok(Value::Unit)
        }
        (Builtin::InReadline, [Value::Capability(CapabilityKind::In)]) => {
            let mut bytes = Vec::new();
            let read = std::io::stdin()
                .lock()
                .read_until(b'\n', &mut bytes)
                .map_err(|error| RunError::Runtime {
                    message: format!("读取标准输入失败：{error}"),
                    span,
                })?;
            if read == 0 {
                return Ok(none());
            }
            if bytes.last() == Some(&b'\n') {
                bytes.pop();
                if bytes.last() == Some(&b'\r') {
                    bytes.pop();
                }
            }
            let text = String::from_utf8_lossy(&bytes);
            Ok(some(Value::Str(Rc::from(text.as_ref()))))
        }
        (
            Builtin::FsOpen,
            [Value::Capability(CapabilityKind::Fs), Value::Str(path), Value::Str(mode)],
        ) => Ok(match fs_open(path, mode) {
            Ok(file) => ok(Value::File(file)),
            Err(error) => err(error),
        }),
        (
            Builtin::FsWithOpen,
            [Value::Capability(CapabilityKind::Fs), Value::Str(path), Value::Str(mode), Value::Closure(body)],
        ) => {
            match fs_open(path, mode) {
                Err(error) => Ok(err(error)),
                Ok(file) => {
                    // 无论回调返回 Ok 还是 Err（以及 VM 失败），都先关闭再传播。
                    let result = callback(body, vec![Value::File(file.clone())]);
                    close_file(&file);
                    result
                }
            }
        }
        (Builtin::FileRead, [Value::File(file)]) => {
            let mut handle = file.borrow_mut();
            let path = handle.path.clone();
            let Some(raw) = handle.file.as_mut() else {
                return Ok(err(fs_io(&path, "文件已经关闭")));
            };
            let mut bytes = Vec::new();
            if let Err(error) = raw.read_to_end(&mut bytes) {
                return Ok(err(fs_from_io(&error, &path)));
            }
            Ok(match String::from_utf8(bytes) {
                Ok(text) => ok(Value::Str(Rc::from(text.as_str()))),
                Err(error) => {
                    let at = error.utf8_error().valid_up_to();
                    err(fs_record(
                        builtin_ctor::BAD_UTF8,
                        "BadUtf8",
                        vec![
                            ("path", Value::Str(Rc::from(path.as_str()))),
                            ("at", Value::Int(at.into())),
                        ],
                    ))
                }
            })
        }
        (Builtin::FileWrite, [Value::File(file), Value::Str(text)]) => {
            let mut handle = file.borrow_mut();
            let path = handle.path.clone();
            let Some(raw) = handle.file.as_mut() else {
                return Ok(err(fs_io(&path, "文件已经关闭")));
            };
            Ok(match raw.write_all(text.as_bytes()) {
                Ok(()) => ok(Value::Unit),
                Err(error) => err(fs_from_io(&error, &path)),
            })
        }
        (Builtin::FileWith, [Value::File(file), Value::Closure(body)]) => {
            let result = callback(body, vec![Value::File(file.clone())]);
            close_file(file);
            result
        }
        (Builtin::Length, [Value::List(items)]) => Ok(Value::Int(items.len().into())),
        (Builtin::Length, [Value::Str(s)]) => Ok(Value::Int(s.chars().count().into())),
        (Builtin::Reverse, [Value::List(items)]) => {
            let mut out = (**items).clone();
            out.reverse();
            Ok(Value::List(Rc::new(out)))
        }
        (Builtin::Reverse, [Value::Str(s)]) => {
            let out: String = s.chars().rev().collect();
            Ok(Value::Str(Rc::from(out.as_str())))
        }
        // `get` / `first` / `last` 是 `[]` 的 total 孪生：越界给 None，负下标与 [] 一致。
        (Builtin::Get, [obj @ (Value::List(_) | Value::Str(_)), Value::Int(i)]) => {
            Ok(match resolve_index(i, container_len(obj)) {
                Some(_) => some(
                    index_value(obj.clone(), i, None).map_err(|_| internal("get 越界", span))?,
                ),
                None => none(),
            })
        }
        (Builtin::First, [obj @ (Value::List(_) | Value::Str(_))]) => {
            Ok(if container_len(obj) == 0 {
                none()
            } else {
                some(
                    index_value(obj.clone(), &BigInt::from(0), None)
                        .map_err(|_| internal("first 越界", span))?,
                )
            })
        }
        (Builtin::Last, [obj @ (Value::List(_) | Value::Str(_))]) => {
            Ok(if container_len(obj) == 0 {
                none()
            } else {
                some(
                    index_value(obj.clone(), &BigInt::from(-1), None)
                        .map_err(|_| internal("last 越界", span))?,
                )
            })
        }
        (Builtin::Sum, [Value::List(items)]) => {
            let mut total = BigInt::from(0);
            for item in items.iter() {
                let Value::Int(n) = item else {
                    return Err(internal(format!("`sum` 的元素不是 Int：{item:?}"), span));
                };
                total += n;
            }
            Ok(Value::Int(total))
        }
        (Builtin::Min, [Value::List(items)]) | (Builtin::Max, [Value::List(items)]) => {
            let mut best: Option<BigInt> = None;
            for item in items.iter() {
                let Value::Int(n) = item else {
                    return Err(internal(
                        format!("`min` / `max` 的元素不是 Int：{item:?}"),
                        span,
                    ));
                };
                let better = match &best {
                    None => true,
                    Some(b) if op == Builtin::Min => n < b,
                    Some(b) => n > b,
                };
                if better {
                    best = Some(n.clone());
                }
            }
            Ok(best.map(|n| some(Value::Int(n))).unwrap_or_else(none))
        }
        (Builtin::Contains, [Value::List(items), needle]) => {
            // `contains` 也是相等比较，不能让闭包经 `PartialEq` 退化成指针比较。
            if needle.contains_closure()
                || needle.contains_capability()
                || items.iter().any(Value::contains_closure)
                || items.iter().any(Value::contains_capability)
            {
                return Err(internal("`contains` 的 list 含闭包或能力，不能比较", span));
            }
            Ok(Value::Bool(items.contains(needle)))
        }
        (Builtin::IntAbs, [Value::Int(n)]) => Ok(Value::Int(n.abs())),
        (Builtin::BoolNot, [Value::Bool(b)]) => Ok(Value::Bool(!b)),
        (Builtin::ListMap, [Value::List(items), Value::Closure(f)]) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items.iter() {
                out.push(callback(f, vec![item.clone()])?);
            }
            Ok(Value::List(Rc::new(out)))
        }
        (Builtin::ListFilter, [Value::List(items), Value::Closure(f)]) => {
            let mut out = Vec::new();
            for item in items.iter() {
                match callback(f, vec![item.clone()])? {
                    Value::Bool(true) => out.push(item.clone()),
                    Value::Bool(false) => {}
                    other => {
                        return Err(internal(
                            format!("`filter` 的回调没有返回 Bool：{other:?}"),
                            span,
                        ))
                    }
                }
            }
            Ok(Value::List(Rc::new(out)))
        }
        (Builtin::ListFold, [Value::List(items), init, Value::Closure(f)]) => {
            let mut acc = init.clone();
            for item in items.iter() {
                acc = callback(f, vec![acc, item.clone()])?;
            }
            Ok(acc)
        }
        (Builtin::OptionOr, [Value::Variant(v), fallback]) if v.ctor == builtin_ctor::NONE.0 => {
            Ok(fallback.clone())
        }
        (Builtin::OptionOr, [Value::Variant(v), _]) if v.ctor == builtin_ctor::SOME.0 => {
            Ok(v.payload.clone().unwrap_or(Value::Unit))
        }
        (Builtin::ResultOr, [Value::Variant(v), fallback]) if v.ctor == builtin_ctor::ERR.0 => {
            Ok(fallback.clone())
        }
        (Builtin::ResultOr, [Value::Variant(v), _]) if v.ctor == builtin_ctor::OK.0 => {
            Ok(v.payload.clone().unwrap_or(Value::Unit))
        }
        (Builtin::OptionOkOr, [Value::Variant(v), err]) => {
            if v.ctor == builtin_ctor::NONE.0 {
                Ok(Value::variant(
                    builtin_ctor::ERR.0,
                    "Err",
                    Some(err.clone()),
                ))
            } else if v.ctor == builtin_ctor::SOME.0 {
                Ok(ok(v.payload.clone().unwrap_or(Value::Unit)))
            } else {
                Err(internal("`ok_or` 的接收者不是 Option", span))
            }
        }
        (Builtin::ResultMapErr, [Value::Variant(v), Value::Closure(f)]) => {
            if v.ctor == builtin_ctor::ERR.0 {
                let payload = v.payload.clone().unwrap_or(Value::Unit);
                let mapped = callback(f, vec![payload])?;
                Ok(Value::variant(builtin_ctor::ERR.0, "Err", Some(mapped)))
            } else if v.ctor == builtin_ctor::OK.0 {
                Ok(Value::Variant(v.clone()))
            } else {
                Err(internal("`map_err` 的接收者不是 Result", span))
            }
        }
        (Builtin::IntDiv | Builtin::IntRem, [Value::Int(a), Value::Int(b)]) => {
            if b.is_zero() {
                let err = if op == Builtin::IntDiv {
                    int_err(builtin_ctor::DIV_BY_ZERO, "DivByZero")
                } else {
                    int_err(builtin_ctor::REM_BY_ZERO, "RemByZero")
                };
                return Ok(Value::variant(builtin_ctor::ERR.0, "Err", Some(err)));
            }
            let v = if op == Builtin::IntDiv { a / b } else { a % b };
            Ok(ok(Value::Int(v)))
        }
        (op, args) => Err(internal(
            format!("内建 `{op:?}` 的实参类型不对：{args:?}"),
            span,
        )),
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
#[cfg(test)]
pub fn run(program: &BytecodeProgram, entry: u32) -> Result<Value, RunError> {
    execute(program, entry, None, Vec::new())
}

/// 按入口签名注入运行时根能力；参数数量由 driver 校验，VM 再检查一次不变量。
pub fn run_with_args(
    program: &BytecodeProgram,
    entry: u32,
    args: Vec<Value>,
) -> Result<Value, RunError> {
    execute(program, entry, None, args)
}

#[cfg(test)]
fn run_counting(program: &BytecodeProgram, entry: u32) -> (Result<Value, RunError>, Vec<usize>) {
    let mut counts = vec![0; program.functions.len()];
    let result = execute(program, entry, Some(&mut counts), Vec::new());
    (result, counts)
}

const CALLBACK_ENTRY: u32 = u32::MAX;
// 每次回调都会递归进入 `execute_inner`；在普通 8 MiB 主线程上，256 层已可能耗尽
// Rust 原生栈。保留 100 层正常递归的余量，同时在原生栈溢出前返回 Runtime。
const MAX_CALLBACK_NESTING: usize = 128;

fn execute(
    program: &BytecodeProgram,
    entry: u32,
    eval_counts: Option<&mut [usize]>,
    entry_args: Vec<Value>,
) -> Result<Value, RunError> {
    let mut top_values = vec![TopValueState::Unevaluated; program.functions.len()];
    execute_inner(
        program,
        entry,
        eval_counts,
        0,
        0,
        &mut top_values,
        None,
        entry_args,
    )
}

#[allow(clippy::too_many_arguments)]
fn execute_inner(
    program: &BytecodeProgram,
    entry: u32,
    mut eval_counts: Option<&mut [usize]>,
    depth_base: usize,
    callback_depth: usize,
    top_values: &mut [TopValueState],
    trampoline: Option<&Chunk>,
    entry_args: Vec<Value>,
) -> Result<Value, RunError> {
    let functions = &program.functions;
    let chunk = if entry == CALLBACK_ENTRY {
        trampoline.ok_or_else(|| internal("回调缺少 trampoline", None))?
    } else {
        functions
            .get(entry as usize)
            .ok_or_else(|| internal("入口函数索引越界", None))?
    };
    if entry_args.len() != chunk.params as usize {
        return Err(internal(
            format!(
                "入口 `{}` 需要 {} 个运行时实参，得到 {}",
                chunk.name,
                chunk.params,
                entry_args.len()
            ),
            None,
        ));
    }
    let mut stack: Vec<Value> = vec![Value::Unit; chunk.n_locals as usize];
    for (slot, value) in stack.iter_mut().zip(entry_args) {
        *slot = value;
    }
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
        let chunk: &Chunk = if frame.func == CALLBACK_ENTRY as usize {
            trampoline.ok_or_else(|| internal("回调帧缺少 trampoline", None))?
        } else {
            functions
                .get(frame.func)
                .ok_or_else(|| internal("函数索引越界", None))?
        };
        let (instr, span) = match chunk.code.get(frame.pc) {
            Some(instr) => (*instr, chunk.spans.get(frame.pc).copied()),
            None => return Err(internal("pc 越界", None)),
        };
        frame.pc += 1;
        let memoize = frame.memoize;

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
            Instr::MakeCell => {
                let value = stack
                    .pop()
                    .ok_or_else(|| internal("创建 cell 时栈下溢", span))?;
                stack.push(Value::Cell(Rc::new(RefCell::new(value))));
            }
            Instr::LoadCell(slot) => {
                let at = frame.base + slot as usize;
                let cell = stack
                    .get(at)
                    .cloned()
                    .ok_or_else(|| internal("局部变量槽越界", span))?;
                let Value::Cell(cell) = cell else {
                    return Err(internal("LoadCell 的槽位不是 var cell", span));
                };
                let value = cell
                    .try_borrow()
                    .map_err(|_| internal("读取 var cell 时已有写借用", span))?
                    .clone();
                stack.push(value);
            }
            Instr::StoreCell(slot) => {
                let at = frame.base + slot as usize;
                let value = stack
                    .pop()
                    .ok_or_else(|| internal("写 cell 时栈下溢", span))?;
                let cell = stack
                    .get(at)
                    .cloned()
                    .ok_or_else(|| internal("局部变量槽越界", span))?;
                let Value::Cell(cell) = cell else {
                    return Err(internal("StoreCell 的槽位不是 var cell", span));
                };
                *cell
                    .try_borrow_mut()
                    .map_err(|_| internal("写入 var cell 时已有借用", span))? = value;
            }
            Instr::Add
            | Instr::Sub
            | Instr::Mul
            | Instr::Eq
            | Instr::Ne
            | Instr::Lt
            | Instr::Gt
            | Instr::Le
            | Instr::Ge
            | Instr::Concat => {
                let rhs = stack
                    .pop()
                    .ok_or_else(|| internal("二元运算缺少右操作数", span))?;
                let lhs = stack
                    .pop()
                    .ok_or_else(|| internal("二元运算缺少左操作数", span))?;
                let value = binary(instr, lhs, rhs).map_err(|m| internal(m, span))?;
                stack.push(value);
            }
            Instr::MakeTuple(n) | Instr::MakeList(n) => {
                let elems = pop_n(&mut stack, n, span)?;
                let value = if matches!(instr, Instr::MakeTuple(_)) {
                    Value::Tuple(Rc::new(elems))
                } else {
                    Value::List(Rc::new(elems))
                };
                stack.push(value);
            }
            Instr::MakeRecord(n) => {
                // 栈布局：[字段名, 值, 字段名, 值, …]，先压的在下；lower 已按字段名排序。
                let items = pop_n(&mut stack, n.saturating_mul(2), span)?;
                let mut fields = Vec::with_capacity(n as usize);
                let mut iter = items.into_iter();
                while let Some(name) = iter.next() {
                    let value = iter
                        .next()
                        .ok_or_else(|| internal("记录构造缺少字段值", span))?;
                    let Value::Str(name) = name else {
                        return Err(internal(format!("记录字段名不是 String：{name:?}"), span));
                    };
                    fields.push((name.to_string(), value));
                }
                // 字段顺序是结构相等的一部分：排序是 VM 不变量，不信任字节码。
                fields.sort_by(|a, b| a.0.cmp(&b.0));
                stack.push(Value::Record(Rc::new(fields)));
            }
            Instr::UpdateRecord(n) => {
                let items = pop_n(&mut stack, n.saturating_mul(2).saturating_add(1), span)?;
                let mut iter = items.into_iter();
                let record = iter.next().ok_or_else(|| internal("with 缺少记录", span))?;
                let Value::Record(fields) = record else {
                    return Err(internal("with 的接收者不是记录", span));
                };
                let mut updated = (*fields).clone();
                for _ in 0..n {
                    let name = iter
                        .next()
                        .ok_or_else(|| internal("with 缺少字段名", span))?;
                    let Value::Str(name) = name else {
                        return Err(internal("with 的字段名不是 String", span));
                    };
                    let value = iter
                        .next()
                        .ok_or_else(|| internal("with 缺少字段值", span))?;
                    let Some((_, slot)) = updated.iter_mut().find(|(n, _)| n == name.as_ref())
                    else {
                        return Err(internal("with 更新了不存在的字段", span));
                    };
                    *slot = value;
                }
                updated.sort_by(|a, b| a.0.cmp(&b.0));
                stack.push(Value::Record(Rc::new(updated)));
            }
            Instr::GetField(idx) => {
                let name = chunk
                    .constants
                    .get(idx as usize)
                    .ok_or_else(|| internal("字段名常量索引越界", span))?;
                let Value::Str(name) = name else {
                    return Err(internal("字段名常量不是 String", span));
                };
                let record = stack
                    .pop()
                    .ok_or_else(|| internal("字段访问缺少记录值", span))?;
                let Value::Record(fields) = record else {
                    return Err(internal(format!("字段访问需要记录，得到 {record:?}"), span));
                };
                match fields.iter().find(|(n, _)| n == name.as_ref()) {
                    Some((_, value)) => stack.push(value.clone()),
                    None => {
                        return Err(internal(
                            format!("记录没有字段 `{name}`：检查器应已在代码生成前拒绝"),
                            span,
                        ))
                    }
                }
            }
            Instr::MakeStr(n) => {
                let parts = pop_n(&mut stack, n, span)?;
                let mut out = String::new();
                for part in &parts {
                    if part.contains_closure() || part.contains_capability() {
                        return Err(internal(
                            "函数值或能力不能插值：类型检查应已在代码生成前拒绝",
                            span,
                        ));
                    }
                    out.push_str(&part.to_string());
                }
                stack.push(Value::Str(Rc::from(out.as_str())));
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
            Instr::Pop => {
                stack.pop().ok_or_else(|| internal("丢弃时栈为空", span))?;
            }
            Instr::Div | Instr::Rem => {
                let rhs = stack
                    .pop()
                    .ok_or_else(|| internal("二元运算缺少右操作数", span))?;
                let lhs = stack
                    .pop()
                    .ok_or_else(|| internal("二元运算缺少左操作数", span))?;
                let (Value::Int(a), Value::Int(b)) = (lhs, rhs) else {
                    return Err(internal(format!("{instr:?} 的操作数不是 Int"), span));
                };
                if b.is_zero() {
                    let what = if matches!(instr, Instr::Div) {
                        "`/` 的除数"
                    } else {
                        "`%`（取余 / 求模）的除数"
                    };
                    return Err(panic(format!("中止：{what}为 0"), span));
                }
                let value = if matches!(instr, Instr::Div) {
                    a / b
                } else {
                    a % b
                };
                stack.push(Value::Int(value));
            }
            Instr::Index => {
                let idx = stack.pop().ok_or_else(|| internal("索引缺少下标", span))?;
                let obj = stack.pop().ok_or_else(|| internal("索引缺少容器", span))?;
                let Value::Int(i) = idx else {
                    return Err(internal(format!("下标不是 Int：{idx:?}"), span));
                };
                stack.push(index_value(obj, &i, span)?);
            }
            Instr::Slice { inclusive } => {
                let end = stack
                    .pop()
                    .ok_or_else(|| internal("切片缺少结束端点", span))?;
                let start = stack
                    .pop()
                    .ok_or_else(|| internal("切片缺少开始端点", span))?;
                let obj = stack.pop().ok_or_else(|| internal("切片缺少容器", span))?;
                let bound = |v: &Value, what: &str| -> Result<Option<BigInt>, RunError> {
                    match v {
                        Value::Unit => Ok(None),
                        Value::Int(i) => Ok(Some(i.clone())),
                        other => Err(internal(
                            format!("切片的{what}端点不是 Int：{other:?}"),
                            span,
                        )),
                    }
                };
                let start = bound(&start, "开始")?;
                let end = bound(&end, "结束")?;
                let value = slice_value(obj, start.as_ref(), end.as_ref(), inclusive)
                    .map_err(|m| internal(m, span))?;
                stack.push(value);
            }
            Instr::Assert => match stack.pop() {
                Some(Value::Bool(true)) => {}
                Some(Value::Bool(false)) => {
                    return Err(panic("中止：assert 失败（断言为 False）", span))
                }
                other => return Err(internal(format!("assert 需要 Bool，得到 {other:?}"), span)),
            },
            Instr::Abort => match stack.pop() {
                Some(Value::Str(message)) => return Err(panic(format!("中止：{message}"), span)),
                other => {
                    return Err(internal(
                        format!("abort 的消息不是 String：{other:?}"),
                        span,
                    ))
                }
            },
            Instr::MakeVariant {
                ctor,
                name,
                payload,
            } => {
                let name = chunk
                    .constants
                    .get(name as usize)
                    .ok_or_else(|| internal("构造器名字常量索引越界", span))?;
                let Value::Str(name) = name else {
                    return Err(internal("构造器名字常量不是 String", span));
                };
                let payload = if payload {
                    Some(
                        stack
                            .pop()
                            .ok_or_else(|| internal("构造和类型值缺少载荷", span))?,
                    )
                } else {
                    None
                };
                stack.push(Value::variant(ctor, name, payload));
            }
            Instr::TestCtor(ctor) => {
                let value = stack
                    .pop()
                    .ok_or_else(|| internal("标签测试缺少值", span))?;
                let Value::Variant(v) = &value else {
                    return Err(internal(
                        format!("标签测试需要和类型值，得到 {value:?}（检查器应已拒绝）"),
                        span,
                    ));
                };
                stack.push(Value::Bool(v.ctor == ctor));
            }
            Instr::GetPayload => {
                let value = stack.pop().ok_or_else(|| internal("取载荷缺少值", span))?;
                let Value::Variant(v) = value else {
                    return Err(internal(
                        format!("取载荷需要和类型值，得到 {value:?}（检查器应已拒绝）"),
                        span,
                    ));
                };
                stack.push(v.payload.clone().unwrap_or(Value::Unit));
            }
            Instr::TupleAt(i) => {
                let value = stack
                    .pop()
                    .ok_or_else(|| internal("元组取元素缺少值", span))?;
                let Value::Tuple(elems) = value else {
                    return Err(internal(
                        format!("元组取元素需要元组，得到 {value:?}（检查器应已拒绝）"),
                        span,
                    ));
                };
                match elems.get(i as usize) {
                    Some(v) => stack.push(v.clone()),
                    None => return Err(internal("元组元素下标越界（检查器应已拒绝）", span)),
                }
            }
            Instr::EarlyReturn => {
                // `<-`：None / Err 原样作为当前帧的返回值；其余压入载荷。
                let value = stack
                    .pop()
                    .ok_or_else(|| internal("<- 缺少右边的值", span))?;
                let Value::Variant(v) = &value else {
                    return Err(internal(
                        format!("<- 需要 Option / Result 值，得到 {value:?}（检查器应已拒绝）"),
                        span,
                    ));
                };
                if v.ctor == builtin_ctor::NONE.0 || v.ctor == builtin_ctor::ERR.0 {
                    if memoize {
                        return Err(internal("值 thunk 里不应出现 `<-` 指令", span));
                    }
                    if let Some(done) =
                        return_from_frame(&mut frames, &mut stack, top_values, value, span)?
                    {
                        return Ok(done);
                    }
                } else {
                    stack.push(v.payload.clone().unwrap_or(Value::Unit));
                }
            }
            Instr::Builtin { op, argc } => {
                if matches!(op, Builtin::Abort | Builtin::Assert) {
                    return Err(internal(
                        format!("`{op:?}` 应 lowered 为专门指令，不是 Builtin"),
                        span,
                    ));
                }
                let args = pop_n(&mut stack, argc, span)?;
                let current_depth = depth_base.saturating_add(frames.len());
                let value = builtin(
                    program,
                    op,
                    args,
                    span,
                    current_depth,
                    callback_depth,
                    top_values,
                    eval_counts.as_deref_mut(),
                )?;
                stack.push(value);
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
                if depth_base.saturating_add(frames.len()) >= MAX_CALL_DEPTH {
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
                if depth_base.saturating_add(frames.len()) >= MAX_CALL_DEPTH {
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
                if depth_base.saturating_add(frames.len()) >= MAX_CALL_DEPTH {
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
                if let Some(done) =
                    return_from_frame(&mut frames, &mut stack, top_values, value, span)?
                {
                    return Ok(done);
                }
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
    pop_n(stack, argc, span)
}

/// 弹出栈顶 `n` 个值（保持顺序）。
fn pop_n(stack: &mut Vec<Value>, n: u32, span: Option<Span>) -> Result<Vec<Value>, RunError> {
    let n = n as usize;
    if stack.len() < n {
        return Err(internal("栈上的值数量不足", span));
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
    // 函数值不可比较：类型检查拒绝（E4001），容器里的闭包也不能偷偷按指针比较；
    // 走到这里只能是编译器 bug。
    if matches!(op, Eq | Ne)
        && (lhs.contains_closure()
            || rhs.contains_closure()
            || lhs.contains_capability()
            || rhs.contains_capability())
    {
        return Err("函数值或能力（含容器里的值）不能比较相等".to_string());
    }
    Ok(match (op, lhs, rhs) {
        (Add, Int(a), Int(b)) => Int(a + b),
        (Sub, Int(a), Int(b)) => Int(a - b),
        (Mul, Int(a), Int(b)) => Int(a * b),
        // 持久化连接：原值不动，结果总是新值。
        (Concat, Str(a), Str(b)) => {
            let mut out = String::with_capacity(a.len() + b.len());
            out.push_str(&a);
            out.push_str(&b);
            Str(Rc::from(out.as_str()))
        }
        (Concat, List(a), List(b)) => {
            let mut out = Vec::with_capacity(a.len() + b.len());
            out.extend(a.iter().cloned());
            out.extend(b.iter().cloned());
            List(Rc::new(out))
        }
        (Eq, a, b) => Bool(a == b),
        (Ne, a, b) => Bool(a != b),
        (Lt, Int(a), Int(b)) => Bool(a < b),
        (Lt, Str(a), Str(b)) => Bool(a < b),
        (Lt, Char(a), Char(b)) => Bool(a < b),
        (Gt, Int(a), Int(b)) => Bool(a > b),
        (Gt, Str(a), Str(b)) => Bool(a > b),
        (Gt, Char(a), Char(b)) => Bool(a > b),
        (Le, Int(a), Int(b)) => Bool(a <= b),
        (Le, Str(a), Str(b)) => Bool(a <= b),
        (Le, Char(a), Char(b)) => Bool(a <= b),
        (Ge, Int(a), Int(b)) => Bool(a >= b),
        (Ge, Str(a), Str(b)) => Bool(a >= b),
        (Ge, Char(a), Char(b)) => Bool(a >= b),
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
    fn builtin_callbacks_share_top_level_memoization() {
        let src = "answer: Int = 40 + 2\nmain: () -> [Int] = [0, 1].map((x): answer)\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        let (result, counts) = run_counting(&bytecode, entry);
        assert_eq!(
            result.unwrap(),
            Value::List(Rc::new(vec![int(42), int(42)]))
        );
        assert_eq!(counts[0], 1, "回调之间也应共享顶层缓存：{counts:?}");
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
    fn tco_with_data_beyond_depth_limit_and_data_thunk_caches_once() {
        // M3b 组合覆盖 1：每帧都构造新 record（含 tuple 与 list 字段）的尾递归，深度
        // 1_000_000 远超 MAX_CALL_DEPTH(100_000) 仍正常完成并返回最后一帧的数据 ——
        // 尾调用复用帧，`stack.truncate(base)` 之后新数据值照常传递；若是普通调用
        //（push 帧），到 100_000 层就会提前失败（见下面的对照）。
        let src = "step: (n: Int, acc: {k: Int, t: (Int, String), xs: [Int]}) -> {k: Int, t: (Int, String), xs: [Int]} =\n    if n == 0:\n        acc\n    else:\n        k1: Int = acc.k + 1\n        step(n - 1, {k: k1, t: (k1, \"go\"), xs: [k1]})\nmain: () -> {k: Int, t: (Int, String), xs: [Int]} = step(1000000, {k: 0, t: (0, \"go\"), xs: [0]})\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        let expected = Value::Record(Rc::new(vec![
            ("k".into(), int(1_000_000)),
            (
                "t".into(),
                Value::Tuple(Rc::new(vec![int(1_000_000), Value::Str("go".into())])),
            ),
            ("xs".into(), Value::List(Rc::new(vec![int(1_000_000)]))),
        ]));
        assert_eq!(run(&bytecode, entry).unwrap(), expected);

        // 对照：同样的每帧建新 record，但调用不在尾位置 —— 帧不复用，超过
        // MAX_CALL_DEPTH 报 Runtime（而非 Internal），反衬上面跑完只能靠帧复用。
        let src = "rise: (n: Int, acc: {k: Int, xs: [Int]}) -> Int = 1 + rise(n - 1, {k: acc.k + 1, xs: [acc.k + 1]})\nmain: () -> Int = rise(1000000, {k: 0, xs: [0]})\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        match run(&bytecode, entry) {
            Err(RunError::Runtime { message, .. }) => {
                assert!(message.contains("调用深度"), "{message}");
            }
            other => panic!("expected runtime depth error, got {other:?}"),
        }

        // M3b 组合覆盖 2：含 list / record 的顶层值在多次引用、函数实参、闭包实参、
        // 闭包体引用里都只求值一次（run_counting 计数），且缓存值的结构不变。
        let src = "data: {xs: [Int], p: {a: Int, tag: String}} = {xs: [1, 2] ++ [3], p: {a: 40, tag: \"k\"}}\nread: (r: {xs: [Int], p: {a: Int, tag: String}}) -> Int = r.p.a + r.p.a\nmain: () -> {xs: [Int], p: {a: Int, tag: String}} =\n    direct: Int = data.p.a\n    viaFunc: Int = read(data)\n    viaClosure: Int =\n        f: ({xs: [Int], p: {a: Int, tag: String}}) -> Int = (r): r.p.a\n        g: (Int) -> Int = (x): x + data.p.a\n        f(data) + g(0)\n    gate: Bool = (direct + viaFunc + viaClosure) == 200 && data.xs == [1, 2, 3] && data.p.tag == \"k\"\n    if gate: data else: {xs: [0], p: {a: 0, tag: \"no\"}}\n";
        let (bytecode, entry) = driver::compile_source(src).unwrap();
        let (result, counts) = run_counting(&bytecode, entry);
        let expected = Value::Record(Rc::new(vec![
            (
                "p".into(),
                Value::Record(Rc::new(vec![
                    ("a".into(), int(40)),
                    ("tag".into(), Value::Str("k".into())),
                ])),
            ),
            (
                "xs".into(),
                Value::List(Rc::new(vec![int(1), int(2), int(3)])),
            ),
        ]));
        assert_eq!(result.unwrap(), expected, "缓存值结构不变");
        let data_idx = bytecode
            .functions
            .iter()
            .position(|c| c.name == "data")
            .expect("data 的 thunk chunk");
        assert_eq!(counts[data_idx], 1, "多次引用后 data 只求值一次");
        assert_eq!(
            counts.iter().sum::<usize>(),
            1,
            "缓存生效：整次运行只发生一次 thunk 求值"
        );
        let main_idx = bytecode
            .functions
            .iter()
            .position(|c| c.name == "main")
            .expect("main chunk");
        assert_eq!(counts[main_idx], 0, "main 是普通函数，不是值 thunk");
    }

    #[test]
    fn tuples_lists_and_records_end_to_end() {
        // 字面量、字段访问、结构相等、作为参数与返回值
        let src = "origin: {x: Int, y: Int} = {x: 0, y: 0}\npair: (Int, String) = (42, \"answer\")\nshift: (p: {x: Int, y: Int}) -> {x: Int, y: Int} = {x: p.x + 1, y: p.y + 1}\nnorm2: (p: {x: Int, y: Int}) -> Int = p.x * p.x + p.y * p.y\nmain: () -> Int = norm2(shift(origin)) + (if pair == (42, \"answer\"): 40 else: 0)\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
        // 记录字段顺序无关：字面量顺序不同也结构相等
        assert_eq!(
            driver::run_source("main: () -> Bool = {y: 2, x: 1} == {x: 1, y: 2}\n").unwrap(),
            Value::Bool(true)
        );
        // 嵌套记录与嵌套 list
        let src = "main: () -> Bool =\n    a: {p: {x: Int, y: Int}, xs: [Int]} = {p: {x: 1, y: 2}, xs: [3, 4]}\n    b: {p: {x: Int, y: Int}, xs: [Int]} = {xs: [3, 4], p: {y: 2, x: 1}}\n    a == b && a.p.y == 2 && [[1], []] == [[1], []] && [[1]] != [[2]]\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        // 空 list 的比较与拼接
        let src = "main: () -> Bool =\n    xs: [Int] = []\n    ys: [Int] = [1]\n    xs == [] && [] ++ ys == [1] && ys ++ [] == [1] && xs ++ xs == []\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        // main 返回数据的显示（开发期工具行为，与插值一致）
        assert_eq!(
            driver::run_source("main: () -> [String] = [\"a\", \"b\"]\n")
                .unwrap()
                .to_string(),
            "[\"a\", \"b\"]"
        );
        assert_eq!(
            driver::run_source("main: () -> (Int, Char) = (1, '中')\n")
                .unwrap()
                .to_string(),
            "(1, '中')"
        );
    }

    #[test]
    fn list_concat_is_persistent() {
        // ++ 返回新 list，原值不动（core.eko 持久化语义；初期复制实现）
        let src = "main: () -> Bool =\n    xs: [Int] = [1, 2]\n    ys: [Int] = xs ++ [3]\n    zs: [Int] = [0] ++ xs\n    xs == [1, 2] && ys == [1, 2, 3] && zs == [0, 1, 2] && ys ++ [4] == [1, 2, 3, 4]\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        // 尾递归 append：core.eko 的 build；从 n 往下 append，结果是降序
        let src = "build: (n: Int, acc: [Int]) -> [Int] = if n == 0: acc else: build(n - 1, acc ++ [n])\nmain: () -> Bool = build(5, []) == [5, 4, 3, 2, 1]\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        // String ++
        assert_eq!(
            driver::run_source("main: () -> String = \"eko\" ++ \"-\" ++ \"lang\"\n").unwrap(),
            Value::Str("eko-lang".into())
        );
    }

    #[test]
    fn chars_compare_by_code_point() {
        let src = "main: () -> Bool = '0' < '9' && '9' < 'A' && 'A' < 'Z' && 'Z' < 'a' && 'a' < 'z' && 'z' < '中' && 'a' == 'a' && 'a' != 'b'\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        // 转义字符与 Unicode 转义
        let src =
            "main: () -> Bool = '\\u{4e2d}' == '中' && '\\n' != ' ' && '\\u{10FFFF}' > '中'\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
    }

    #[test]
    fn interpolation_evaluates_expressions() {
        // Int / Bool / String / Char / Unit 与数据值的显示
        let src = "main: () -> String =\n    n: Int = 42\n    b: Bool = n > 40\n    c: Char = '中'\n    xs: [Int] = [1, 2]\n    p: {x: Int, y: String} = {y: \"why\", x: 7}\n    t: (Int, Char) = (n, c)\n    u: () = ()\n    \"n={n} b={b} c={c} xs={xs} p={p} t={t} u={u} expr={n + 1}\"\n";
        assert_eq!(
            driver::run_source(src).unwrap(),
            Value::Str(
                "n=42 b=True c=中 xs=[1, 2] p={x: 7, y: \"why\"} t=(42, '中') u=() expr=43".into()
            )
        );
        // 插值里调用函数与闭包
        let src = "double: (x: Int) -> Int = x * 2\nmake_adder: (n: Int) -> (Int) -> Int = (x): x + n\nmain: () -> String =\n    add2: (Int) -> Int = make_adder(2)\n    \"{double(21)} {add2(40)} {make_adder(1)(2)}\"\n";
        assert_eq!(
            driver::run_source(src).unwrap(),
            Value::Str("42 42 3".into())
        );
        // 嵌套插值（插值以标识符开始，内层字符串再插值）
        let src = "show: (s: String) -> String = s\nmain: () -> String =\n    x: Int = 2\n    \"a {show(\"b {x}\")} c\"\n";
        assert_eq!(
            driver::run_source(src).unwrap(),
            Value::Str("a b 2 c".into())
        );
        // 无插值的字符串仍是常量
        assert_eq!(
            driver::run_source("main: () -> String = \"plain\"\n").unwrap(),
            Value::Str("plain".into())
        );
    }

    #[test]
    fn data_flows_through_closures_and_tail_calls() {
        // 数据被闭包捕获：记录与 list 作为捕获值
        let src = "offsets: (base: {x: Int, y: Int}) -> ({x: Int, y: Int}) -> {x: Int, y: Int} =\n    (p): {x: p.x + base.x, y: p.y + base.y}\nmain: () -> Int =\n    base: {x: Int, y: Int} = {x: 40, y: 2}\n    add: ({x: Int, y: Int}) -> {x: Int, y: Int} = offsets(base)\n    moved: {x: Int, y: Int} = add({x: 0, y: 0})\n    moved.x + moved.y\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
        // 数据跨函数与尾调用传递：尾递归构造 list，累加器是 record。
        //（++ 是复制实现，逐元素追加是 O(n²)，这里用能覆盖语义的小规模。）
        let src = "build: (n: Int, acc: [Int]) -> [Int] = if n == 0: acc else: build(n - 1, acc ++ [n])\nstep: (n: Int, acc: {sum: Int, xs: [Int]}) -> {sum: Int, xs: [Int]} =\n    if n == 0: acc else: step(n - 1, {sum: acc.sum + n, xs: acc.xs ++ [n]})\nmain: () -> Int =\n    r: {sum: Int, xs: [Int]} = step(1000, {sum: 0, xs: []})\n    if build(3, []) == [3, 2, 1] && r.xs == build(1000, []): r.sum else: 0 - 1\n";
        assert_eq!(driver::run_source(src).unwrap(), int(500500));
        // 闭包返回数据、数据再被闭包捕获（嵌套闭包经外层传捕获）
        let src = "make: (xs: [Int]) -> (Int) -> [Int] =\n    (n): xs ++ [n]\nmain: () -> Bool =\n    f: (Int) -> [Int] = make([1])\n    f(2) == [1, 2] && f(3) == [1, 3]\n";
        assert_eq!(driver::run_source(src).unwrap(), Value::Bool(true));
        // 记录字段里的闭包被调用，闭包捕获记录：80 - 41 + 3 = 42
        let src = "adder: (n: Int) -> {add: (Int) -> Int, base: Int} =\n    {add: (x): x + n, base: n}\nmain: () -> Int =\n    r: {add: (Int) -> Int, base: Int} = adder(40)\n    r.add(r.base) - r.add(1) + 3\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
        // 数据在 if 分支与块之间流动（tuple 索引是 M4，这里用记录字段）
        let src = "main: () -> Int =\n    xs: [Int] = if True: [1, 2] else: []\n    t: {first: Int, rest: [Int]} = {first: 1, rest: xs ++ [3]}\n    if t.rest == [1, 2, 3]: t.first + 41 else: 0\n";
        assert_eq!(driver::run_source(src).unwrap(), int(42));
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
        // 容器里的闭包也不能偷偷按指针比较：list([closure]) == list([closure]) 是内部错误
        let container_eq = chunk(
            vec![
                Instr::MakeClosure {
                    target: 0,
                    n_captures: 0,
                },
                Instr::MakeList(1),
                Instr::MakeClosure {
                    target: 0,
                    n_captures: 0,
                },
                Instr::MakeList(1),
                Instr::Eq,
                Instr::Return,
            ],
            vec![],
        );
        assert!(matches!(
            run(&container_eq, 0),
            Err(RunError::Internal { .. })
        ));
        // 函数值插值：类型检查应已拒绝
        let closure_interp = chunk(
            vec![
                Instr::MakeClosure {
                    target: 0,
                    n_captures: 0,
                },
                Instr::MakeStr(1),
                Instr::Return,
            ],
            vec![],
        );
        assert!(matches!(
            run(&closure_interp, 0),
            Err(RunError::Internal { .. })
        ));
        // 字段访问作用在非记录值上
        let bad_field = chunk(
            vec![Instr::Const(0), Instr::GetField(1), Instr::Return],
            vec![Value::Int(1.into()), Value::Str("x".into())],
        );
        assert!(matches!(run(&bad_field, 0), Err(RunError::Internal { .. })));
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
