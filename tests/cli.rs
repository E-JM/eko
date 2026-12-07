//! 端到端：通过真正的二进制跑 `eko check` / `eko run`。
//!
//! 覆盖 PLAN M0 / M2 的可观察行为：空文件、不存在文件、非法 UTF-8 有定义明确的行为；
//! `double(21)` 得到 42；任意精度；用户错误带位置、不打印 backtrace；未支持特性给明确诊断。

use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_eko");

fn eko(args: &[&str]) -> Output {
    Command::new(BIN)
        .args(args)
        .output()
        .expect("failed to run eko")
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn write_temp(name: &str, content: &[u8]) -> String {
    let path = std::env::temp_dir().join(format!("eko-cli-{}-{name}.eko", std::process::id()));
    std::fs::write(&path, content).unwrap();
    path.to_str().unwrap().to_string()
}

#[test]
fn run_double_example_prints_42() {
    let out = eko(&["run", "examples/mvp.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "42\n");
    assert_eq!(stderr(&out), "");
}

#[test]
fn run_big_int_example() {
    let out = eko(&["run", "examples/bignum.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "9223372036854775808\n");
}

#[test]
fn run_functions_example_exercises_closures_and_tco() {
    let out = eko(&["run", "examples/functions.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "1000000\n");
    assert_eq!(stderr(&out), "");
}

#[test]
fn run_data_example_exercises_structured_data_and_interpolation() {
    let out = eko(&["run", "examples/data.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(
        stdout(&out),
        "[5, 4, 3, 2, 1] ++ [6] = [5, 4, 3, 2, 1, 6]; {x: 0, y: 0} -> {x: 2, y: 2}; \
         norm2 = 0; pair = (42, \"answer\"); field order free = True; '中' < '文' = True\n"
    );
    assert_eq!(stderr(&out), "");
}

#[test]
fn data_diagnostics_are_precise_and_do_not_run() {
    // 记录缺失字段：E3001，不进入执行
    let path = write_temp("record-missing", b"main: () -> {x: Int, y: Int} = {x: 1}\n");
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("error[E3001]") && err.contains("缺少字段"),
        "{err}"
    );
    assert_eq!(stdout(&out), "");

    // 容器里的函数值不能比较相等：E4001，不按指针比较
    let path = write_temp(
        "container-closure-eq",
        b"f: (g: (Int) -> Int) -> Bool = [g] == [g]\nmain: () -> Int = 1\n",
    );
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("error[E4001]") && err.contains("函数"),
        "{err}"
    );
    assert_eq!(stdout(&out), "");

    // 空 list 推断位：E3007 带 help
    let path = write_temp("empty-list", b"main: () -> Int = [] == []\n");
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("error[E3007]") && err.contains("help"),
        "{err}"
    );
}

#[test]
fn check_accepts_examples_silently() {
    for file in [
        "examples/mvp.eko",
        "examples/bignum.eko",
        "examples/functions.eko",
        "examples/data.eko",
    ] {
        let out = eko(&["check", file]);
        assert_eq!(out.status.code(), Some(0), "{file}: {}", stderr(&out));
        assert_eq!(stdout(&out), "");
        assert_eq!(stderr(&out), "");
    }
}

#[test]
fn check_empty_file_is_ok() {
    let path = write_temp("empty", b"");
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
}

#[test]
fn missing_file_and_invalid_utf8_are_distinct_errors() {
    let out = eko(&["check", "examples/does-not-exist.eko"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr(&out).contains("error[E0001]: 文件不存在"),
        "{}",
        stderr(&out)
    );

    let path = write_temp("utf8", b"f: () -> Int = \"\xff\xfe\"\n");
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("error[E0002]"), "{}", stderr(&out));
}

#[test]
fn user_errors_have_spans_and_no_backtrace() {
    let path = write_temp(
        "bad",
        b"double: (x: Int) -> Int = x * 2\nmain: () -> Int = double(True)\n",
    );
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("error[E3001]"), "{err}");
    assert!(err.contains("--> ") && err.contains(":2:26"), "{err}");
    assert!(err.contains("^"), "{err}");
    assert!(
        !err.contains("panicked") && !err.contains("RUST_BACKTRACE"),
        "{err}"
    );
    assert_eq!(stdout(&out), "");

    // 有错误时 run 不执行
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
}

#[test]
fn run_without_main_or_with_non_capability_params_is_an_error() {
    let path = write_temp("nomain", b"f: () -> Int = 1\n");
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("error[E0003]"), "{}", stderr(&out));

    let path = write_temp("params", b"main: (x: Int) -> Int = x\n");
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr(&out).contains("入口参数必须是运行时根能力"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn inferred_lambda_in_mismatched_branches_has_a_clear_diagnostic() {
    let path = write_temp(
        "bare-lambda",
        b"main: () -> Int = if True: (x): x else: 1\n",
    );
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("error[E3005]"), "{err}");
    assert!(err.contains("这个分支是 `(?a) -> ?a`"), "{err}");
    assert!(err.contains("这个分支是 `Int`"), "{err}");
    assert!(!err.contains("panicked"), "{err}");
}

#[test]
fn closure_equality_is_rejected_not_compared_by_pointer() {
    let path = write_temp(
        "closure-eq",
        b"f: (g: (Int) -> Int) -> Bool = g == g\nmain: () -> Int = 1\n",
    );
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("error[E4001]"), "{err}");
    assert!(err.contains("相等"), "{err}");
    assert_eq!(stdout(&out), "");
}

#[test]
fn unsupported_features_are_reported_not_reinterpreted() {
    let path = write_temp(
        "div",
        b"f: (a: Int, b: Int) ~> Int = a / b\nmain: () -> Int = f(1, 0)\n",
    );
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    // M4 已支持 `/`，但纯调用方必须传播中止效应，不能静默执行
    assert!(
        err.contains("error[E3010]") && err.contains("中止"),
        "{err}"
    );
    assert_eq!(stdout(&out), "");

    // 函数值插值：显示语义设计未定，明确拒绝而不是打印指针或捕获
    let path = write_temp(
        "interp",
        b"main: () -> String =\n    f: (Int) -> Int = (x): x\n    \"{f}\"\n",
    );
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("error[E4001]") && err.contains("插值"),
        "{err}"
    );
}

#[test]
fn indirect_top_level_value_cycle_is_a_compile_time_error() {
    let path = write_temp(
        "value-cycle",
        b"a: Int = f()\nf: () -> Int = a\nmain: () -> Int = a\n",
    );
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("error[E2003]"), "{err}");
    assert!(err.contains("a → f → a"), "{err}");
    assert!(!err.contains("E5001"), "{err}");
    assert_eq!(stdout(&out), "");
}

#[test]
fn runtime_stack_overflow_is_a_clean_error() {
    // 非尾递归才受深度限制；`spin(n + 1)` 这种尾递归已被 TCO 复用帧，不会触发。
    let path = write_temp(
        "spin",
        b"spin: (n: Int) -> Int = 1 + spin(n + 1)\nmain: () -> Int = spin(0)\n",
    );
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(
        err.contains("error[E5001]") && err.contains("调用深度"),
        "{err}"
    );
    assert!(!err.contains("panicked"), "{err}");
}

#[test]
fn parenthesized_conditions_and_top_level_block_bindings_work() {
    let path = write_temp("if-paren", b"main: () -> Int = if (True): 1 else: 2\n");
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "1\n");

    let path = write_temp(
        "top-level-block",
        b"x: Int =\n    y: Int = 1\n    y + 1\nmain: () -> Int = x\n",
    );
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "2\n");
}

#[test]
fn crlf_diagnostics_are_user_errors_not_internal_panics() {
    let cases: &[&[u8]] = &[
        b"f: () -> Int = 1 +\r\n",
        b"f: () -> Int\r\n",
        b"main: () -> Int = if True\r\n    1\r\n",
    ];
    for (index, content) in cases.iter().enumerate() {
        let path = write_temp(&format!("crlf-{index}"), content);
        let out = eko(&["check", path.as_str()]);
        assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
        let err = stderr(&out);
        assert!(err.contains("error[E1007]"), "{err}");
        assert!(!err.contains("I0001") && !err.contains("panicked"), "{err}");
    }
}

#[test]
fn excessive_source_nesting_is_rejected_without_process_abort() {
    let deep_unary = format!("main: () -> Int = {}1\n", "-".repeat(10_000));
    let deep_lambda = format!("main: () -> Int = {}1\n", "(x): ".repeat(10_000));
    let long_binary = format!("main: () -> Int = {}\n", vec!["1"; 10_000].join(" + "));
    let mut deep_bindings = "main: () -> Int =\n".to_string();
    for i in 0..3_000 {
        deep_bindings.push_str(&"    ".repeat(i + 1));
        deep_bindings.push_str(&format!("x{i}: Int =\n"));
    }
    deep_bindings.push_str(&"    ".repeat(3_001));
    deep_bindings.push_str("1\n");

    // 每层插值再带一个长表达式：子 parser 不能通过重置深度预算绕过限制。
    let mut nested = "\"leaf\"".to_string();
    for _ in 0..20 {
        nested = format!("\"{{f({nested}, {})}}\"", vec!["1"; 150].join(" + "));
    }
    let deep_interpolation = format!("main: () -> String = {nested}\n");

    for (name, source) in [
        ("deep-unary", deep_unary),
        ("deep-lambda", deep_lambda),
        ("long-binary", long_binary),
        ("deep-bindings", deep_bindings),
        ("deep-interpolation", deep_interpolation),
    ] {
        let path = write_temp(name, source.as_bytes());
        let out = eko(&["check", path.as_str()]);
        assert_eq!(out.status.code(), Some(1), "{name}: {}", stderr(&out));
        let err = stderr(&out);
        assert!(err.contains("error[E1009]"), "{name}: missing E1009");
        assert!(
            !err.contains("stack overflow") && !err.contains("panicked") && !err.contains("I0001"),
            "{name}: compiler crash"
        );
    }
}

#[test]
fn debug_dumps() {
    let out = eko(&["dump-tokens", "examples/mvp.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(
        stdout(&out).contains("Ident(\"double\")"),
        "{}",
        stdout(&out)
    );

    let out = eko(&["dump-ast", "examples/mvp.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(stdout(&out).contains("Func("), "{}", stdout(&out));

    let out = eko(&["dump-bytecode", "examples/mvp.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(stdout(&out).contains("call fn"), "{}", stdout(&out));
}
