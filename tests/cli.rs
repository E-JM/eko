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
fn check_accepts_examples_silently() {
    for file in ["examples/mvp.eko", "examples/bignum.eko"] {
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
fn run_without_main_or_with_params_is_an_error() {
    let path = write_temp("nomain", b"f: () -> Int = 1\n");
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("error[E0003]"), "{}", stderr(&out));

    let path = write_temp("params", b"main: (x: Int) -> Int = x\n");
    let out = eko(&["run", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("不能有参数"), "{}", stderr(&out));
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
    assert!(err.contains("error[E4001]"), "{err}");
    assert_eq!(stdout(&out), "");

    let path = write_temp("interp", b"main: () -> String = \"{x}\"\n");
    let out = eko(&["check", path.as_str()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(stderr(&out).contains("插值"), "{}", stderr(&out));
}

#[test]
fn runtime_stack_overflow_is_a_clean_error() {
    let path = write_temp(
        "spin",
        b"spin: (n: Int) -> Int = spin(n + 1)\nmain: () -> Int = spin(0)\n",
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
