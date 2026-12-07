//! M7c 独立验收：局部 `var`、重新绑定与共享 cell 闭包。
//!
//! 可变的是局部 cell，list / record 等数据仍是持久化值；`var` 不泛化、赋值不上行。
//! reader 创建纯、调用 `!->`；writer 创建与调用都 `!->`；纯读取要显式复制快照。

use std::process::{Command, Output};
use std::sync::atomic::{AtomicU32, Ordering};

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

static SEQ: AtomicU32 = AtomicU32::new(0);

fn temp(name: &str, src: &str) -> String {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("eko-m7c-{}-{n}-{name}.eko", std::process::id()));
    std::fs::write(&path, src).unwrap();
    path.to_str().unwrap().to_string()
}

fn assert_runs(name: &str, src: &str, expected: &str) {
    let path = temp(name, src);
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), format!("{expected}\n"));
}

fn assert_error(name: &str, src: &str, code: &str, line: usize, keywords: &[&str]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(stdout(&out), "", "{err}");
    assert!(err.contains(&format!("[{code}]")), "{err}");
    assert!(err.contains(&format!("--> {path}:{line}:")), "{err}");
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }
    for marker in ["I0001", "panicked", "RUST_BACKTRACE"] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }

    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!stdout(&out).contains("== fn"));
}

#[test]
fn m7c_example_checks_and_runs() {
    let out = eko(&["check", "examples/m7c.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let out = eko(&["run", "examples/m7c.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "([1, 2], 3), 11, 0, 1, 2, 1\n");
}

#[test]
fn reassignment_keeps_persistent_snapshots_and_plus_eq_works() {
    assert_runs(
        "persistent-var",
        r#"main: () -> String =
    var xs := [1]
    snapshot := xs
    xs = xs ++ [2]
    var total := 0
    total += xs.sum()
    "{xs}, {snapshot}, {total}"
"#,
        "[1, 2], [1], 3",
    );
}

#[test]
fn assignments_in_branches_and_tail_calls_preserve_tco() {
    assert_runs(
        "var-tail-calls",
        r#"count_down: (n: Int, acc: Int) -> Int =
    var next := acc
    if n == 0:
        acc
    else:
        next = acc + 1
        count_down(n - 1, next)
main: () -> Int = count_down(1000000, 0)
"#,
        "1000000",
    );
}

#[test]
fn lambda_can_mutate_its_own_var_without_world_effect_or_sharing() {
    assert_runs(
        "lambda-own-var",
        r#"make: () -> () -> Int =
    ():
        var i := 0
        i += 1
        i
main: () -> String =
    f := make()
    "{f()}, {f()}"
"#,
        "1, 1",
    );
}

#[test]
fn inferred_var_is_monomorphic() {
    assert_error(
        "var-no-generalization",
        r#"bad: () -> String =
    var id := (x): x
    a := id(1)
    id("s")
main: () -> String = bad()
"#,
        "E3001",
        4,
        &["Int", "String"],
    );
}

#[test]
fn assignment_requires_mutable_binding() {
    assert_error(
        "assign-immutable",
        "bad: () -> Int =\n    x := 1\n    x = 2\n    x\nmain: () -> Int = bad()\n",
        "E3001",
        3,
        &["不可变", "var"],
    );
    assert_error(
        "plus-eq-immutable",
        "bad: () -> Int =\n    x := 1\n    x += 2\n    x\nmain: () -> Int = bad()\n",
        "E3001",
        3,
        &["不可变"],
    );
}

#[test]
fn assignment_is_invariant_but_initializer_can_upcast() {
    assert_error(
        "var-invariant",
        r#"Meters: type = Int
bad: () -> [Int] =
    var xs := [Meters 1]
    xs = xs ++ [2]
    xs
main: () -> [Int] = bad()
"#,
        "E3001",
        4,
        &["Meters", "Int"],
    );
    assert_runs(
        "var-annotated-upcast",
        r#"Meters: type = Int
good: () -> [Int] =
    var xs: [Int] = [Meters 1]
    xs = xs ++ [2]
    xs
main: () -> [Int] = good()
"#,
        "[1, 2]",
    );
}

#[test]
fn plus_eq_checks_target_and_rhs() {
    assert_error(
        "plus-eq-string",
        "bad: () -> String =\n    var s := \"x\"\n    s += 1\n    s\nmain: () -> String = bad()\n",
        "E3001",
        3,
        &["+=", "Int"],
    );
}

#[test]
fn var_capture_effects_follow_read_and_write_rules() {
    // NOTES.md 的 demo：reader 必须声明 !->，不能靠捕获前的旧值伪装成纯函数。
    assert_error(
        "notes-demo-capture",
        r#"demo: () -> Int =
    var i := 0
    f: () -> Int = (): i
    a := f()
    i = 1
    f() - a
main: () -> Int = demo()
"#,
        "E3010",
        3,
        &["var", "!->"],
    );
    assert_error(
        "writer-capture",
        r#"make_counter: () -> () -> Int =
    var i := 0
    ():
        i += 1
        i
main: () -> Int = 0
"#,
        "E3010",
        1,
        &["创建", "var"],
    );
    // reader 自身标对以后，调用它的外层同样必须带世界效应。
    assert_error(
        "reader-call-purity",
        r#"demo: () -> Int =
    var i := 0
    f: () !-> Int = (): i
    f()
main: () -> Int = demo()
"#,
        "E3010",
        1,
        &["世界", "!->"],
    );
}

#[test]
fn shared_cells_observe_later_writes_and_escape() {
    assert_runs(
        "shared-cell-demo",
        r#"make_reader: () -> () !-> Int =
    var i := 0
    (): i
make_counter: () !-> () !-> Int =
    var i := 0
    ():
        i += 1
        i
demo: () !-> Int =
    var i := 0
    f: () !-> Int = (): i
    a := f()
    i = 1
    f() - a
main: () !-> String =
    r := make_reader()
    c := make_counter()
    "{r()}, {c()}, {c()}, {demo()}"
"#,
        "0, 1, 2, 1",
    );
}

#[test]
fn nested_writers_and_hof_callbacks_keep_their_effects() {
    assert_runs(
        "nested-writer",
        r#"make: () -> () !-> () !-> Int =
    var i := 0
    (): ():
        i += 1
        i
apply_world: (f: () !-> ()) !-> () = f()
sum_each: (xs: [Int]) !-> Int =
    var s := 0
    writer: () !-> () = ():
        s += xs.sum()
        ()
    apply_world(writer)
    s
main: () !-> String =
    outer := make()
    counter := outer()
    "{counter()}, {counter()}, {sum_each([1, 2, 3])}"
"#,
        "1, 2, 6",
    );
}

#[test]
fn var_closure_cycles_are_allowed_and_terminate_normally() {
    // 初版 RC 明确容忍环泄漏；不额外禁止把捕获自身 cell 的闭包写回该 cell。
    assert_runs(
        "var-rc-cycle",
        r#"make_cycle: () -> Int =
    var f: () !-> Int = (): 0
    f = (): f()
    0
main: () -> Int = make_cycle()
"#,
        "0",
    );
}

#[test]
fn immutable_snapshot_is_the_supported_escape_path() {
    assert_runs(
        "snapshot",
        r#"frozen_total: (xs: [Int]) -> () -> Int =
    var total := 0
    total = xs.sum()
    result := total
    (): result
main: () -> Int = frozen_total([5, 6])()
"#,
        "11",
    );
}

#[test]
fn top_level_var_is_rejected_in_both_declaration_and_value_block() {
    assert_error("top-var", "var n: Int = 1\n", "E4001", 1, &["顶层", "var"]);
    assert_error(
        "top-value-block-var",
        "x: Int =\n    var n := 1\n    n\nmain: () -> Int = x\n",
        "E4001",
        2,
        &["顶层值", "var"],
    );
}

#[test]
fn assignment_is_a_statement_not_a_value_or_chain() {
    assert_error(
        "assignment-at-block-end",
        "bad: () -> Int =\n    var x := 1\n    x = 2\nmain: () -> Int = bad()\n",
        "E1008",
        3,
        &["表达式", "赋值"],
    );
    assert_error(
        "assignment-chain",
        "bad: () -> Int =\n    var x := 1\n    y := x = 2\n    y\nmain: () -> Int = bad()\n",
        "E1007",
        3,
        &["换行"],
    );
}

#[test]
fn undefined_assignment_has_a_name_diagnostic() {
    assert_error(
        "undefined-assignment",
        "bad: () -> Int =\n    x = 1\n    0\nmain: () -> Int = bad()\n",
        "E2002",
        2,
        &["赋值目标", "x"],
    );
}

#[test]
fn var_does_not_create_world_effect_or_a_capability_source() {
    assert_runs(
        "var-with-io",
        r#"main: (o: Out) !-> () =
    var text := "before"
    text = "after"
    o.println(text)
"#,
        "after",
    );
}
