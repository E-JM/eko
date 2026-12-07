//! M7b 独立验收（PLAN M7b）：固定效应与能力。
//!
//! `main` 的能力表 = 它声明的参数（按类型匹配根能力表）；`Out.println` 是内建的
//! `!->` 方法，UFCS 与 `Out.println(o, s)` 静态形式等价；持有能力不染色，创建闭包
//! 是 `->`、调用才碰世界；过宽声明是 warning（E3012），不阻止编译与运行。
//! 不透明类型无构造、无模式匹配、不可相等、不可插值；`?` 效应多态由 M7d 验收。

use std::io::Write;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};

const BIN: &str = env!("CARGO_BIN_EXE_eko");

fn eko(args: &[&str]) -> Output {
    Command::new(BIN)
        .args(args)
        .output()
        .expect("failed to run eko")
}

fn eko_with_input(args: &[&str], input: &[u8]) -> Output {
    let mut child = Command::new(BIN)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn eko");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input)
        .expect("failed to write stdin");
    child.wait_with_output().expect("failed to run eko")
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
    let path = std::env::temp_dir().join(format!("eko-m7b-{}-{n}-{name}.eko", std::process::id()));
    std::fs::write(&path, src).unwrap();
    path.to_str().unwrap().to_string()
}

fn temp_path(name: &str) -> String {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir()
        .join(format!("eko-m7b-{}-{n}-{name}", std::process::id()))
        .to_str()
        .unwrap()
        .to_string()
}

/// 正例：`eko run` 退出码 0、stdout 恰为 `expected` 加换行、stderr 为空
/// （stderr 为空同时锁住"恰好声明不过宽警告"）。
fn assert_runs(name: &str, src: &str, expected: &str) {
    let path = temp(name, src);
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), format!("{expected}\n"));
}

/// 静态类型错误：check/run/dump-bytecode 都在代码生成前以退出码 1 停止。
fn assert_type_error(name: &str, src: &str, line: usize, keywords: &[&str]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(stdout(&out), "", "{err}");
    assert!(err.contains("error[E3"), "{err}");
    assert!(err.contains(&format!("--> {path}:{line}:")), "{err}");
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }
    for marker in ["E4001", "I0001", "panicked", "RUST_BACKTRACE"] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }

    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!stdout(&out).contains("== fn"));
}

/// 入口错误（E0003）：`eko check` 不要求合法 main，错误在 `run` 选入口时报告。
fn assert_entry_error(name: &str, src: &str, keywords: &[&str]) {
    let path = temp(name, src);
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    let err = stderr(&out);
    assert!(err.contains("error[E0003]"), "{err}");
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }
    for marker in ["I0001", "panicked", "RUST_BACKTRACE"] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }
}

/// 过宽声明警告：check 退出码 0、stderr 含 `warning[E3012]` 且无 error；
/// 警告不阻止 `run`，程序照常运行并输出 `expected`。
fn assert_warns(name: &str, src: &str, expected: &str, keywords: &[&str]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    let err = stderr(&out);
    assert!(err.contains("warning[E3012]"), "{err}");
    assert!(!err.contains("error["), "{err}");
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }

    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), format!("{expected}\n"));
}

// ---------------------------------------------------------------------------
// 1. Out 根能力与 main 参数
// ---------------------------------------------------------------------------

#[test]
fn m7b_example_checks_and_runs() {
    let out = eko(&["check", "examples/m7b/main.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let out = eko(&["run", "examples/m7b/main.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "hello eko\nconfig is pure to hold\n");
}

#[test]
fn m7b_io_example_reads_a_path_and_uses_fs() {
    let path = temp_path("example-io.txt");
    std::fs::write(&path, "hello fs").unwrap();
    let out = eko_with_input(
        &["run", "examples/m7b/io.eko"],
        format!("{path}\n").as_bytes(),
    );
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "hello fs\n");
}

#[test]
fn main_takes_out_root_capability() {
    assert_runs(
        "main-out",
        "main: (o: Out) !-> () = o.println(\"hi\")\n",
        "hi",
    );
}

#[test]
fn println_ufcs_and_static_forms_are_equivalent() {
    assert_runs(
        "println-forms",
        r#"main: (o: Out) !-> () =
    o.println("ufcs")
    Out.println(o, "static")
"#,
        "ufcs\nstatic",
    );
}

#[test]
fn capability_passes_through_function_parameters() {
    assert_runs(
        "greet-passthrough",
        r#"greet: (o: Out, name: String) !-> () = o.println("hi {name}")
main: (o: Out) !-> () = greet(o, "eko")
"#,
        "hi eko",
    );
}

#[test]
fn holding_out_in_record_stays_pure() {
    // 存进 record 不染色：mk 是 ->；染色发生在调用 c.out.println 的 run 上。
    assert_runs(
        "record-holds-out",
        r#"Cfg: type = {out: Out, verbose: Bool}
mk: (o: Out) -> Cfg = Cfg {out: o, verbose: True}
run: (c: Cfg) !-> () = if c.verbose: c.out.println("cfg")
main: (o: Out) !-> () = run(mk(o))
"#,
        "cfg",
    );
}

#[test]
fn closure_capture_is_pure_to_create_and_worldly_to_call() {
    assert_runs(
        "printer-closure",
        r#"make_printer: (o: Out) -> () !-> () = (): o.println("hi")
main: (o: Out) !-> () =
    pr := make_printer(o)
    pr()
"#,
        "hi",
    );

    // 捕获 Out 的闭包类型是 () !-> ()：在 -> 函数里调用它必须报错。
    assert_type_error(
        "call-captured-closure-in-pure",
        r#"make_printer: (o: Out) -> () !-> () = (): o.println("hi")
bad: (o: Out) -> () =
    pr := make_printer(o)
    pr()
main: (o: Out) !-> () = bad(o)
"#,
        2,
        &["->", "世界"],
    );
}

#[test]
fn println_writes_nul_bytes_without_truncation() {
    // String 过边界是 (ptr, len)，含 U+0000 不截断：按字节断言。
    let path = temp("nul", "main: (o: Out) !-> () = o.println(\"a\\u{0}b\")\n");
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(out.stdout, b"a\0b\n");
}

// ---------------------------------------------------------------------------
// 2. 固定效应检查：-> ~> !-> !~> 与子类型
// ---------------------------------------------------------------------------

#[test]
fn aborting_arrow_cannot_hold_world_effects() {
    // ~> 不碰世界，装不下 !-> 的 Out.println。
    assert_type_error(
        "tilde-rejects-println",
        r#"greet: (o: Out, name: String) ~> () = o.println("hi {name}")
main: (o: Out) !-> () = greet(o, "eko")
"#,
        1,
        &["~>", "世界"],
    );
}

#[test]
fn world_arrow_cannot_hold_abort() {
    // !-> 不中止，装不下 /。
    assert_type_error(
        "bang-rejects-abort",
        "half: (x: Int) !-> Int = x / 2\nmain: () -> Int = half(4)\n",
        1,
        &["!->", "中止"],
    );
}

#[test]
fn main_declared_pure_cannot_print() {
    // main 不豁免效应检查：声明 -> 却调用 println 照常报错。
    assert_type_error(
        "pure-main-calls-println",
        "main: (o: Out) -> () = o.println(\"x\")\n",
        1,
        &["->", "世界"],
    );
}

// ---------------------------------------------------------------------------
// 3. main 能力表（E0003）
// ---------------------------------------------------------------------------

#[test]
fn main_rejects_non_capability_parameters() {
    assert_entry_error(
        "main-int-param",
        "main: (x: Int) -> Int = x\n",
        &["main", "Int"],
    );
}

#[test]
fn main_rejects_duplicate_capability_parameters() {
    assert_entry_error(
        "main-duplicate-out",
        "main: (a: Out, b: Out) !-> () = a.println(\"x\")\n",
        &["main", "Out"],
    );
}

#[test]
fn parameterless_main_still_runs() {
    assert_runs("plain-main", "main: () -> Int = 42\n", "42");
}

// ---------------------------------------------------------------------------
// 4. 过宽声明警告（E3012）：警告不阻止编译与运行
// ---------------------------------------------------------------------------

#[test]
fn over_wide_abort_arrow_warns_narrower_tilde() {
    assert_warns(
        "over-wide-tilde-abort",
        "half: (x: Int) !~> Int = x / 2\nmain: () !~> Int = half(4)\n",
        "2",
        &["可以是", "~>"],
    );
}

#[test]
fn over_wide_world_arrow_warns_pure_arrow() {
    assert_warns(
        "over-wide-bang-world",
        "sum_fold: (xs: [Int]) !-> Int = xs.fold(0, (acc, x): acc + x)\nmain: () !-> Int = sum_fold([1, 2, 3])\n",
        "6",
        &["可以是", "->"],
    );
    assert_warns(
        "over-wide-bang-abort",
        "half: (x: Int) !~> Int = x / 2\nmain: () !~> Int = half(5)\n",
        "2",
        &["可以是"],
    );
}

// ---------------------------------------------------------------------------
// 5. 不透明类型语义：Out 不可相等、不可插值、不可模式匹配
// ---------------------------------------------------------------------------

fn assert_rejected(name: &str, src: &str, keywords: &[&str]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    let err = stderr(&out);
    assert!(err.contains("error["), "{err}");
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }
    for marker in ["I0001", "panicked", "RUST_BACKTRACE"] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }

    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
}

#[test]
fn capabilities_have_no_equality() {
    assert_rejected(
        "out-equality",
        "main: (o: Out) !-> () =\n    if o == o: o.println(\"y\") else: o.println(\"n\")\n",
        &["Out"],
    );
}

#[test]
fn capabilities_have_no_interpolation() {
    assert_rejected(
        "out-interpolation",
        "main: (o: Out) !-> () = o.println(\"{o}\")\n",
        &["Out"],
    );
}

#[test]
fn capabilities_have_no_patterns() {
    // 不透明类型无任何构造器，通配 case 也不开放：无模式匹配。
    assert_rejected(
        "out-case",
        "main: (o: Out) !-> () =\n    case o:\n        _ -> o.println(\"x\")\n",
        &["Out"],
    );
}

// ---------------------------------------------------------------------------
// 6. In / Fs / File：根能力、普通 IO 错误与资源关闭
// ---------------------------------------------------------------------------

#[test]
fn in_readline_distinguishes_eof_empty_lines_crlf_and_bad_utf8() {
    let path = temp(
        "readline",
        r#"main: (o: Out, i: In) !-> () =
    o.println("{i.readline()}")
    o.println("{i.readline()}")
    o.println("{i.readline()}")
"#,
    );
    let out = eko_with_input(&["run", &path], b"alpha\r\n\n");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "Some alpha\nSome \nNone\n");

    let path = temp(
        "readline-lossy",
        "main: (o: Out, i: In) !-> () = o.println(\"{i.readline()}\")\n",
    );
    let out = eko_with_input(&["run", &path], b"a\xffb\0\n");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(out.stdout, "Some a\u{fffd}b\0\n".as_bytes());
}

#[test]
fn all_root_capabilities_are_injected_by_type_and_file_is_not_a_root() {
    let path = temp(
        "root-order",
        "main: (fs: Fs, input: In, output: Out) !-> () = output.println(input.readline().or(\"eof\"))\n",
    );
    let out = eko_with_input(&["run", &path], b"root\n");
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "root\n");

    assert_entry_error(
        "main-file-param",
        "main: (f: File) !-> () = ()\n",
        &["File", "Fs.open"],
    );
}

#[test]
fn fs_static_and_ufcs_forms_read_write_without_panics() {
    let path = temp_path("static-forms.txt");
    let src = r#"save: (fs: Fs, path: String) !-> Result () FsErr =
    f <- Fs.open(fs, path, "w")
    File.write(f, "hello\n")
load: (fs: Fs, path: String) !-> Result String FsErr =
    f <- fs.open(path, "r")
    f.read()
main: (o: Out, fs: Fs) !-> () =
    case save(fs, "@PATH@"):
        Err e -> o.println("save: {e}")
        Ok _ ->
            case load(fs, "@PATH@"):
                Ok s -> o.println(s)
                Err e -> o.println("load: {e}")
"#
    .replace("@PATH@", &path);
    // println 给文件末尾已有的换行再补一个换行。
    assert_runs("fs-static-forms", &src, "hello\n");
}

#[test]
fn with_open_runs_world_callbacks_and_preserves_result_channels() {
    let path = temp_path("with-open.txt");
    let src = r#"main: (o: Out, fs: Fs) !-> () =
    written := fs.with_open("@PATH@", "w", (f): f.write("hello"))
    case written:
        Err e -> o.println("write: {e}")
        Ok _ ->
            read := Fs.with_open(fs, "@PATH@", "r", (f): File.read(f))
            case read:
                Ok s -> o.println(s)
                Err e -> o.println("read: {e}")
"#
    .replace("@PATH@", &path);
    assert_runs("fs-with-open", &src, "hello");
}

#[test]
fn file_with_closes_handles_on_both_ok_and_err() {
    let path = temp_path("close.txt");
    std::fs::write(&path, "content").unwrap();
    let src = r#"leak_ok: (fs: Fs, path: String) !-> Result File FsErr =
    f <- fs.open(path, "r")
    f.with((inner): Ok inner)
leak_err: (fs: Fs, path: String) !-> Result File FsErr =
    f <- fs.open(path, "r")
    r: Result File FsErr = f.with((inner): Err (Io {path: "callback", msg: "stop"}))
    case r:
        Ok escaped -> Ok escaped
        Err _ -> Ok f
inspect: (r: Result File FsErr) !-> Result String FsErr =
    f <- r
    f.read()
report: (o: Out, label: String, r: Result String FsErr) !-> () =
    case r:
        Ok s -> o.println("{label}: {s}")
        Err (Io {msg, ..}) -> o.println("{label}: {msg}")
        Err e -> o.println("{label}: {e}")
main: (o: Out, fs: Fs) !-> () =
    report(o, "ok", inspect(leak_ok(fs, "@PATH@")))
    report(o, "err", inspect(leak_err(fs, "@PATH@")))
"#
    .replace("@PATH@", &path);
    assert_runs(
        "file-with-close",
        &src,
        "ok: 文件已经关闭\nerr: 文件已经关闭",
    );
}

#[test]
fn fs_errors_have_stable_constructors_and_bad_utf8_offset() {
    let missing = temp_path("missing.txt");
    let bad = temp_path("bad-utf8.txt");
    std::fs::write(&bad, [0xff, b'x']).unwrap();
    let src = r#"read_report: (fs: Fs, path: String) !-> String =
    case fs.open(path, "r"):
        Err (NotFound {..}) -> "not found"
        Err e -> "open: {e}"
        Ok f ->
            case f.read():
                Ok s -> s
                Err (BadUtf8 {at, ..}) -> "bad utf8 at {at}"
                Err e -> "read: {e}"
main: (o: Out, fs: Fs) !-> () =
    o.println(read_report(fs, "@MISSING@"))
    o.println(read_report(fs, "@BAD@"))
    case fs.open("a\u{0}b", "w"):
        Ok _ -> o.println("NUL path unexpectedly opened")
        Err (Io {msg, ..}) -> o.println(msg)
        Err e -> o.println("wrong error: {e}")
"#
    .replace("@MISSING@", &missing)
    .replace("@BAD@", &bad);
    assert_runs(
        "fs-errors",
        &src,
        "not found\nbad utf8 at 0\n路径含 U+0000，不能传给文件系统",
    );
}

#[test]
fn with_open_flattens_fs_errors_and_rejects_an_incompatible_error_type() {
    let path = temp_path("flatten-missing.txt");
    let src = r#"AppErr: type =
    | FsErr
    | Other
load: (fs: Fs) !-> Result String AppErr =
    fs.with_open("@PATH@", "r", (f): f.read())
main: (o: Out, fs: Fs) !-> () =
    case load(fs):
        Ok s -> o.println(s)
        Err (NotFound {..}) -> o.println("flattened")
        Err _ -> o.println("other")
"#
    .replace("@PATH@", &path);
    assert_runs("with-open-flatten", &src, "flattened");

    assert_type_error(
        "with-open-wrong-error",
        r#"main: (o: Out, fs: Fs) !-> () =
    r: Result String IntErr = fs.with_open("x", "r", (f): f.read())
    case r:
        Ok s -> o.println(s)
        Err _ -> o.println("err")
"#,
        2,
        &["FsErr", "IntErr"],
    );
}

#[test]
fn file_is_opaque_and_every_io_operation_needs_world_effect() {
    assert_rejected(
        "file-equality",
        "bad: (f: File) -> Bool = f == f\nmain: () -> Int = 0\n",
        &["File"],
    );
    assert_rejected(
        "file-pattern",
        "bad: (f: File) -> Int =\n    case f:\n        _ -> 0\nmain: () -> Int = 0\n",
        &["File"],
    );
    assert_type_error(
        "pure-fs-open",
        "bad: (fs: Fs) -> Result File FsErr = fs.open(\"x\", \"r\")\nmain: () -> Int = 0\n",
        1,
        &["->", "世界"],
    );
    assert_type_error(
        "pure-readline",
        "bad: (i: In) -> Option String = i.readline()\nmain: () -> Int = 0\n",
        1,
        &["->", "世界"],
    );
}

#[test]
fn file_write_result_cannot_be_silently_discarded() {
    assert_type_error(
        "discard-file-write",
        "bad: (f: File) !-> () =\n    f.write(\"x\")\n    ()\nmain: () -> Int = 0\n",
        2,
        &["Result", "<-"],
    );
}

// ---------------------------------------------------------------------------
// 7. M7d 边界：? 已开放，但非规范 !?~> 仍拒绝
// ---------------------------------------------------------------------------

#[test]
fn question_arrows_are_checked_and_noncanonical_form_is_rejected() {
    for (name, arrow) in [("q-arrow", "?->"), ("q-abort", "?~>"), ("qw-arrow", "!?->")] {
        let path = temp(name, &format!("f: (g: () ?-> Int) {arrow} Int = g()\n"));
        let out = eko(&["check", &path]);
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert!(!err.contains("error["), "{err}");
    }
    let path = temp(
        "qw-abort-noncanonical",
        "f: (g: () ?-> Int) !?~> Int = g()\n",
    );
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("error[E4001]"), "{err}");
    assert!(err.contains("非规范"), "{err}");
}
