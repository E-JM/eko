//! M7d 独立验收：`?` 效应多态。
//!
//! 同一签名的 `?` 共享；每次引用新鲜实例化，多个回调实参的效应取并集。定义体内的
//! rigid `?` 不被具体调用形状反向修改，嵌套 HOF 可以传入 `outer ? ∪ world` 这样的表达式。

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
    let path = std::env::temp_dir().join(format!("eko-m7d-{}-{n}-{name}.eko", std::process::id()));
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

fn assert_check(name: &str, src: &str) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    assert_eq!(stderr(&out), "");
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

fn assert_warns(name: &str, src: &str, keywords: &[&str]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let err = stderr(&out);
    assert!(err.contains("warning[E3012]"), "{err}");
    assert!(!err.contains("error["), "{err}");
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }
}

const CORE: &str = r#"make_counter: () !-> () !-> Int =
    var i := 0
    ():
        i += 1
        i
pass: (f: () ?-> Int) -> () ?-> Int = f
compose: (f: () ?-> Int) -> () ?-> Int = (): f()
twice: (f: () ?-> Int) ?-> Int = f() + f()
both: (f: () ?-> Int, g: () ?-> Int) ?-> Int = f() + g()
apply: (g: (() ?-> Int) ?-> Int, f: () ?-> Int) ?-> Int = g(f)
half: (x: Int) ~> Int = x / 2
"#;

#[test]
fn m7d_example_checks_and_runs() {
    let out = eko(&["check", "examples/m7d.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let out = eko(&["run", "examples/m7d.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "7, 9, 2\n3\n7\n1\n2\n1\ndone\n[1]\n");
}

#[test]
fn equivalent_annotations_and_concrete_instances_unify_effects() {
    assert_runs(
        "equivalent-and-concrete-annotations",
        &format!(
            "{CORE}t: (() ?-> Int) ?-> Int = twice\nconcrete: (() -> Int) -> Int = twice\nmain: () -> Int = t((): 1) + concrete((): 2)\n"
        ),
        "6",
    );
    assert_runs(
        "concrete-hof-argument",
        &format!(
            "{CORE}h: (g: (() ?-> Int) -> Int) -> Int = g((): 1)\nmain: () -> Int = h(twice)\n"
        ),
        "2",
    );
}

#[test]
fn inference_unifies_effect_variables_in_data_branches_and_vars() {
    assert_runs(
        "effect-equality",
        &format!(
            "{CORE}thrice: (f: () ?-> Int) ?-> Int = f() + f() + f()\nmain: () -> Int =\n    one := (): 1\n    fs := [twice, twice]\n    chosen := if True: twice else: thrice\n    var g := twice\n    g = twice\n    get(fs, 0).or(twice)(one) + chosen(one) + g(one)\n"
        ),
        "6",
    );
}

#[test]
fn rigid_hof_parameters_accept_fresh_generic_functions() {
    assert_check(
        "rigid-hof-parameter",
        &format!("{CORE}use: (a: ((() ?-> Int) ?-> Int) ?-> Int) ?-> Int = a(twice)\n"),
    );
}

#[test]
fn effect_equality_preserves_fixed_bits_and_rigid_boundaries() {
    assert_runs(
        "different-fixed-bits-unify-by-union",
        &format!(
            "{CORE}twice_world: (f: () ?-> Int) !?-> Int =\n    var i := 0\n    writer: () !-> () = ():\n        i += 1\n        ()\n    f() + f()\nmain: () !-> Int =\n    fs := [twice, twice_world]\n    get(fs, 0).or(twice_world)((): 1)\n"
        ),
        "2",
    );
    assert_error(
        "rigid-cannot-become-pure",
        "bad: (f: () ?-> Int) -> () -> Int = f\n",
        "E3001",
        1,
        &["Int", "->"],
    );
}

#[test]
fn effect_schemes_work_across_modules() {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("eko-m7d-{}-{n}-module", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    std::fs::write(
        dir.join("util.eko"),
        "twice: (f: () ?-> Int) ?-> Int = f() + f()\n",
    )
    .unwrap();
    let main = dir.join("main.eko");
    std::fs::write(
        &main,
        "import util\none: () -> Int = 1\nmain: () -> Int = util.twice(one)\n",
    )
    .unwrap();
    let out = eko(&["run", main.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "2\n");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn pure_effect_instantiation_keeps_callers_pure() {
    assert_runs(
        "pure-pass-compose-twice-apply",
        &format!(
            "{CORE}main: () -> Int = pass((): 7)() + compose((): 9)() + twice((): 1) + apply(twice, (): 2)\n"
        ),
        "22",
    );
}

#[test]
fn inferred_function_calls_infer_instead_of_assuming_pure() {
    assert_runs(
        "inferred-apply-effect",
        &format!(
            "{CORE}call0 := (f): f()\nmain: () !-> Int =\n    c := make_counter()\n    call0((): 2) + call0(c)\n"
        ),
        "3",
    );
}

#[test]
fn inferred_calls_cannot_hide_world_or_abort_from_pure_main() {
    assert_error(
        "inferred-world-and-alias-rejected",
        r#"print1: (o: Out) !-> Int =
    o.println("x")
    1
main: (o: Out) -> Int =
    call0 := (f): f(o)
    alias := call0
    alias(print1)
"#,
        "E3010",
        4,
        &["世界", "!->"],
    );
    assert_error(
        "inferred-abort-rejected",
        r#"half: (x: Int) ~> Int = x / 2
main: () -> Int =
    call1 := (f): f(10)
    call1(half)
"#,
        "E3010",
        2,
        &["中止", "~>"],
    );
    assert_error(
        "nested-inferred-world-rejected",
        &format!(
            "{CORE}main: (o: Out) -> Int =\n    apply2 := (g): (f): g(f)\n    wf := ():\n        o.println(\"x\")\n        1\n    apply2(twice)(wf)\n"
        ),
        "E3010",
        12,
        &["世界", "!->"],
    );
}

#[test]
fn named_pure_functions_also_instantiate_shared_slots() {
    assert_runs(
        "named-pure-callbacks",
        &format!(
            "{CORE}one: () -> Int = 1\nmain: () -> Int = twice(one) + both(one, one) + apply(twice, one)\n"
        ),
        "6",
    );
}

#[test]
fn shared_effect_is_the_union_not_the_first_callback() {
    assert_runs(
        "pure-then-world",
        &format!(
            "{CORE}main: () !-> Str =\n    c := make_counter()\n    a := twice(c)\n    b := both((): 4, c)\n    d := apply(twice, c)\n    \"{{a}}, {{b}}, {{d}}\"\n"
        ),
        "3, 7, 9",
    );
    assert_runs(
        "pure-then-abort",
        &format!("{CORE}main: () ~> Int = both((): 1, (): half(4))\n"),
        "3",
    );
}

#[test]
fn local_function_aliases_instantiate_effects_independently() {
    assert_runs(
        "local-pass-alias",
        &format!(
            "{CORE}main: () !-> Int =\n    p := pass\n    c := make_counter()\n    pure := p((): 10)()\n    world := p(c)()\n    pure + world\n"
        ),
        "11",
    );
}

#[test]
fn worldly_pass_through_returned_closure_marks_only_the_caller() {
    assert_runs(
        "pass-counter",
        &format!("{CORE}main: () !-> Int =\n    c := pass(make_counter())\n    c() + c()\n"),
        "3",
    );
    assert_error(
        "read-q-pure-rejected",
        &format!("{CORE}read_q: () -> Int = pass(make_counter())()\n"),
        "E3010",
        12,
        &["世界", "!->"],
    );
}

const EACH: &str = r#"each<a>: (xs: [a], f: (a) ?-> ()) ?-> () =
    case first(xs):
        None -> ()
        Some x ->
            f(x)
            each(xs[1:], f)
each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) !?-> () =
    each(xs, f)
    o.println("done")
print_table<a>: (o: Out, rows: [a], fmt: (a) ?-> Str) !?-> () =
    each(rows, (row): o.println(fmt(row)))
print_numbers: (o: Out) !-> () = print_table(o, [1, 2], (n): "{n}")
map_div: (xs: [Int], f: (Int) ?-> Int) ?~> [Int] = [f(xs[0]) / length(xs)]
"#;

#[test]
fn nested_hofs_accept_effect_expressions() {
    assert_runs(
        "nested-q-world",
        &format!(
            "{EACH}main: (o: Out) !-> () =\n    each_then_print([1], (x): (), o)\n    each_then_print([2], (x): o.println(\"{{x}}\"), o)\n    print_numbers(o)\n"
        ),
        "done\n2\ndone\n1\n2",
    );
    assert_runs(
        "nested-q-abort",
        &format!(
            "{EACH}half: (x: Int) ~> Int = x / 2\nmain: (o: Out) !~> () =\n    each_then_print([2], (x): o.println(\"{{half(x)}}\"), o)\n    o.println(\"{{map_div([2, 4], (n): n)}}\")\n"
        ),
        "1\ndone\n[1]",
    );
}

#[test]
fn cell_writers_are_worldly_effect_arguments() {
    assert_runs(
        "each-cell-writer",
        &format!(
            "{EACH}main: () !-> [Int] =\n    var seen := []\n    writer: (Int) !-> () = (x):\n        seen = seen ++ [x]\n        ()\n    each([1, 2, 3], writer)\n    seen\n"
        ),
        "[1, 2, 3]",
    );
}

#[test]
fn effect_declarations_report_missing_bits_and_wide_arrows() {
    let wrong_world = EACH.replace(
        "each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) !?-> ()",
        "each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) ?-> ()",
    );
    assert_error(
        "q-cannot-hold-world",
        &wrong_world,
        "E3010",
        7,
        &["世界", "!?->"],
    );

    let fixed_world = EACH.replace(
        "each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) !?-> ()",
        "each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) !-> ()",
    );
    assert_error(
        "fixed-world-cannot-hide-callback-abort",
        &fixed_world,
        "E3010",
        7,
        &["?", "!?->"],
    );

    let wide = EACH.replace(
        "each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) !?-> ()",
        "each_then_print<a>: (xs: [a], f: (a) ?-> (), o: Out) !~> ()",
    );
    assert_warns("wide-fixed-top", &wide, &["!~>", "!?->"]);

    assert_warns(
        "pass-body-is-pure",
        "pass: (f: () ?-> Int) ?-> () ?-> Int = f\n",
        &["?->", "->"],
    );

    assert_error(
        "map-div-needs-abort-union",
        "map_div: (xs: [Int], f: (Int) ?-> Int) ?-> [Int] = [f(xs[0]) / length(xs)]\n",
        "E3010",
        1,
        &["中止", "?~>"],
    );
}

#[test]
fn question_binding_and_noncanonical_diagnostics_are_precise() {
    assert_error(
        "unbound-return-q",
        "leak_q: () -> () ?-> Int = (): 1\n",
        "E3001",
        1,
        &["未绑定", "参数"],
    );
    assert_error(
        "unbound-declaration-q",
        "leak_q: () ?-> Int = 1\n",
        "E3001",
        1,
        &["未绑定", "参数"],
    );
    assert_error(
        "type-decl-q",
        "Callback: type = {f: () ?-> Int}\n",
        "E4001",
        1,
        &["type", "固定箭头"],
    );
    assert_error(
        "structural-data-q",
        "bad: (f: () ?-> Int) -> {callback: () ?-> Int} = {callback: f}\n",
        "E4001",
        1,
        &["数据类型", "固定箭头"],
    );
    assert_error(
        "noncanonical-top-variable",
        "bad: (f: () ?-> ()) !?~> () = f()\n",
        "E4001",
        1,
        &["非规范", "!~>", "!?->"],
    );
}

#[test]
fn errors_do_not_produce_effect_cascades() {
    for (name, src) in [
        (
            "no-wide-warning-after-error",
            format!("{CORE}bad: (f: () ?-> Int) ?-> Int = twice(1)\n"),
        ),
        (
            "no-main-cascade-from-bad-signature",
            format!("{CORE}bad: (fs: [() ?-> Int]) ?-> Int = 1\nmain: () -> Int = bad([twice])\n"),
        ),
    ] {
        let path = temp(name, &src);
        let out = eko(&["check", &path]);
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(1), "{err}");
        assert!(err.contains("error["), "{err}");
        assert!(!err.contains("E3010"), "不应级联效应错误：{err}");
        assert!(!err.contains("warning[E3012]"), "不应级联过宽警告：{err}");
    }
}

#[test]
fn pure_callbacks_passed_to_wide_polymorphic_hofs_do_not_warn() {
    assert_check(
        "pure-callback-no-wide-warning",
        &format!("{EACH}main: (o: Out) !-> () = print_table(o, [1, 2], (n): \"{{n}}\")\n"),
    );
}
