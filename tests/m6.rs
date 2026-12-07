//! M6 独立验收：newtype、上行图、方差、类型变量约束、错误平铺、UFCS 与 with。
//!
//! HM 推断仍只做等式合一；检查位上行和调用点约束都有独立正负例。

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
    let path = std::env::temp_dir().join(format!("eko-m6-{}-{n}-{name}.eko", std::process::id()));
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

    // 静态错误必须在代码生成和执行之前停止。
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!stdout(&out).contains("== fn"));
}

#[test]
fn m6_example_checks_silently_and_runs() {
    let out = eko(&["check", "examples/m6.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let out = eko(&["run", "examples/m6.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(
        stdout(&out),
        "-3, -6, True, True, True, 1, 11, 5, 9, 13, 42, 3, 3, 3, [5], Ok 4, Err DivByZero, parse\n"
    );
}

#[test]
fn representation_edges_are_transitive_but_not_reversible() {
    assert_runs(
        "transitive",
        r#"A: type = Int
B: type = A
C: type = B
use_int: (x: Int) -> Int = x + 1
main: () -> String =
    c: C = C (B (A 41))
    a: A = c
    "{use_int(c)}, {c == 41}, {a == C (B (A 41))}"
"#,
        "42, True, True",
    );

    assert_type_error(
        "literal-has-no-brand",
        "Meters: type = Int\nm: Meters = 3\nmain: () -> Int = 0\n",
        2,
        &["Meters", "Int"],
    );
    assert_type_error(
        "sibling-brands",
        "Meters: type = Int\nFeet: type = Int\nmain: () -> Bool = Meters 3 == Feet 3\n",
        3,
        &["Meters", "Feet"],
    );
    assert_type_error(
        "arithmetic-returns-representation",
        "Meters: type = Int\nm: Meters = Meters 1 + 2\nmain: () -> Int = 0\n",
        2,
        &["Meters", "Int"],
    );
    assert_type_error(
        "wrong-representation",
        "Meters: type = Int\nm: Meters = Meters \"three\"\nmain: () -> Int = 0\n",
        2,
        &["Int", "String"],
    );
}

#[test]
fn top_level_values_can_use_later_type_declarations() {
    assert_runs(
        "later-type",
        r#"one: Later = Later 41
Later: type = Int
main: () -> Int = one + 1
"#,
        "42",
    );
}

#[test]
fn function_newtypes_require_explicit_branding() {
    assert_type_error(
        "bare-lambda-is-not-newtype",
        r#"Op: type = (Int, Int) -> Int
apply: (op: Op, a: Int, b: Int) -> Int = op(a, b)
main: () -> Int = apply((a, b): a + b, 2, 3)
"#,
        3,
        &["Op", "lambda"],
    );

    // 反方向不开放；但 Op 可以直接调用，也可以上行到普通函数参数。
    assert_runs(
        "function-representation",
        r#"Op: type = (Int, Int) -> Int
add: Op = Op (a, b): a + b
apply: (f: (Int, Int) -> Int, a: Int, b: Int) -> Int = f(a, b)
main: () -> Int = add(20, 1) + apply(add, 20, 1)
"#,
        "42",
    );
}

#[test]
fn generic_newtypes_substitute_their_representation() {
    assert_runs(
        "generic-newtype",
        r#"Box: type a = {value: a}
unbox: (b: Box a) -> a = b.value
main: () -> String =
    ints: Box [Int] = Box {value: [1, 2]}
    "{unbox(Box {value: 42})}, {unbox(Box {value: "ok"})}, {ints.value}"
"#,
        "42, ok, [1, 2]",
    );
}

#[test]
fn builtin_ufcs_and_brand_preserving_abs_work() {
    assert_runs(
        "builtin-ufcs",
        r#"Meters: type = Int
m_total: (ms: [Meters]) -> Meters = ms.fold(Meters 0, (acc, m): Meters (acc + m))
positives: (xs: [a]) -> [a] = xs.filter((x): Int.abs(x) == x)
main: () -> String =
    m: Meters = Meters (0 - 3)
    abs_m: Meters = m.abs()
    mv: Option Meters = Some (Meters 3)
    from_or: Int = mv.or(0)
    mapped: Result Int String = (Err DivByZero).map_err((e): "{e}")
    present: Result Int String = (Some 4).ok_or("missing")
    "{m_total([Meters 1, Meters 2])}, {abs_m}, {positives([-1, 2, -3])}, {positives([Meters (0 - 2), Meters 5])}, {[1, 2].map((x): x * 2)}, {from_or}, {False.not()}, {not(True)}, {mapped}, {present}"
"#,
        "3, 3, [2], [5], [2, 4], 3, True, False, Err DivByZero, Ok 4",
    );

    assert_type_error(
        "or-inference-does-not-upcast",
        r#"Meters: type = Int
main: () -> Int =
    mv: Option Meters = Some (Meters 3)
    bad := mv.or(0)
    0
"#,
        4,
        &["or", "Meters", "Int"],
    );
}

#[test]
fn recursive_builtin_callbacks_fail_cleanly_without_native_overflow() {
    // 普通的百层回调递归应可运行；只有失控递归才进入编译器限制。
    assert_runs(
        "callback-recursion-100",
        r#"f: (n: Int) -> Int =
    if n <= 0: 0 else: [n].map((x): f(x - 1)).get(0).or(0)
main: () -> Int = f(100)
"#,
        "0",
    );
    let path = temp(
        "callback-recursion-limit",
        r#"f: (n: Int) -> Int =
    if n <= 0: 0 else: [n].map((x): f(x - 1)).get(0).or(0)
main: () -> Int = f(100000)
"#,
    );
    let out = eko(&["run", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(stdout(&out), "");
    assert!(err.contains("error[E5001]"), "{err}");
    for marker in ["I0001", "stack overflow", "panicked", "RUST_BACKTRACE"] {
        assert!(!err.contains(marker), "{err}");
    }
}

#[test]
fn expected_builtin_results_stay_related_to_receiver_payloads() {
    let cases = [
        (
            "or-payload",
            "Pt: type = {x: Int, y: Int}\nmain: () -> Int =\n    o: Option Int = Some 5\n    p: Pt = o.or(Pt {x: 0, y: 0})\n    p.x\n",
            4,
        ),
        (
            "ok-or-payload",
            "Pt: type = {x: Int, y: Int}\nmain: () -> Int =\n    o: Option Int = Some 5\n    r: Result Pt String = o.ok_or(\"e\")\n    0\n",
            4,
        ),
        (
            "map-err-payload",
            "Pt: type = {x: Int, y: Int}\nmain: () -> Int =\n    r: Result Int String = Ok 5\n    m: Result Pt String = r.map_err((e): e)\n    0\n",
            4,
        ),
        (
            "filter-payload",
            "Pt: type = {x: Int, y: Int}\nmain: () -> Int =\n    xs: [Pt] = [5].filter((x): x > 0)\n    0\n",
            3,
        ),
    ];
    for (name, src, line) in cases {
        assert_type_error(name, src, line, &["Pt", "Int"]);
    }
}

#[test]
fn early_return_pins_nested_error_variables() {
    assert_runs(
        "early-return-nested-error",
        r#"f: (x: a) -> Result Int a = Err x
g: () -> Result Int [Int] =
    q <- f([])
    Ok q
main: () -> String = "{g()}"
"#,
        "Err []",
    );
}

#[test]
fn ufcs_methods_use_depth_then_explicit_free_fallback() {
    assert_runs(
        "ufcs-methods",
        r#"Meters: type = Int
Meters.twice: (m: Meters) -> Int = m * 2
Int.twice: (x: Int) -> Int = x * 10
double: (x: Int) -> Int = x * 2
main: () -> String =
    m: Meters = Meters 3
    "{m.twice()}, {Int.twice(m)}, {m.double()}"
"#,
        "6, 30, 6",
    );
}

#[test]
fn with_preserves_newtype_and_original_value() {
    assert_runs(
        "with-brand",
        r#"Meters: type = Int
Pt: type = {x: Int, y: Int}
shift: (p: Pt, dx: Int) -> Pt = p.with(x: p.x + dx)
main: () -> String =
    p: Pt = Pt {x: 1, y: 2}
    q: Pt = shift(p, 10).with(y: 9)
    r: {x: Int} = {x: 1}.with(x: Meters 7)
    "{p.x}, {q.x}, {q.y}, {q == Pt {x: 11, y: 9}}, {r.x}"
"#,
        "1, 11, 9, True, 7",
    );
    assert_type_error(
        "with-unknown-field",
        "main: () -> Int = {x: 1}.with(y: 2)\n",
        1,
        &["with", "字段", "y"],
    );
}

#[test]
fn ufcs_free_fallback_includes_local_function_values() {
    assert_runs(
        "ufcs-local-free",
        r#"Meters: type = Int
double: (x: Int) -> Int = 0
main: () -> Int =
    double := (x): x * 2
    (Meters 21).double()
"#,
        "42",
    );
}

#[test]
fn ufcs_receiver_type_is_checked_without_re_inference() {
    assert_type_error(
        "wrong-method-self",
        "Int.f: (x: String) -> Int = 0\nmain: () -> Int = 1.f()\n",
        2,
        &["Int", "String"],
    );
}

#[test]
fn ufcs_receiver_is_checked_only_once() {
    let path = temp(
        "receiver-diagnostic-once",
        "f: (x: Int) -> Int = x\nmain: () -> Int = f(\"a\").length()\n",
    );
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stderr(&out).matches("error[E3001]").count(), 1);

    let path = temp(
        "receiver-effect-once",
        "g: () ~> [Int] = [1]\nmain: () -> Int = g().length()\n",
    );
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(err.matches("调用了可能中止").count(), 1, "{err}");
}

#[test]
fn ufcs_method_shadowing_free_function_warns_but_runs() {
    let path = temp(
        "ufcs-shadow-warning",
        r#"Meters: type = Int
Meters.f: (x: Meters) -> Int = 1
f: (x: Int) -> Int = 99
main: () -> Int = (Meters 3).f()
"#,
    );
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "1\n");
    let err = stderr(&out);
    assert!(err.contains("warning[E3011]"), "{err}");
    assert!(err.contains("遮蔽"), "{err}");
}

#[test]
fn ufcs_same_depth_ambiguity_requires_explicit_owner() {
    assert_type_error(
        "ufcs-ambiguity",
        r#"Left: type =
    | IntErr
Right: type =
    | IntErr
Left.f: (x: Left) -> Int = 1
Right.f: (x: Right) -> Int = 2
main: () -> Int = DivByZero.f()
"#,
        7,
        &["多个候选", "Left.f", "Right.f"],
    );
    assert_runs(
        "ufcs-explicit-owner",
        r#"Left: type =
    | IntErr
Right: type =
    | IntErr
Left.f: (x: Left) -> Int = 1
Right.f: (x: Right) -> Int = 2
main: () -> Int = Left.f(DivByZero) + Right.f(DivByZero)
"#,
        "3",
    );
}

#[test]
fn newtype_constructors_emit_no_runtime_variant() {
    let path = temp(
        "erasure",
        "Meters: type = Int\nmain: () -> Int = Meters 42\n",
    );
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let bytecode = stdout(&out);
    assert!(bytecode.contains("const #"), "{bytecode}");
    assert!(!bytecode.contains("make_variant"), "{bytecode}");
}

#[test]
fn covariance_and_function_contravariance_are_checked() {
    assert_runs(
        "variance",
        r#"Meters: type = Int
Box: type a = {value: a}
Cb: type a = {f: (a) -> Int}
apply: (f: (Int) -> Int) -> Int = f(3)
make: (x: Int) -> Meters = Meters x
use_cb: (c: Cb Meters) -> Int = c.f(Meters 3)
xs := [Meters 1]
ys: [Int] = xs
zs: [Int] = xs ++ [2]
boxed: Box Int = Box {value: Meters 9}
callback: Cb Int = Cb {f: (x): x}
main: () -> String = "{ys}, {zs}, {[Meters 3] == [3]}, {apply(make)}, {boxed.value}, {use_cb(callback)}"
"#,
        "[1], [1, 2], True, 3, 9, 3",
    );

    // Cb a 的参数在函数字段参数位，因此逆变；反方向不安全。
    assert_type_error(
        "m-total-rejects-feet",
        r#"Meters: type = Int
Feet: type = Int
m_total: (ms: [Meters]) -> Meters = ms.fold(Meters 0, (acc, m): Meters (acc + m))
main: () -> Meters = m_total([Feet 1])
"#,
        4,
        &["Feet", "Meters"],
    );
    assert_type_error(
        "contravariance-reverse",
        r#"Meters: type = Int
Cb: type a = {f: (a) -> Int}
callback: Cb Meters = Cb {f: (x): 1}
bad: Cb Int = callback
main: () -> Int = 0
"#,
        4,
        &["Cb Int", "Cb Meters"],
    );
}

#[test]
fn flattened_errors_upcast_without_rewrapping() {
    assert_runs(
        "flattened-errors",
        r#"ParseErr: type =
    | IntErr
    | Negative Int
AppErr: type =
    | ParseErr
    | Timeout
parse: (bad: Bool) -> Result Int ParseErr =
    n <- if bad: Err DivByZero else: Ok 1
    Ok n
load: (bad: Bool) -> Result Int AppErr =
    n <- parse(bad)
    Ok n
main: () -> String =
    direct: Result Int AppErr = Err (NotInt "x")
    matched: String = case load(True):
        Ok n -> "ok {n}"
        Err DivByZero -> "div"
        Err _ -> "other"
    "{load(False)}, {load(True)}, {load(True) == Err DivByZero}, {direct}, {matched}"
"#,
        "Ok 1, Err DivByZero, True, Err (NotInt x), div",
    );
}

#[test]
fn typed_group_patterns_narrow_and_analyze_coverage() {
    assert_runs(
        "typed-groups",
        r#"LocalFsErr: type =
    | MissingFile
ParseErr: type =
    | IntErr
    | Negative Int
AppErr: type =
    | ParseErr
    | LocalFsErr
    | Timeout
group: (e: AppErr) -> String =
    case e:
        fe: LocalFsErr -> "fs"
        pe: ParseErr -> "parse"
        Timeout -> "timeout"
main: () -> String = "{group(DivByZero)}, {group(Negative 1)}, {group(MissingFile)}, {group(Timeout)}"
"#,
        "parse, parse, fs, timeout",
    );

    assert_type_error(
        "typed-groups-non-exhaustive",
        r#"ParseErr: type =
    | IntErr
AppErr: type =
    | ParseErr
    | Timeout
bad: (e: AppErr) -> String =
    case e:
        pe: ParseErr -> "parse"
main: () -> Int = 0
"#,
        7,
        &["不穷尽", "Timeout"],
    );
    assert_type_error(
        "typed-groups-unreachable",
        r#"ParseErr: type =
    | IntErr
AppErr: type =
    | ParseErr
    | Timeout
bad: (e: AppErr) -> String =
    case e:
        pe: ParseErr -> "parse"
        ie: IntErr -> "int"
        _ -> "other"
main: () -> Int = 0
"#,
        9,
        &["不可达"],
    );
}

#[test]
fn ordinary_constructors_do_not_flatten_errors() {
    assert_type_error(
        "ordinary-error-constructor",
        r#"Wrap: type =
    | Wrapped IntErr
f: () -> Result Int Wrap =
    x <- Int.div(1, 1)
    Ok x
main: () -> Int = 0
"#,
        4,
        &["IntErr", "Wrap", "map_err"],
    );
}

#[test]
fn type_variable_bounds_survive_generalization() {
    assert_runs(
        "bounded-generic",
        "Meters: type = Int\nplus_one: (x: a) -> Int = x + 1\nmain: () -> Int = plus_one(Meters 41)\n",
        "42",
    );
    assert_type_error(
        "bound-violation",
        "plus_one: (x: a) -> Int = x + 1\nmain: () -> Int = plus_one(\"x\")\n",
        2,
        &["实例化", "约束", "String", "Int"],
    );
    assert_type_error(
        "mutual-recursion-preserves-bound",
        r#"f: (x: a) -> Int = g(x)
g: (x: a) -> Int = x + 1
main: () -> Int = f("x")
"#,
        3,
        &["约束", "String", "Int"],
    );
    assert_type_error(
        "contradictory-upper-bounds",
        r#"to_int: (x: Int) -> Int = x
to_string: (x: String) -> String = x
bad: (x: a) -> (Int, String) = (to_int(x), to_string(x))
main: () -> Int = 0
"#,
        3,
        &["上界约束矛盾", "Int", "String"],
    );
}

#[test]
fn fixed_signature_covariance_and_instantiation_order_work() {
    assert_runs(
        "fixed-signature-fold",
        r#"Pt: type = {x: Int, y: Int}
x_sum: (ps: [{x: Int, y: Int}]) -> Int = ps.fold(0, (acc, p): acc + p.x)
norm: (p: Pt) -> Int = p.x + p.y
main: () -> String =
    ps: [Pt] = [Pt {x: 1, y: 2}, Pt {x: 3, y: 4}]
    mapped: [Int] = ps.map(norm)
    "{x_sum(ps)}, {mapped}"
"#,
        "4, [3, 7]",
    );
}

#[test]
fn unstable_negative_recursive_variance_is_rejected() {
    assert_type_error(
        "negative-recursive-variance",
        "Bad: type a =\n    | Bad ((Bad a) -> Int)\nmain: () -> Int = 0\n",
        1,
        &["方差", "逆变递归"],
    );
}

#[test]
fn inference_does_not_gain_general_subtyping() {
    // 推断位的两个 list 元素仍按 HM 等式处理；混合字面量要由注解引导。
    assert_type_error(
        "mixed-list-inference",
        "Meters: type = Int\nmain: () -> Int = length([Meters 1, 2])\n",
        2,
        &["list", "Meters", "Int"],
    );
}
