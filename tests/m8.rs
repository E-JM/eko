//! M8：新版表面语法、迁移期兼容诊断与旧能力差分回归。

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
    let path = std::env::temp_dir().join(format!("eko-m8-{}-{n}-{name}.eko", std::process::id()));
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

#[test]
fn new_static_syntax_preserves_generic_runtime_results() {
    assert_runs(
        "new-generics",
        r#"pub Tree<a>: type =
    | Leaf
    | Node {left: Tree<a>, value: a, right: Tree<a>}

id<a>: (x: a) -> a = x
positive<a>: (x: a) -> a where a <: Int = x

main: () -> Str =
    t: Tree<Option<Int>> = Node {left: Leaf, value: Some 1, right: Leaf}
    n: Option<Int> = id(Some 2)
    r: Result<Option<Int>, IntErr> = Ok n
    "{positive(3)} {n} {t} {r}"
"#,
        "3 Some 2 Node {left: Leaf, right: Leaf, value: Some 1} Ok (Some 2)",
    );
}

#[test]
fn legacy_syntax_warns_and_still_runs_during_m8() {
    let path = temp(
        "legacy",
        "Tree: type a =\n    | Leaf\nid: (x: a) -> a = x\nmain: () -> String = id(\"ok\")\n",
    );
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "ok\n");
    let err = stderr(&out);
    for message in [
        "旧类型参数声明已弃用",
        "旧式隐式泛型参数已弃用",
        "文本类型 `String` 已改名为 `Str`",
    ] {
        assert!(err.contains(message), "缺少 `{message}`：\n{err}");
    }
    assert_eq!(err.matches("warning[E1010]").count(), 3, "{err}");

    let path = temp("legacy-app", "main: () -> Option Int = Some 1\n");
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(stderr(&out).contains("旧式空格类型应用已弃用"));
}

#[test]
fn interpolation_allows_spaces_and_escaped_left_brace() {
    assert_runs(
        "interpolation",
        r#"main: () -> Str =
    name: Str = "eko"
    "{ name } \{name}"
"#,
        "eko {name}",
    );
}

#[test]
fn multiline_trailing_commas_cover_types_expressions_and_patterns() {
    assert_runs(
        "trailing-commas",
        r#"Box<a, b,>: type =
    | Box {
        first: a,
        second: b,
    }

pair<a, b,>: (x: a, y: b,) -> (a, b) = (x, y,)

main: () -> Str =
    xs: [Int] = [
        1,
        2,
    ]
    r: {x: Int, y: Int,} = {
        x: 1,
        y: 2,
    }
    bx: Box<Int, Int> = Box {
        first: 3,
        second: 4,
    }
    p: (Int, Int) = pair(
        5,
        6,
    )
    q: (Int, Int) = case p:
        (a, b,) -> (a, b,)
    z: Int = r.with(
        x: 8,
    ).x
    "{xs} {bx} {q} {z}"
"#,
        "[1, 2] Box {first: 3, second: 4} (5, 6) 8",
    );
}

#[test]
fn multiline_angle_lists_absorb_layout_tokens() {
    assert_runs(
        "multiline-angles",
        r#"Box<
    a,
    b,
>: type =
    | Box {first: a, second: b}

id<
    a,
>: (x: a) -> a = x

main: () -> Result<
    Option<
        Int,
    >,
    IntErr,
> = Ok (id(
    Some 1,
))
"#,
        "Ok (Some 1)",
    );
}

#[test]
fn where_bounds_are_checked_at_instantiation_with_definition_span() {
    let path = temp(
        "bad-where",
        "positive<a>: (x: a) -> a where a <: Int = x\nmain: () -> Str = positive(\"x\")\n",
    );
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(err.contains("需要 `Str <: Int`"), "{err}");
    assert!(err.contains(&format!("--> {path}:2:19")), "{err}");
    assert!(err.contains(&format!("::: {path}:1:32")), "{err}");
    assert!(err.contains("这个约束来自泛型定义体"), "{err}");
}

#[test]
fn alias_and_opaque_have_ast_syntax_but_explicit_m9_diagnostic() {
    for (name, src, feature) in [
        (
            "alias",
            "Callback<a>: alias = (a) -> Int\n",
            "`alias` 透明类型同义",
        ),
        (
            "opaque",
            "Positive: opaque type = Int\n",
            "`opaque type` 表示隐藏",
        ),
    ] {
        let path = temp(name, &format!("{src}main: () -> Int = 0\n"));
        let out = eko(&["check", &path]);
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(1), "{err}");
        assert!(err.contains("error[E4001]"), "{err}");
        assert!(err.contains(feature), "{err}");
        assert!(!err.contains("I0001"), "{err}");
    }
}

#[test]
fn dim_and_variance_annotations_are_explicitly_rejected() {
    for (name, src, feature) in [
        ("dim", "Km: dim\n", "量纲仅是 design/proposals"),
        (
            "in",
            "Pair<in a>: type = {x: a}\n",
            "`in` / `out` 用户类型方差注解",
        ),
        (
            "out",
            "Pair<out a>: type = {x: a}\n",
            "`in` / `out` 用户类型方差注解",
        ),
    ] {
        let path = temp(name, &format!("{src}main: () -> Int = 0\n"));
        let out = eko(&["check", &path]);
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(1), "{err}");
        assert!(err.contains("error[E4001]"), "{err}");
        assert!(err.contains(feature), "{err}");
    }
}

#[test]
fn new_syntax_words_remain_contextual_identifiers() {
    assert_runs(
        "contextual-keywords",
        r#"main: () -> Str =
    alias := "a"
    out := "o"
    in := "i"
    where := "w"
    r: {out: Str} = {out: out}
    "{alias}{in}{where}{r.out}"
"#,
        "aiwo",
    );
}
