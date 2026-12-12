//! M5 独立验收（PLAN M5）：HM 推断与用户泛型。全部走真正的 `eko` 二进制（`check` / `run`），
//! 与 `tests/m4.rs` 同一套断言口径：错误只断言**类别、关键词、位置**，不比较整段文案。
//!
//! - 静态拒绝（occurs check、rigid 变量、类型参数个数、未绑定类型变量、模糊的 `[]` / `None` /
//!   裸构造器、构造器与模式错误、不健全的多态递归）是 `E3xxx`，诊断指到约束所在的源码
//!   （主位置 + 相关标签），不是 `E4001`“尚未支持”，也不是内部错误；
//! - 正例 `eko run` 退出码 0、stdout 恰为期望值、stderr 为空。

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
    let path = std::env::temp_dir().join(format!("eko-m5-{}-{n}-{name}.eko", std::process::id()));
    std::fs::write(&path, src).unwrap();
    path.to_str().unwrap().to_string()
}

/// 静态拒绝：`E3xxx`、退出码 1、主诊断在 `line` 行、关键词组命中、没有内部错误与 backtrace。
fn assert_static_error(name: &str, src: &str, line: usize, groups: &[&[&str]]) -> String {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(stdout(&out), "", "{err}");
    assert!(
        err.contains("error[E3"),
        "应当是类型类静态诊断（E3xxx），而不是：\n{err}"
    );
    assert!(
        err.contains(&format!("--> {path}:{line}:")),
        "主诊断应指向第 {line} 行：\n{err}"
    );
    for marker in [
        "I0001",
        "panicked",
        "RUST_BACKTRACE",
        "stack overflow",
        "E4001",
    ] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }
    for group in groups {
        assert!(
            group.iter().any(|k| err.contains(k)),
            "缺少关键词之一 {group:?}：\n{err}"
        );
    }
    // run 同样拒绝且不执行
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    err
}

/// 正例：`eko run` 退出码 0、stdout 恰为 `expected` 加换行、stderr 为空。
fn assert_runs(name: &str, src: &str, expected: &str) {
    let path = temp(name, src);
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), format!("{expected}\n"));
}

const TREE: &str =
    "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: a, right: Tree<a>}\n";

// ---------------------------------------------------------------------------
// 示例
// ---------------------------------------------------------------------------

#[test]
fn m5_example_checks_silently_and_runs() {
    let out = eko(&["check", "examples/m5.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let out = eko(&["run", "examples/m5.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(
        stdout(&out),
        "1 two 42 4 21 120 True True, [2, 3, 4], 10, 3, [1, 2, 3], \
         Pair {first: \"one\", second: 1}, Some (Ok 4), Err RemByZero, None, Some b\n"
    );
}

// ---------------------------------------------------------------------------
// 正例：id 多态复用、局部 let 泛化、lambda 推断、省略返回、递归、高阶、泛型类型
// ---------------------------------------------------------------------------

#[test]
fn id_is_polymorphic_and_lambdas_infer() {
    assert_runs(
        "id-poly",
        r#"// 签名里的 a 在定义体内 rigid；每个调用点各自实例化
id<a>: (x: a) -> a = x
apply<a, b>: (f: (a) -> b, x: a) -> b = f(x)
main: () -> Str =
    // 局部 := 泛化：同一个 inc 既是 (Int) -> Int 又是 (Str) -> Str
    inc := (x): x
    k := (x): (y): x
    applied := ((x): x)(3)
    "{id(1)} {id("s")} {id(id)(True)} {apply((n): n * 2, 21)} {apply(id, [1])} {k(1)("two")} {inc(2)} {inc("b")} {applied}"
"#,
        "1 s True 42 [1] 1 2 b 3",
    );
}

#[test]
fn omitted_return_types_direct_and_mutual_recursion_in_any_order() {
    assert_runs(
        "recursion",
        r#"// main 先写：检查按依赖 SCC 的拓扑顺序，诊断仍按源码顺序
main: () -> Str = "{fact(5)}, {even(10)}, {odd(7)}, {len([1, 2, 3])}, {swap(swap((1, 2)))}"
fact: (n: Int) = if n <= 1: 1 else: n * fact(n - 1)
even: (n: Int) = if n == 0: True else: odd(n - 1)
odd: (n: Int) = if n == 0: False else: even(n - 1)
len<a>: (xs: [a]) -> Int =
    case get(xs, 0):
        None -> 0
        Some _ -> 1 + len(xs[1:])
swap<a, b>: (p: (a, b)) -> (b, a) =
    case p:
        (x, y) -> (y, x)
"#,
        "120, True, True, 3, (1, 2)",
    );
    // 泛型的相互递归：显式签名的类型变量在 SCC 内按引用实例化
    assert_runs(
        "generic-mutual",
        r#"main: () -> Str = "{f(1)}, {g("s")}"
f<a>: (x: a) -> a = if True: x else: g(x)
g<b>: (y: b) -> b = if True: y else: f(y)
"#,
        "1, s",
    );
}

#[test]
fn higher_order_map_and_fold_with_user_functions() {
    assert_runs(
        "map-fold",
        r#"map<a, b>: (xs: [a], f: (a) -> b) =
    case get(xs, 0):
        None     -> []
        Some head -> [f(head)] ++ map(xs[1:], f)
fold<a, b>: (xs: [a], init: b, f: (b, a) -> b) =
    case get(xs, 0):
        None     -> init
        Some head -> fold(xs[1:], f(init, head), f)
sum: (xs: [Int]) -> Int = fold(xs, 0, (acc, n): acc + n)
main: () -> Str =
    "{map([1, 2, 3], (n): n * 2)}, {map(["a"], (s): s ++ "!")}, {sum([1, 2, 3, 4])}, {fold([1, 2], ":", (acc, n): acc ++ "{n}")}"
"#,
        "[2, 4, 6], [\"a!\"], 10, :12",
    );
}

#[test]
fn generic_types_end_to_end() {
    assert_runs(
        "tree-pair",
        r#"Pair<a, b>: type =
    | Pair {first: a, second: b}
Tree<a>: type =
    | Leaf
    | Node {left: Tree<a>, value: a, right: Tree<a>}
swap<a, b>: (p: Pair<a, b>) -> Pair<b, a> =
    case p:
        Pair {first, second} -> Pair {first: second, second: first}
size<a>: (t: Tree<a>) -> Int =
    case t:
        Leaf                  -> 0
        Node {left, _, right} -> 1 + size(left) + size(right)
values<a>: (t: Tree<a>) -> [a] =
    case t:
        Leaf -> []
        Node {left, value, right} -> values(left) ++ [value] ++ values(right)
main: () -> Str =
    t: Tree<Int> = Node {left: Leaf, value: 1, right: Node {left: Leaf, value: 2, right: Leaf}}
    s: Tree<Str> = Node {left: Leaf, value: "a", right: Leaf}
    o: Tree<Option<Int>> = Node {left: Leaf, value: None, right: Leaf}
    p := swap(Pair {first: 1, second: "one"})
    q := case p:
        Pair {first, ..} -> first
    "{size(t)}, {size(s)}, {size(o)}, {p}, {q}, {values(t)}, {values(s)}, {values(o)}"
"#,
        "2, 1, 1, Pair {first: \"one\", second: 1}, one, [1, 2], [\"a\"], [None]",
    );
}

#[test]
fn option_and_result_nest_with_user_generics() {
    assert_runs(
        "nested",
        r#"safe_half: (n: Int) -> Result<Int, IntErr> =
    half <- Int.div(n, 2)
    if half * 2 == n: Ok half else: Err RemByZero
first_ok<a>: (xs: [Result<a, IntErr>]) -> Option<a> =
    case get(xs, 0):
        None -> None
        Some r ->
            case r:
                Ok v    -> Some v
                Err _   -> None
main: () -> Str =
    x: Option<Result<Int, IntErr>> = Some (safe_half(8))
    y: [Option<Int>] = [Some 1, None, Some 2]
    z: Result<Option<Int>, IntErr> = Ok None
    errs: [Result<Int, IntErr>] = [Err DivByZero]
    "{x}, {y}, {z}, {first_ok([Ok 1])}, {first_ok(errs)}, {[Some (Some 1), None]}"
"#,
        "Some (Ok 4), [Some 1, None, Some 2], Ok None, Some 1, None, [Some (Some 1), None]",
    );
}

// ---------------------------------------------------------------------------
// 负例：诊断指到约束源码
// ---------------------------------------------------------------------------

#[test]
fn occurs_check_names_the_constraint_not_variable_numbers() {
    let err = assert_static_error(
        "occurs",
        "f := (x): x(x)\nmain: () -> Int = 0\n",
        1,
        &[&["无限"], &["E3001"]],
    );
    assert!(err.contains("1:13"), "主位置在作为实参的 x 上：\n{err}");
    assert!(err.contains("1:11"), "标签指到引入变量的调用：\n{err}");
    assert!(!err.contains("TVar") && !err.contains("?0"), "{err}");
    // 递归函数体里的无限类型：`[f(n - 1)]` 要求返回类型含自身
    assert_static_error(
        "occurs-recursion",
        "f: (n: Int) = if n == 0: [] else: [f(n - 1)]\nmain: () -> Int = 0\n",
        1,
        &[&["无限"]],
    );
}

#[test]
fn rigid_type_variables_are_fixed_inside_the_definition() {
    // M6：定义体里的运算变成随方案保存的 `a <: Int`，不是把 rigid 直接单态化。
    let out = eko(&[
        "check",
        &temp(
            "rigid-bound",
            "id<a>: (x: a) -> a = x + 1\nmain: () -> Int = 0\n",
        ),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_static_error(
        "rigid-bound-violation",
        "id<a>: (x: a) -> a = x + 1\nmain: () -> Str = id(\"x\")\n",
        2,
        &[&["约束"], &["Str"], &["Int"]],
    );
    // 两个不同的类型变量不能互换
    let err = assert_static_error(
        "rigid-two",
        "f<a, b>: (x: a, y: b) -> a = y\nmain: () -> Int = 0\n",
        1,
        &[&["`a`"], &["`b`"]],
    );
    assert!(err.contains(":::"), "两个声明位置都作标签：\n{err}");
    // 不健全的多态递归：显式签名允许按签名实例化，但返回类型里的 rigid 不能变成 [a]
    assert_static_error(
        "poly-recursion",
        "f<a, b>: (x: a) -> (a, b) = (x, f([x]))\nmain: () -> Int = 0\n",
        1,
        &[&["`b`"], &["[a]"]],
    );
}

#[test]
fn type_argument_arity_is_checked() {
    assert_static_error(
        "arity-none",
        &format!("{TREE}a: Tree = Leaf\nmain: () -> Int = 0\n"),
        4,
        &[&["Tree", "1 个类型参数"], &["E3002"]],
    );
    assert_static_error(
        "arity-two",
        &format!("{TREE}a: Tree<Int, Int> = Leaf\nmain: () -> Int = 0\n"),
        4,
        &[&["Tree", "得到 2"], &["E3002"]],
    );
    assert_static_error(
        "arity-non-generic",
        "Shape: type =\n    | Circle Int\na: Shape<Int> = Circle 1\nmain: () -> Int = 0\n",
        3,
        &[&["Shape", "不接受类型参数"]],
    );
    // 注解已报错后右边的裸构造器不再级联 E3007
    let err = assert_static_error(
        "arity-no-cascade",
        &format!("{TREE}a: Tree = Leaf\nmain: () -> Int = 0\n"),
        4,
        &[],
    );
    assert_eq!(err.matches("error[E").count(), 1, "{err}");
}

#[test]
fn unbound_type_variables_get_a_clear_diagnostic() {
    // 类型声明的载荷里只能用它自己的参数
    let err = assert_static_error(
        "unbound-payload",
        "Tree<a>: type =\n    | Leaf\n    | Node {left: Tree<a>, value: b, right: Tree<a>}\nmain: () -> Int = 0\n",
        3,
        &[&["未绑定的类型变量 `b`"], &["E3002"], &["`a`"]],
    );
    assert!(err.contains("3:35"), "指到 b：\n{err}");
    // 局部注解不能凭空引入类型变量
    assert_static_error(
        "unbound-local",
        "f: (x: Int) -> Int =\n    y: a = 1\n    y\nmain: () -> Int = 0\n",
        2,
        &[&["未绑定的类型变量 `a`"], &["E3002"]],
    );
    // 签名里的裸小写名字是类型变量，不是未绑定
    let path = temp(
        "sig-var",
        "f<b>: (x: b) -> Int = 1\nmain: () -> Int = f(1)\n",
    );
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
}

#[test]
fn ambiguous_empty_literals_ask_for_annotations() {
    // 顶层 empty := [] / naked None：E3007 指到字面量
    let err = assert_static_error(
        "empty-list",
        "empty := []\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["空 list"], &["[]"], &["注解"]],
    );
    assert!(err.contains("1:10"), "{err}");
    assert_static_error(
        "naked-none",
        "x := None\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["None"], &["注解"]],
    );
    assert_static_error(
        "length-empty",
        "main: () -> Int =\n    n := length([])\n    n\n",
        2,
        &[&["E3007"], &["空 list"]],
    );
    // `[] == []` 只报一次；f([]) / size(Leaf) 的元素类型没有任何东西能定
    let err = assert_static_error(
        "eq-empty",
        "main: () -> Bool = [] == []\n",
        1,
        &[&["E3007"]],
    );
    assert_eq!(err.matches("error[E").count(), 1, "{err}");
    assert_static_error(
        "ctor-param",
        &format!("{TREE}size<a>: (t: Tree<a>) -> Int = 0\nmain: () -> Int = size(Leaf)\n"),
        5,
        &[&["E3007"], &["Leaf"], &["Tree<a>"]],
    );
    // 省略返回类型的函数体里也是：不能盲目生成 ∀a. [a] 的返回类型
    assert_static_error(
        "omitted-ambiguous",
        "f: (b: Bool) = if b: [] else: []\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["空 list"]],
    );
}

#[test]
fn constrained_empty_literals_are_fine() {
    // 泛型函数内已受签名约束的 [] / None，以及由另一侧、参数、返回类型定下的字面量：不报
    let path = temp(
        "constrained",
        r#"f<a>: (xs: [a]) -> [a] = xs ++ []
g<a>: (o: Option<a>) -> Option<a> = if True: None else: o
h: () -> Option<Int> = if True: None else: Some 1
k: () -> Result<Int, IntErr> = if True: Ok 1 else: Err DivByZero
m: (xs: [Int]) -> Bool = xs == []
n: () -> Option<Int> =
    x <- first([])
    Some x
p := (x): if True: [] else: [x]
main: () -> Str =
    none: Option<Int> = None
    "{f([1])}, {g(none)}, {h()}, {k()}, {m([])}, {n()}, {p([1])}, {p(["a"])}"
"#,
    );
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "[1], None, None, Ok 1, True, None, [], []\n");
}

#[test]
fn constructor_and_pattern_errors_on_generic_types() {
    // 裸 `Some` / 带载荷的构造器当值用
    assert_static_error(
        "ctor-bare",
        "main: () -> Int =\n    f := Some\n    0\n",
        2,
        &[&["E3003"], &["Some", "1 个参数"]],
    );
    // 空构造器不能带实参
    assert_static_error(
        "ctor-extra-arg",
        &format!("{TREE}t: Tree<Int> = Leaf 1\nmain: () -> Int = 0\n"),
        4,
        &[&["E3003"], &["Leaf", "需要 0 个参数"]],
    );
    // 记录载荷缺字段
    assert_static_error(
        "ctor-missing-field",
        &format!("{TREE}t: Tree<Int> = Node {{left: Leaf, value: 1}}\nmain: () -> Int = 0\n"),
        4,
        &[&["E3001"], &["缺少字段", "right"]],
    );
    // 类型参数按应用点替换：Tree<Str> 的 value 是 Str，不能与 Int 比较
    assert_static_error(
        "payload-substituted",
        &format!("{TREE}f: (t: Tree<Str>) -> Bool =\n    case t:\n        Leaf -> False\n        Node {{value, ..}} -> value == 1\nmain: () -> Int = 0\n"),
        7,
        &[&["E3001"], &["Str"], &["Int"]],
    );
    // 模式错误：空构造器写载荷、缺字段、构造器不属于被匹配值的类型
    assert_static_error(
        "pattern-wild-payload",
        &format!("{TREE}f<a>: (t: Tree<a>) -> Int =\n    case t:\n        Leaf _ -> 0\n        Node {{left, _, right}} -> 1\nmain: () -> Int = 0\n"),
        6,
        &[&["E3003"], &["Leaf"]],
    );
    assert_static_error(
        "pattern-missing-field",
        &format!("{TREE}f<a>: (t: Tree<a>) -> Int =\n    case t:\n        Leaf -> 0\n        Node {{left}} -> 1\nmain: () -> Int = 0\n"),
        7,
        &[&["E3001"], &["缺少字段", "value"]],
    );
    assert_static_error(
        "pattern-wrong-ctor",
        &format!("{TREE}f<a>: (t: Tree<a>) -> Int =\n    case t:\n        Some x -> 0\n        Leaf -> 1\nmain: () -> Int = 0\n"),
        6,
        &[&["E3001"], &["Some"], &["Option"], &["Tree"]],
    );
    // 不穷尽：递归类型要点名 Node
    let err = assert_static_error(
        "pattern-non-exhaustive",
        &format!(
            "{TREE}f<a>: (t: Tree<a>) -> Int =\n    case t:\n        Leaf -> 0\nmain: () -> Int = 0\n"
        ),
        5,
        &[&["E3008"], &["穷尽"], &["Node"]],
    );
    assert!(!err.contains("stack overflow"), "{err}");
}

#[test]
fn generic_functions_are_checked_at_every_instantiation() {
    // 调用点按实参实例化：同一个 f 在 Int 与 Str 上都对，在 Bool 上错
    let path = temp(
        "instantiation",
        r#"f<a>: (xs: [a]) ~> a = xs[0]
main: () ~> Str = "{f([1])}, {f(["a"])}"
"#,
    );
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "1, a\n");
    assert_static_error(
        "instantiation-mismatch",
        "f<a>: (xs: [a]) ~> a = xs[0]\nmain: () -> Int = f([1]) ++ f([\"a\"])\n",
        2,
        &[&["E3001"], &["Int"], &["Str"]],
    );
    // 签名里的两个 a 是同一个：参数与返回类型要一致
    assert_static_error(
        "same-variable",
        "apply<a>: (f: (a) -> a, x: a) -> a = f(x)\nmain: () -> Int = apply((n): n * 2, \"s\")\n",
        2,
        &[&["E3001"]],
    );
}

#[test]
fn generic_values_cannot_bypass_function_equality_or_display_rules() {
    assert_static_error(
        "generic-equality",
        "eq<a>: (x: a, y: a) -> Bool = x == y\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["函数"], &["泛型"]],
    );
    assert_static_error(
        "generic-nested-equality",
        "eq<a>: (x: a) -> Bool = [x] == [x]\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["函数"]],
    );
    assert_static_error(
        "generic-contains",
        "has<a>: (xs: [a], x: a) -> Bool = contains(xs, x)\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["函数"]],
    );
    assert_static_error(
        "generic-interpolation",
        "show<a>: (x: a) -> Str = \"{x}\"\nmain: () -> Int = 0\n",
        1,
        &[&["E3007"], &["函数"], &["泛型"]],
    );
}

#[test]
fn diagnostics_point_at_the_constraint_in_source_order() {
    // 源码顺序 main 在前、错误在后面的声明里：诊断仍按源码顺序，位置正确
    let path = temp(
        "order",
        "main: () -> Int = f(\"s\")\nf: (x: Int) -> Int = \"t\"\n",
    );
    let out = eko(&["check", &path]);
    let err = stderr(&out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    let first = err.find(":1:").expect("first diagnostic on line 1");
    let second = err.find(":2:").expect("second diagnostic on line 2");
    assert!(first < second, "{err}");
    assert_eq!(err.matches("error[E3001]").count(), 2, "{err}");
}
