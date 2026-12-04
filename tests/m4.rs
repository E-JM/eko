//! M4 独立验收（PLAN M4）：和类型、模式匹配、`Option` / `Result` 与 `<-`、`~>` 效应、panic、
//! 索引 / 切片、内建容器自由函数、`Int.div` / `Int.rem`。全部走真正的 `eko` 二进制（`check` / `run`）。
//!
//! 断言口径（PLAN 8.2 / §10）：错误只断言**类别、关键词、位置**，不比较整段文案：
//! - 静态拒绝（非穷尽、不可达、模式 / 载荷错误、效应错误、`<-` 误用）是 `E3xxx`：
//!   不是 `E4001`“尚未支持”，也不是运行时错误，并且 `dump-bytecode` 拿不到任何代码（codegen 之前）；
//! - `/ 0`、`% 0`、正 / 负越界、`assert(False)`、`abort` 是 `E5xxx` 的 panic 用户诊断（`panic[E5002]`）：
//!   退出码 1、带 span，不是 `I0001` 内部错误，没有 Rust backtrace，也不产生 `Ok` / `Err`；
//! - 任何用户输入都不打印 `panicked` / `RUST_BACKTRACE` / `stack overflow` / `internal error`。
//!
//! 每个关键词组是“任一命中即可”：`&[&["穷尽", "覆盖"]]`。位置断言到主诊断所在行（`--> 路径:行:`）。
//! 显示规则以设计文件为准：tour.eko `test_char` 要求 `Ok 中`（构造器载荷按顶层规则，不加引号）。
//!
//! 清单之外、设计里有的三样（守卫、tuple 模式、记录模式的 `..`）单独放在 `extended_patterns_*`，
//! 失败不影响清单内用例的判定。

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

/// 每个用例一个独立临时文件；诊断里的 `--> 路径:行:列` 用它定位。
fn temp(name: &str, src: &str) -> String {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("eko-m4-{}-{n}-{name}.eko", std::process::id()));
    std::fs::write(&path, src).unwrap();
    path.to_str().unwrap().to_string()
}

/// 用户诊断的共同底线：退出码 1、stdout 为空、带位置的 `error[...]` / `panic[...]`，
/// 没有 `I0001` 内部错误与 backtrace。
fn assert_clean_user_error(out: &Output, path: &str, line: usize) -> String {
    let err = stderr(out);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert_eq!(stdout(out), "", "{err}");
    assert!(
        err.contains("error[E") || err.contains("panic[E"),
        "应当是带错误码的用户诊断：\n{err}"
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
        "internal error",
        "E4001",
    ] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }
    err
}

/// 每个关键词组至少命中一个。
fn assert_keywords(err: &str, groups: &[&[&str]]) {
    for group in groups {
        assert!(
            group.iter().any(|k| err.contains(k)),
            "缺少关键词之一 {group:?}：\n{err}"
        );
    }
}

/// 静态拒绝：类型 / 效应 / 模式诊断（`E3xxx`），codegen 之前——`check` / `run` 都不执行，
/// `dump-bytecode` 拿不到任何 chunk。
fn assert_static_error(name: &str, src: &str, line: usize, groups: &[&[&str]]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    let err = assert_clean_user_error(&out, &path, line);
    assert!(
        err.contains("error[E3"),
        "应当是类型 / 效应 / 模式类的静态诊断（E3xxx），而不是：\n{err}"
    );
    assert!(!err.contains("error[E5"), "不是运行时错误：\n{err}");
    assert_keywords(&err, groups);

    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert_eq!(stdout(&out), "", "{}", stderr(&out));

    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert!(
        !stdout(&out).contains("== fn"),
        "codegen 不应发生：\n{}",
        stdout(&out)
    );
}

/// panic：程序通过检查（panic 不是编译错误），运行时以退出码 1 结束，诊断是带 span 的
/// `E5xxx` 用户诊断（`panic[E5002]` 或 `error[E5xxx]`）；stdout 为空——没有被包装成
/// `Ok` / `Err`，也没有内部错误。
fn assert_panic(name: &str, src: &str, line: usize, groups: &[&[&str]]) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "会 panic 的程序应当通过检查：{}",
        stderr(&out)
    );
    let out = eko(&["run", &path]);
    let err = assert_clean_user_error(&out, &path, line);
    assert!(
        err.contains("panic[E5") || err.contains("error[E5"),
        "panic 应是运行时用户诊断（E5xxx）：\n{err}"
    );
    assert!(!err.contains("error[E3"), "不是编译错误：\n{err}");
    assert_keywords(&err, groups);
}

/// 正例：`eko run` 退出码 0、stdout 恰为 `expected` 加换行、stderr 为空。
fn assert_runs(name: &str, src: &str, expected: &str) {
    let path = temp(name, src);
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let printed = if expected.is_empty() {
        String::new()
    } else {
        format!("{expected}\n")
    };
    assert_eq!(stdout(&out), printed);
}

/// 正例：`eko check` 通过且无任何输出。
fn assert_checks(name: &str, src: &str) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "");
}

/// M5+ 的特性仍是明确的 `E4001`“尚未支持”，不是静默接受。
fn assert_unsupported(name: &str, src: &str) {
    let path = temp(name, src);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("error[E4001]"), "{err}");
    assert!(!err.contains("I0001") && !err.contains("panicked"), "{err}");
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
}

/// 畸形 / 越界的 M4 程序：必须是带位置的用户诊断，不能崩溃。
fn assert_rejected_cleanly(name: &str, src: &str) {
    let path = temp(name, src);
    for args in [vec!["check", &path], vec!["run", &path]] {
        let out = eko(&args);
        let err = stderr(&out);
        assert_eq!(out.status.code(), Some(1), "{name}: {err}");
        assert!(
            err.contains("error[E") && err.contains("--> "),
            "{name}: {err}"
        );
        assert_eq!(stdout(&out), "", "{name}: {err}");
        for marker in ["I0001", "panicked", "RUST_BACKTRACE", "stack overflow"] {
            assert!(!err.contains(marker), "{name}: `{marker}` in {err}");
        }
    }
}

const OUT_OF_BOUNDS: &[&str] = &["越界", "索引", "下标", "范围", "bounds", "range"];
const MAY_ABORT: &[&str] = &["中止", "~>"];
const EXHAUSTIVE: &[&str] = &["穷尽", "覆盖", "缺", "exhaustiv"];
const UNREACHABLE: &[&str] = &["不可达", "多余", "无法到达", "unreachab", "重复"];

// ---------------------------------------------------------------------------
// 示例
// ---------------------------------------------------------------------------

#[test]
fn m4_example_checks_silently_and_runs() {
    let out = eko(&["check", "examples/m4.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "");

    let out = eko(&["run", "examples/m4.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(
        stdout(&out),
        "25, 12, 6, Woof, I am Tom, Neigh, zero, big: 7, Some 40, None, Ok 2, Err DivByZero, \
         2, 0, 9, 4, 4, Some 4, None, Some 1, [4, 3, 2, 1], 中🙂, 🙂文, a中🙂文, [3, 4], [], 3\n"
    );
}

// ---------------------------------------------------------------------------
// 和类型、构造器、模式匹配、结构相等与显示
// ---------------------------------------------------------------------------

#[test]
fn sum_types_constructors_patterns_equality_and_display() {
    assert_runs(
        "sum-types",
        r#"// 和类型：type 声明、构造器、模式匹配、结构相等与显示
Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

Animal: type =
    | Dog String
    | Cat String
    | Horse

area: (s: Shape) -> Int =
    case s:
        Circle r    -> r * r
        Rect {w, h} -> w * h

// 记录模式字段要列全；_ 丢弃单个字段
width: (s: Shape) -> Int =
    case s:
        Circle r    -> r
        Rect {w, _} -> w

// 通配载荷
speak: (a: Animal) -> String =
    case a:
        Dog _  -> "Woof"
        Cat _  -> "Meow"
        Horse  -> "Neigh"

// 绑定载荷
pet: (a: Animal) -> String =
    case a:
        Dog name -> name
        Cat name -> name
        Horse    -> "no name"

shape: Shape = Rect {w: 3, h: 4}
dog: Animal = Dog "Tom"

main: () -> String =
    same: Bool = Rect {h: 4, w: 3} == shape
    other: Bool = Dog "Tom" != Cat "Tom"
    moved: Shape = Rect {w: 1 + 1, h: 2 * 2}
    cubed: Shape = Circle (2 * 3)
    ok_three: Result Int IntErr = Ok 3
    err_div: Result Int IntErr = Err DivByZero
    "{area(Circle 5)}, {area(shape)}, {width(shape)}, {width(Circle 9)}, {speak(dog)}, {speak(Cat "Kitty")}, {speak(Horse)}, {pet(dog)}, {pet(Horse)}, {same}, {other}, {shape}, {dog}, {cubed}, {moved}, {[Dog "a", Horse]}, {Circle 5 == Circle 5}, {Some 1 == Some 1}, {ok_three != err_div}, {[Some 1, None]}, {Some [1, 2]}, {Some (1, 2)}"
"#,
        "25, 12, 3, 9, Woof, Meow, Neigh, Tom, no name, True, True, \
         Rect {h: 4, w: 3}, Dog Tom, Circle 6, Rect {h: 4, w: 2}, [Dog a, Horse], True, \
         True, True, [Some 1, None], Some [1, 2], Some (1, 2)",
    );
}

#[test]
fn constructor_argument_is_one_atom_and_infix_stays_outside() {
    // 构造器应用吃一个原子：字面量 / 名字免括号，后缀链随原子，带中缀运算或本身是应用才括起来
    assert_runs(
        "ctor-atom",
        r#"Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

E: type =
    | Msg String

double: (x: Int) -> Int = x * 2

minus_one: (n: Int) -> Option Int = Some (n - 1)

pt: {x: Int, y: Int} = {x: 3, y: 4}

main: () -> String =
    n: Int = 10
    ok_nums: Result [Int] IntErr = Ok [1, 2]
    err_msg: Result Int E = Err (Msg "x")
    "{Circle (2 * 3)}, {Circle double(3)}, {Circle n}, {Circle pt.x}, {Rect {w: 1 + 1, h: 2 * 2}}, {Some (n - 1)}, {minus_one(5)}, {ok_nums}, {err_msg == err_msg}, {Some {v: n}}"
"#,
        "Circle 6, Circle 6, Circle 10, Circle 3, Rect {h: 4, w: 2}, Some 9, Some 4, \
         Ok [1, 2], True, Some {v: 10}",
    );

    // 运算归外层：`Some 1 + 2` 读作 `(Some 1) + 2`，`+` 的操作数不是 Int
    assert_static_error(
        "ctor-atom-infix",
        "main: () -> Int = Some 1 + 2\n",
        1,
        &[&["Int", "Option"]],
    );
}

#[test]
fn literal_binding_and_nested_patterns_run() {
    assert_runs(
        "literal-patterns",
        r#"// 字面量模式（Int / Char / String / Bool）与绑定模式；分支是多行块时最后一行是值
describe: (v: Int) -> String =
    case v:
        0 -> "zero"
        1 -> "one"
        _ -> "many"

bucket: (v: Int) -> String =
    case v:
        n ->
            doubled: Int = n * 2
            "got {doubled}"

glyph: (c: Char) -> String =
    case c:
        'a'  -> "A"
        '中' -> "zh"
        _    -> "other"

word: (s: String) -> String =
    case s:
        "eko"  -> "eko!"
        other  -> "<{other}>"

flag: (b: Bool) -> Int =
    case b:
        True  -> 1
        False -> 0

// 记录模式字段要列全；_ 丢弃
Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

sides: (s: Shape) -> Int =
    case s:
        Circle _    -> 0
        Rect {w, h} -> w + h

// 构造器模式里的字面量载荷
tag: (s: Shape) -> Int =
    case s:
        Circle 0 -> 100
        Circle r -> r
        Rect _   -> 200

// case 的分支体里再 case
nested: (s: Shape) -> Int =
    case s:
        Circle n ->
            case n:
                0 -> 2
                _ -> n
        Rect _ -> 3

// case 是表达式：可以直接做实参、拼接
main: () -> String =
    "{describe(0)}, {describe(1)}, {describe(7)}, {bucket(3)}, {glyph('a')}, {glyph('中')}, {glyph('z')}, {word("eko")}, {word("x")}, {flag(True)}, {flag(False)}, {sides(Circle 1)}, {sides(Rect {w: 2, h: 5})}, {tag(Circle 0)}, {tag(Circle 7)}, {tag(Rect {w: 1, h: 1})}, {nested(Circle 0)}, {nested(Circle 5)}, {nested(Rect {w: 1, h: 2})}"
"#,
        "zero, one, many, got 6, A, zh, other, eko!, <x>, 1, 0, 0, 7, \
         100, 7, 200, 2, 5, 3",
    );
}

#[test]
fn nested_case_and_nested_constructor_patterns_run() {
    assert_runs(
        "nested-patterns",
        r#"// case 的分支体里再 case；构造器模式里套构造器模式
E: type =
    | Msg String
    | Code Int

Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

classify: (s: Shape) -> String =
    case s:
        Circle n ->
            case n:
                0 -> "point"
                _ -> "circle {n}"
        Rect {w, h} -> if w == h: "square" else: "rect"

outer: (o: Option (Option E)) -> Int =
    case o:
        None            -> 0
        Some None       -> 1
        Some (Some (Msg _)) -> 2
        Some (Some (Code n)) -> n

pair: (r: Result (Option Int) IntErr) -> Int =
    case r:
        Err _        -> -1
        Ok None     -> 0
        Ok (Some v) -> v

main: () -> String =
    "{classify(Circle 0)}, {classify(Circle 3)}, {classify(Rect {w: 1, h: 1})}, {classify(Rect {w: 1, h: 2})}, {outer(None)}, {outer(Some None)}, {outer(Some (Some (Msg "x")))}, {outer(Some (Some (Code 7)))}, {pair(Err DivByZero)}, {pair(Ok None)}, {pair(Ok (Some 9))}"
"#,
        "point, circle 3, square, rect, 0, 1, 2, 7, -1, 0, 9",
    );
}

#[test]
fn extended_patterns_guards_tuples_and_rest_run() {
    // 清单之外、设计里有的三样：守卫（tour.eko describe）、tuple 模式（drop_third）、记录模式的 `..`（effects.eko Event.sender）
    assert_runs(
        "extended-patterns",
        r#"describe: (v: Int) -> String =
    case v:
        0          -> "zero"
        n if n > 5 -> "big: {n}"
        _          -> "other"

drop_third: (triple: (Int, Int, Int)) -> (Int, Int) =
    case triple:
        (x, y, _) -> (x, y)

Event: type =
    | Tick
    | Message {from: String, text: String, urgent: Bool}

sender: (e: Event) -> Option String =
    case e:
        Tick               -> None
        Message {from, ..} -> Some from

sum_pair: (p: (Int, Int)) -> Int =
    case p:
        (0, b) -> b
        (a, 0) -> a
        (a, b) -> a + b

main: () -> String =
    m: Event = Message {from: "eko", text: "hi", urgent: False}
    "{describe(0)}, {describe(7)}, {describe(5)}, {drop_third((1, 2, 3))}, {sender(m)}, {sender(Tick)}, {sum_pair((0, 5))}, {sum_pair((5, 0))}, {sum_pair((2, 3))}"
"#,
        "zero, big: 7, other, (1, 2), Some eko, None, 5, 5, 5",
    );
}

#[test]
fn function_payloads_reject_equality_and_interpolation_statically() {
    // 用户和类型的载荷在声明表里；不能因为它不在 SumType.args 就绕过 M3 的函数值限制。
    assert_unsupported(
        "sum-function-equality",
        "A: type =\n    | Box (Int) -> Int\nf: (g: (Int) -> Int) -> Bool = Box g == Box g\nmain: () -> Int = 0\n",
    );
    assert_unsupported(
        "sum-function-interpolation",
        "A: type =\n    | Box (Int) -> Int\nf: (g: (Int) -> Int) -> String = \"{Box g}\"\nmain: () -> Int = 0\n",
    );
}

#[test]
fn non_exhaustive_cases_are_rejected_before_codegen() {
    // 少了 Cat 与 Horse：诊断应点名缺失的构造器
    assert_static_error(
        "exhaustive-animal",
        r#"Animal: type =
    | Dog String
    | Cat String
    | Horse

speak: (a: Animal) -> String =
    case a:
        Dog _ -> "Woof"

main: () -> String = speak(Horse)
"#,
        7,
        &[EXHAUSTIVE, &["Cat"], &["Horse"]],
    );
    // Int 字面量模式没有 _ 收尾
    assert_static_error(
        "exhaustive-int",
        r#"f: (n: Int) -> Int =
    case n:
        0 -> 1
        1 -> 2

main: () -> Int = f(3)
"#,
        2,
        &[EXHAUSTIVE],
    );
    // Option 少了 None
    assert_static_error(
        "exhaustive-option",
        r#"g: (o: Option Int) -> Int =
    case o:
        Some v -> v

main: () -> Int = g(Some 1)
"#,
        2,
        &[EXHAUSTIVE, &["None"]],
    );
    // Result 少了 Err
    assert_static_error(
        "exhaustive-result",
        r#"h: (r: Result Int IntErr) -> Int =
    case r:
        Ok v -> v

main: () -> Int = h(Ok 1)
"#,
        2,
        &[EXHAUSTIVE, &["Err"]],
    );
    // 嵌套构造器必须展开检查：还缺 Some (Some _)。
    assert_static_error(
        "exhaustive-nested-option",
        "f: (o: Option (Option Int)) -> Int =\n    case o:\n        None -> 0\n        Some None -> 1\n\nmain: () -> Int = f(None)\n",
        2,
        &[EXHAUSTIVE, &["Some"]],
    );
    // 记录字段字面量只覆盖一个点，不覆盖整个 Rect。
    assert_static_error(
        "exhaustive-record-subpatterns",
        "Shape: type =\n    | Circle Int\n    | Rect {w: Int, h: Int}\n\nf: (s: Shape) -> Int =\n    case s:\n        Circle _ -> 0\n        Rect {w: 0, h: _} -> 1\n\nmain: () -> Int = f(Circle 1)\n",
        6,
        &[EXHAUSTIVE, &["Rect"]],
    );
}

#[test]
fn unreachable_branches_are_rejected_before_codegen() {
    // 全部变体已覆盖后的通配分支
    assert_static_error(
        "unreachable-wildcard",
        r#"Animal: type =
    | Dog String
    | Cat String
    | Horse

speak: (a: Animal) -> String =
    case a:
        Dog _  -> "Woof"
        Cat _  -> "Meow"
        Horse  -> "Neigh"
        _      -> "?"

main: () -> String = speak(Horse)
"#,
        11,
        &[UNREACHABLE],
    );
    // 同一构造器第二次出现
    assert_static_error(
        "unreachable-variant",
        r#"Animal: type =
    | Dog String
    | Cat String
    | Horse

f: (a: Animal) -> String =
    case a:
        Dog name -> name
        Dog _    -> "Woof"
        Cat _    -> "Meow"
        Horse    -> "Neigh"

main: () -> String = f(Horse)
"#,
        9,
        &[UNREACHABLE],
    );
    // 重复的字面量模式
    assert_static_error(
        "unreachable-literal",
        r#"g: (n: Int) -> Int =
    case n:
        0 -> 1
        0 -> 2
        _ -> 3

main: () -> Int = g(0)
"#,
        4,
        &[UNREACHABLE],
    );
    // 外层 Some _ 已覆盖所有内层形状，Some None 不可达。
    assert_static_error(
        "unreachable-nested-pattern",
        "f: (o: Option (Option Int)) -> Int =\n    case o:\n        Some _ -> 0\n        Some None -> 1\n        None -> 2\n\nmain: () -> Int = f(None)\n",
        4,
        &[UNREACHABLE],
    );
}

#[test]
fn pattern_type_and_payload_errors_are_rejected_before_codegen() {
    // 模式属于另一个类型：Int 上写 Some
    assert_static_error(
        "pattern-wrong-type",
        r#"f: (n: Int) -> Int =
    case n:
        Some v -> v
        _      -> 0

main: () -> Int = f(1)
"#,
        3,
        &[&["Int"], &["Option"]],
    );
    // 构造器模式缺载荷
    assert_static_error(
        "pattern-missing-payload",
        r#"Animal: type =
    | Dog String
    | Cat String
    | Horse

f: (a: Animal) -> String =
    case a:
        Dog -> "x"
        Cat _ -> "y"
        Horse -> "z"

main: () -> String = f(Horse)
"#,
        8,
        &[&["载荷", "参数", "实参", "String"]],
    );
    // 构造器模式载荷过多
    assert_static_error(
        "pattern-extra-payload",
        r#"Animal: type =
    | Dog String
    | Cat String
    | Horse

f: (a: Animal) -> String =
    case a:
        Dog _ -> "x"
        Cat a b -> a
        Horse -> "z"

main: () -> String = f(Horse)
"#,
        9,
        &[&["载荷", "参数", "实参"]],
    );
    // 载荷字面量类型不对：String 载荷写 Int 字面量
    assert_static_error(
        "pattern-payload-literal-type",
        r#"Animal: type =
    | Dog String
    | Cat String
    | Horse

f: (a: Animal) -> String =
    case a:
        Dog 5 -> "x"
        Cat _ -> "y"
        Horse -> "z"

main: () -> String = f(Horse)
"#,
        8,
        &[&["String"], &["Int"]],
    );
    // 单载荷构造器不是记录：不能套记录模式
    assert_static_error(
        "pattern-record-on-tuple-ctor",
        r#"Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

f: (s: Shape) -> Int =
    case s:
        Circle {r} -> r
        Rect {w, h} -> w + h

main: () -> Int = f(Circle 1)
"#,
        7,
        &[&["记录", "字段", "Int", "record"]],
    );
    // 记录模式缺字段
    assert_static_error(
        "pattern-record-missing-field",
        r#"Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

f: (s: Shape) -> Int =
    case s:
        Circle r -> r
        Rect {w} -> w

main: () -> Int = f(Rect {w: 1, h: 2})
"#,
        8,
        &[&["字段", "列全", "缺", "field"]],
    );
    // 记录模式有未知字段
    assert_static_error(
        "pattern-record-unknown-field",
        r#"Shape: type =
    | Circle Int
    | Rect {w: Int, h: Int}

f: (s: Shape) -> Int =
    case s:
        Circle r   -> r
        Rect {w, z} -> w

main: () -> Int = f(Rect {w: 1, h: 2})
"#,
        8,
        &[&["字段", "未知", "不存在", "field", "unknown"]],
    );
    // 字面量模式类型不对：String 上写 Int 字面量
    assert_static_error(
        "pattern-literal-type",
        r#"f: (s: String) -> Int =
    case s:
        0 -> 1
        _ -> 0

main: () -> Int = f("eko")
"#,
        3,
        &[&["String"], &["Int"]],
    );
}

// ---------------------------------------------------------------------------
// Option / Result 与 <-
// ---------------------------------------------------------------------------

#[test]
fn option_and_result_early_return() {
    assert_runs(
        "early-return",
        r#"// <- 只做 early-return：None / Err 则外层函数直接返回 None / 原 Err，后续不再执行
adult: (ages: [Int]) -> Option Int =
    age <- first(ages)
    if age < 18: None else: Some (age * 2)

chain: (xs: [Int], ys: [Int]) -> Option Int =
    a <- first(xs)
    b <- get(ys, 0)
    Some (a * 10 + b)

div_twice: (a: Int, b: Int, c: Int) -> Result Int IntErr =
    x <- Int.div(a, b)
    y <- Int.div(x, c)
    Ok (y + 1)

which_err: (a: Int, b: Int) -> Result Int IntErr =
    x <- Int.div(a, b)
    y <- Int.rem(x, b)
    Ok y

// Err 可以直接做块最后一行：这里最后一行本身是 Result
pass_through: (a: Int, b: Int) -> Result Int IntErr =
    x <- Int.div(a, b)
    Int.div(x, b)

// `_ <-` 丢弃 Ok 的值；`名字: 类型 <-` 带注解
ignore_ok: (a: Int, b: Int, c: Int) -> Result Int IntErr =
    _ <- Int.div(a, b)
    n: Int <- Int.rem(a, c)
    Ok n

// 体内的 <- 跳出的是整个函数，不只是所在块
in_branch: (xs: [Int], flag: Bool) -> Option Int =
    if flag:
        x <- first(xs)
        Some (x + 100)
    else:
        None

main: () -> String =
    a: Option Int = adult([20])
    b: Option Int = adult([7])
    c: Option Int = adult([])
    d: Option Int = chain([1, 2], [3])
    e: Option Int = chain([], [3])
    f: Option Int = chain([1], [])
    g: Result Int IntErr = div_twice(8, 2, 2)
    h: Result Int IntErr = div_twice(8, 0, 2)
    i: Result Int IntErr = div_twice(8, 8, 0)
    j: Result Int IntErr = which_err(7, 0)
    k: Result Int IntErr = which_err(7, 2)
    m: Result Int IntErr = pass_through(8, 2)
    n: Result Int IntErr = pass_through(8, 0)
    o: Result Int IntErr = pass_through(1, 2)
    p: Result Int IntErr = ignore_ok(7, 2, 0)
    q: Result Int IntErr = ignore_ok(7, 2, 2)
    r: Result Int IntErr = ignore_ok(7, 0, 2)
    s: Option Int = in_branch([5], True)
    t: Option Int = in_branch([5], False)
    u: Option Int = in_branch([], True)
    "{a}, {b}, {c}, {d}, {e}, {f}, {g}, {h}, {i}, {j}, {k}, {m}, {n}, {o}, {p}, {q}, {r}, {s}, {t}, {u}"
"#,
        "Some 40, None, None, Some 13, None, None, Ok 3, Err DivByZero, Err DivByZero, \
         Err DivByZero, Ok 1, Ok 2, Err DivByZero, Ok 0, Err RemByZero, Ok 1, Err DivByZero, \
         Some 105, None, None",
    );
}

#[test]
fn early_return_is_scoped_to_each_lambda_frame() {
    assert_runs(
        "early-return-lambda",
        "apply: (x: Int) -> Option Int =\n    f: (Int) -> Option Int = (n):\n        y <- get([n], n)\n        Some (y + 1)\n    f(x)\nmain: () -> String =\n    a: Option Int = apply(0)\n    b: Option Int = apply(1)\n    \"{a}, {b}, {get([9], 0)}\"\n",
        "Some 1, None, Some 9",
    );
}

#[test]
fn case_branches_preserve_tail_call_optimization() {
    assert_runs(
        "case-tail-call",
        "count: (n: Int, acc: Int) -> Int =\n    case n:\n        0 -> acc\n        _ -> count(n - 1, acc + 1)\nmain: () -> Int = count(1000000, 0)\n",
        "1000000",
    );
}

#[test]
fn result_branches_in_if_are_checked_against_the_return_type() {
    // errors.eko 的形状：两个分支各只给出一半类型，由声明的返回类型定
    assert_runs(
        "if-result-branches",
        r#"E: type =
    | Msg String

parse_age: (n: Int) -> Result Int E =
    if n < 0: Err (Msg "negative") else: Ok n

main: () -> String =
    "{parse_age(20)}, {parse_age(-1) == Err (Msg "negative")}, {parse_age(0) == Ok 0}"
"#,
        "Ok 20, True, True",
    );
}

#[test]
fn early_return_misuse_is_a_static_error() {
    // 外层函数不返回 Option / Result
    assert_static_error(
        "arrow-fn-not-option",
        "f: () -> Int =\n    x <- Some 1\n    x + 1\nmain: () -> Int = f()\n",
        2,
        &[&["Option", "Result"]],
    );
    // Result 进 Option：M4 没有跨错误类型转换（ok_or 是 UFCS，M6）
    assert_static_error(
        "arrow-result-into-option",
        "f: () -> Option Int =\n    x <- Int.div(1, 1)\n    Some x\nmain: () -> Option Int = f()\n",
        2,
        &[&["Option"], &["Result"]],
    );
    // Option 进 Result
    assert_static_error(
        "arrow-option-into-result",
        "f: () -> Result Int IntErr =\n    x <- Some 1\n    Ok x\nmain: () -> String = \"{f()}\"\n",
        2,
        &[&["Option"], &["Result"]],
    );
    // <- 的右边不是 Option / Result
    assert_static_error(
        "arrow-on-plain-value",
        "f: (x: Int) -> Option Int =\n    y <- x\n    Some y\nmain: () -> Option Int = f(1)\n",
        2,
        &[&["Option", "Result"], &["Int"]],
    );
    // 错误类型不同：M4 不做平铺（上行图在 M6），必须拒绝而不是静默放行
    assert_static_error(
        "arrow-error-type-mismatch",
        r#"Other: type =
    | Oops

f: () -> Result Int Other =
    x <- Int.div(1, 1)
    Ok x

main: () -> String = "{f()}"
"#,
        5,
        &[&["IntErr"], &["Other"]],
    );
}

// ---------------------------------------------------------------------------
// 效应：-> 与 ~>
// ---------------------------------------------------------------------------

#[test]
fn pure_functions_reject_aborting_operations() {
    let cases: &[(&str, &str)] = &[
        ("div", "f: (x: Int) -> Int = x / 2\nmain: () -> Int = 0\n"),
        (
            "rem",
            "f: (a: Int, b: Int) -> Int = a % b\nmain: () -> Int = 0\n",
        ),
        (
            "index",
            "f: (xs: [Int]) -> Int = xs[0]\nmain: () -> Int = 0\n",
        ),
        (
            "string-index",
            "f: (s: String) -> Char = s[0]\nmain: () -> Char = 'a'\n",
        ),
        (
            "abort",
            "f: (xs: [Int]) -> Int = abort(\"empty\")\nmain: () -> Int = 0\n",
        ),
        (
            "assert",
            "f: (b: Bool) -> () = assert(b)\nmain: () -> Int = 0\n",
        ),
        (
            "lambda-body",
            "f: (Int) -> Int = (x): x / 2\nmain: () -> Int = 0\n",
        ),
        (
            "aborting-parameter",
            "g: (f: (Int) ~> Int) -> Int = f(1)\nmain: () -> Int = 0\n",
        ),
        ("top-level-value", "x: Int = 1 / 0\nmain: () -> Int = x\n"),
        (
            "top-level-value-index",
            "c: Char = \"eko\"[9]\nmain: () -> Int = 0\n",
        ),
    ];
    for (name, src) in cases {
        assert_static_error(name, src, 1, &[MAY_ABORT]);
    }
    // 中止沿调用传播：half 是 ~>，-> 的调用方也被拒绝，错误落在调用方
    assert_static_error(
        "abort-propagates-through-calls",
        "half: (x: Int) ~> Int = x / 2\ncaller: (x: Int) -> Int = half(x)\nmain: () -> Int = caller(1)\n",
        2,
        &[MAY_ABORT],
    );
}

#[test]
fn aborting_arrow_positive() {
    let src = r#"// ~>：可能中止；调用它的函数也是 ~>。if 分支里的 abort 由外层返回类型定类型
half: (x: Int) ~> Int = x / 2

head: (xs: [Int]) ~> Int =
    if length(xs) == 0: abort("head of empty list") else: xs[0]

checked: (b: Bool) ~> () = assert(b)

// 孪生是 total 的 ->：-> 函数可以用 Int.div / get / 切片
pure_twins: (x: Int) -> String =
    nums: [Int] = [x, 0, -x]
    "{Int.div(x, 2)}, {get(nums, 1)}, {first(nums)}, {nums[1:]}, {reverse(nums)[-1:]}"

// 高阶：调用 ~> 参数的函数也是 ~>
apply_twice: (f: (Int) ~> Int, x: Int) ~> Int = f(f(x))

main: () ~> String =
    "{half(10)}, {head([7])}, {apply_twice(half, 8)}, {checked(True)}, {pure_twins(5)}"
"#;
    assert_checks("aborting-arrow-check", src);
    assert_runs(
        "aborting-arrow",
        src,
        "5, 7, 2, (), Ok 2, Some 0, Some 5, [0, -5], [5]",
    );
    assert_runs("assert-true", "main: () ~> () = assert(1 + 1 == 2)\n", "");
}

// ---------------------------------------------------------------------------
// panic
// ---------------------------------------------------------------------------

#[test]
fn panics_are_user_diagnostics_not_internal_errors_or_results() {
    let cases: &[(&str, &str, usize, &[&[&str]])] = &[
        ("div-zero", "main: () ~> Int = 1 / 0\n", 1, &[&["除", "zero", "为零"]]),
        (
            "rem-zero",
            "main: () ~> Int = 7 % 0\n",
            1,
            &[&["模", "余", "zero", "为零"]],
        ),
        ("index-past-end", "main: () ~> Int = [1, 2][2]\n", 1, &[OUT_OF_BOUNDS]),
        (
            "index-negative-past-start",
            "main: () ~> Int = [1, 2][-3]\n",
            1,
            &[OUT_OF_BOUNDS],
        ),
        (
            "string-index-past-end",
            "main: () ~> Char = \"eko\"[3]\n",
            1,
            &[OUT_OF_BOUNDS],
        ),
        (
            // 第 5 字节存在（串长 11 字节），第 5 个码点不存在：按字节检查会漏掉
            "string-index-past-code-points",
            "main: () ~> Char = \"a中🙂文\"[5]\n",
            1,
            &[OUT_OF_BOUNDS],
        ),
        (
            "string-index-negative-past-start",
            "main: () ~> Char = \"eko\"[-4]\n",
            1,
            &[OUT_OF_BOUNDS],
        ),
        (
            "assert-false",
            "main: () ~> () = assert(1 == 2)\n",
            1,
            &[&["断言", "assert"]],
        ),
        (
            "abort",
            "main: () ~> Int = abort(\"nothing left\")\n",
            1,
            &[&["nothing left"], &["中止", "abort", "panic"]],
        ),
        (
            "runtime-only",
            "main: () ~> Int = 10 / (1 - 1)\n",
            1,
            &[&["除", "zero", "为零"]],
        ),
        (
            "deep-call",
            "boom: (x: Int) ~> Int = x / 0\nmain: () ~> Int = boom(1)\n",
            1,
            &[&["除", "zero", "为零"]],
        ),
        (
            // <- 只接 Option / Result，panic 不是错误通道：xs[5] 仍是 panic，不是 Err
            "early-return-does-not-catch-panic",
            "f: (xs: [Int]) ~> Result Int IntErr =\n    _ <- Int.div(1, 1)\n    Ok (xs[5])\nmain: () ~> String = \"{f([1])}\"\n",
            3,
            &[OUT_OF_BOUNDS],
        ),
        (
            "abort-through-higher-order",
            "twice: (f: (Int) ~> Int, x: Int) ~> Int = f(f(x))\ndec: (x: Int) ~> Int = if x == 0: abort(\"bottom\") else: x - 1\nmain: () ~> Int = twice(dec, 1)\n",
            2,
            &[&["bottom"]],
        ),
    ];
    for (name, src, line, groups) in cases {
        assert_panic(name, src, *line, groups);
    }
}

// ---------------------------------------------------------------------------
// 容器自由函数、索引与切片
// ---------------------------------------------------------------------------

#[test]
fn container_free_functions_length_get_first_reverse() {
    assert_runs(
        "container-fns",
        r#"// 自由函数：length / get / first / reverse；get 是 [] 的 total 孪生，负下标与 [] 一致，
// 空容器与越界给 None；first 是 head 的孪生
lst: [Int] = [1, 2, 3, 4]
empty: [Int] = []
one: [String] = ["only"]

main: () -> String =
    a: Int = length(lst)
    b: Option Int = get(lst, 1)
    c: Option Int = get(lst, 4)
    d: Option Int = get(lst, -1)
    e: Option Int = get(lst, -4)
    f: Option Int = get(lst, -5)
    g: Option Int = first(lst)
    h: Option Int = first(empty)
    i: Option Int = get(empty, 0)
    j: Option Int = get(empty, -1)
    k: [Int] = reverse(lst)
    m: [Int] = reverse(empty)
    n: Option String = first(one)
    o: [Int] = reverse(reverse(lst))
    p: Option [Int] = get([[1], [2, 3]], 1)
    q: Option [Int] = first([[1], [2, 3]])
    "{a}, {b}, {c}, {d}, {e}, {f}, {g}, {h}, {i}, {j}, {k}, {m}, {n}, {o}, {length(empty)}, {length([[1], [2, 3]])}, {p}, {q}, {reverse([1])}, {get(one, -1)}"
"#,
        "4, Some 2, None, Some 4, Some 1, None, Some 1, None, None, None, [4, 3, 2, 1], [], \
         Some only, [1, 2, 3, 4], 0, 2, Some [2, 3], Some [1], [1], Some only",
    );
}

#[test]
fn more_list_builtins_from_tour_run() {
    // tour.eko 容器函数节的 Int 族：sum / max / min / last / contains（空表 max / min 是 None）
    assert_runs(
        "more-builtins",
        r#"main: () -> String =
    xs: [Int] = [3, 1, 2]
    empty: [Int] = []
    big: Int = 9223372036854775807
    "{sum(xs)}, {max(xs)}, {min(xs)}, {max(empty)}, {min(empty)}, {last(xs)}, {last(empty)}, {contains(xs, 2)}, {contains(xs, 9)}, {sum(empty)}, {sum([big])}"
"#,
        "6, Some 3, Some 1, None, None, Some 2, None, True, False, 0, 9223372036854775807",
    );
}

#[test]
fn string_indexing_and_get_use_code_points_not_bytes() {
    assert_runs(
        "string-code-points",
        r#"// "a中🙂文"：4 个码点、11 个字节；get 按码点，越界 / 空串给 None
s: String = "a中🙂文"

chars: () -> String =
    n: Int = length(s)
    "{n}, {get(s, 0)}, {get(s, 1)}, {get(s, 2)}, {get(s, 3)}, {get(s, -1)}, {get(s, -4)}, {get(s, 4)}, {get(s, -5)}, {get("", 0)}, {get("", -1)}, {get("eko", 1)}, {length("")}, {length("🙂")}, {get(s, 2) == Some '🙂'}"

// [] 中止，所以是 ~>；负下标与 get 一致
at: (s: String, i: Int) ~> Char = s[i]

eko0: () ~> Char = "eko"[0]

first_or: (xs: [Int], fallback: Int) ~> Int = if length(xs) == 0: abort("empty") else: xs[0]

main: () ~> String =
    "{chars()}; {at(s, 0)}, {at(s, 1)}, {at(s, 2)}, {at(s, 3)}, {at(s, -1)}, {at(s, -4)}, {s[2] == '🙂'}, {s[-1] == '文'}, {eko0()}, {s[2]}, {length(s) - 1}, {first_or([9], 0) == 9}"
"#,
        "4, Some a, Some 中, Some 🙂, Some 文, Some 文, Some a, None, None, None, None, \
         Some k, 0, 1, True; a, 中, 🙂, 文, 文, a, True, True, e, 🙂, 3, True",
    );
}

#[test]
fn slices_clamp_and_never_abort() {
    assert_runs(
        "slices",
        r#"// 切片两端 clamp、不中止（->）；负边界从末尾数；start > end 给空
lst: [Int] = [1, 2, 3, 4]
s: String = "a中🙂文"

slices: () -> String =
    a: String = s[1:3]
    b: String = s[-2:]
    c: String = s[0:100]
    d: String = s[2:1]
    e: String = "eko"[10:20]
    f: String = s[-100:1]
    g: [Int] = lst[1:3]
    h: [Int] = lst[-2:100]
    i: [Int] = lst[1:]
    j: [Int] = lst[3:1]
    k: [Int] = lst[10:20]
    m: [Int] = lst[-100:1]
    n: [Int] = reverse(lst)[1:3]
    o: [Int] = lst[:2]
    "[{a}], [{b}], [{c}], [{d}], [{e}], [{f}], {g}, {h}, {i}, {j}, {k}, {m}, {n}, {o}, {s[1:3] == "中🙂"}, {s[3:3] == ""}, {s[-3:-1] == "中🙂"}, {lst[0:0] == []}, {lst[4:] == []}, {lst[0:4] == lst}, {s[0:1] ++ s[1:3] ++ s[3:] == s}, {length(s[0:100])}, {length(s[2:1])}"

main: () -> String = slices()
"#,
        "[中🙂], [🙂文], [a中🙂文], [], [], [a], [2, 3], [3, 4], [2, 3, 4], [], [], [1], [3, 2], \
         [1, 2], True, True, True, True, True, True, True, 4, 0",
    );
}

// ---------------------------------------------------------------------------
// Int.div / Int.rem 与任意精度
// ---------------------------------------------------------------------------

#[test]
fn int_div_rem_twins_and_bigint_do_not_regress() {
    assert_runs(
        "int-twins",
        r#"// total 孪生：Int.div / Int.rem 返回 Result Int IntErr；IntErr 是 prelude 类型
factorial: (n: Int) -> Int = if n <= 1: 1 else: n * factorial(n - 1)

big: Int = 9223372036854775808

twins: () -> String =
    "{Int.div(7, 2)}, {Int.rem(7, 2)}, {Int.div(7, 0)}, {Int.rem(7, 0)}, {Int.div(0, 5)}, {Int.rem(0, 5)}, {Int.div(big, 2)}, {Int.rem(big, 7)}, {Int.div(7, 0) == Err DivByZero}, {Int.rem(7, 0) == Err RemByZero}, {Int.div(7, 0) != Err RemByZero}, {Int.div(7, 2) == Ok 3}, {Ok 3 == Int.div(7, 2)}, {[Ok 1, Err DivByZero] == [Int.div(3, 2), Int.div(1, 0)]}"

// / 与 % 对 BigInt 同样成立；负操作数只断言 (a / b) * b + a % b == a 这条恒等式
big_arith: () ~> String =
    a: Int = big * big
    b: Int = (big - 1) / 3
    c: Int = (big - 1) % 3
    "{a}, {b}, {c}, {factorial(25) / factorial(20)}, {factorial(25) % factorial(20)}, {big / -4}"

ident: (a: Int, b: Int) ~> Bool = (a / b) * b + a % b == a

main: () ~> String =
    "{twins()}; {big_arith()}; {ident(-7, 2)}, {ident(7, -2)}, {ident(-7, -2)}, {ident(0, 3)}, {ident(big, -5)}, {ident(big, big)}, {factorial(25)}"
"#,
        "Ok 3, Ok 1, Err DivByZero, Err RemByZero, Ok 0, Ok 0, Ok 4611686018427387904, Ok 1, \
         True, True, True, True, True, True; 85070591730234615865843651857942052864, \
         3074457345618258602, 1, 6375600, 0, -2305843009213693952; True, True, True, True, \
         True, True, 15511210043330985984000000",
    );
}

// ---------------------------------------------------------------------------
// M5+ 仍是明确排除项
// ---------------------------------------------------------------------------

#[test]
fn m5_and_later_features_remain_unsupported() {
    let cases: &[(&str, &str)] = &[
        // 用户泛型（M5）
        (
            "user-generic",
            "Tree: type a =\n    | Leaf\n    | Node {value: a}\nmain: () -> Int = 0\n",
        ),
        // newtype（M6）
        (
            "newtype",
            "Point: type = {x: Int, y: Int}\nmain: () -> Int = 0\n",
        ),
        // 方法声明 / UFCS（M6）
        (
            "method-decl",
            "Shape: type =\n    | Circle Int\n\nShape.area: (s: Shape) -> Int = 1\nmain: () -> Int = 0\n",
        ),
        (
            "ufcs",
            "f: (xs: [Int]) -> Int = xs.length()\nmain: () -> Int = 0\n",
        ),
        (
            "ufcs-map",
            "f: (xs: [Int]) -> [Int] = xs.map((x): x * 2)\nmain: () -> Int = 0\n",
        ),
        // `?` 效应（M7d）
        (
            "variable-arrow",
            "f: (g: () ?-> Int) -> Int = 1\nmain: () -> Int = 0\n",
        ),
        ("var", "f: () -> Int =\n    var x: Int = 0\n    x\nmain: () -> Int = f()\n"),
        // 幂、推断、测试
        ("pow", "f: (x: Int) ~> Int = x ^ 2\nmain: () -> Int = 0\n"),
        (
            "infer",
            "f: () -> Int =\n    x := 1\n    x\nmain: () -> Int = f()\n",
        ),
        (
            "test",
            "main: () -> Int = 0\ntest_x: test = assert(True)\n",
        ),
    ];
    for (name, src) in cases {
        assert_unsupported(name, src);
    }
    // 跨错误类型平铺（上行图，M6）：裸变体 `| IntErr` 必须被拒绝——
    // 不能当成一个叫 IntErr 的无载荷构造器静默接受；dict / set 仍不认识
    assert_rejected_cleanly(
        "bare-variant",
        "ParseErr: type =\n    | IntErr\n    | Negative Int\n\nmain: () -> Int = 0\n",
    );
    assert_rejected_cleanly("dict", "d: #{Int} = #{1, 2}\nmain: () -> Int = 0\n");
}

// ---------------------------------------------------------------------------
// 健壮性：畸形程序得到用户诊断，不是崩溃
// ---------------------------------------------------------------------------

#[test]
fn malformed_m4_programs_are_rejected_cleanly() {
    let cases: &[(&str, &str)] = &[
        ("case-no-branches", "main: () -> Int =\n    case 5:\n"),
        (
            "case-no-arrow",
            "main: () -> Int =\n    case 5:\n        _ 1\n",
        ),
        (
            "ctor-without-payload",
            "main: () -> Option Int = Some\n",
        ),
        ("none-with-payload", "main: () -> Option Int = None 1\n"),
        ("unknown-ctor", "main: () -> Option Int = Maybe 1\n"),
        (
            "unknown-ctor-pattern",
            "main: () -> Option Int =\n    case Some 1:\n        Maybe v -> v\n        None -> 0\n",
        ),
        (
            "unknown-payload-type",
            "A: type =\n    | B Missing\nmain: () -> Int = 0\n",
        ),
        (
            "duplicate-variant",
            "A: type =\n    | B\n    | B\nmain: () -> Int = 0\n",
        ),
        (
            "duplicate-type-name",
            "A: type =\n    | B\n\nA: () -> Int = 1\nmain: () -> Int = 0\n",
        ),
        (
            "lowercase-variant",
            "A: type =\n    | b\nmain: () -> Int = 0\n",
        ),
        (
            "ctor-as-pattern-value",
            "A: type =\n    | B\n\nf: (a: A) -> Int =\n    case a:\n        B -> B\nmain: () -> Int = 0\n",
        ),
        ("arrow-top-level", "x: Option Int <- Some 1\nmain: () -> Int = 0\n"),
        (
            "arrow-outside-block",
            "main: () -> Option Int = Some 1 <- Some 2\n",
        ),
        (
            "arrow-binding-reused",
            "f: () -> Option Int =\n    x <- Some 1\n    x <- Some 2\n    Some x\nmain: () -> Option Int = f()\n",
        ),
        (
            "option-type-args",
            "main: () -> Int =\n    o: Option = Some 1\n    0\n",
        ),
        (
            "result-one-arg",
            "main: () -> Int =\n    r: Result Int = Ok 1\n    0\n",
        ),
        (
            "slice-empty",
            "main: () -> Int =\n    xs: [Int] = [1]\n    xs[]\n",
        ),
        (
            // `A` 是类型不是构造器：模式位不能写类型名
            "type-name-as-pattern",
            "A: type =\n    | B\n\nf: (a: A) -> Int =\n    case a:\n        A -> 1\nmain: () -> Int = f(B)\n",
        ),
        (
            // `_` 不能做表达式
            "wildcard-as-expr",
            "main: () -> Int =\n    case 1:\n        _ -> _\n",
        ),
        (
            // 模式里绑定的名字不能与参数重名（现有 E2001 规则）
            "pattern-shadows-param",
            "f: (n: Int) -> Int =\n    case n:\n        n -> n\n        _ -> 0\nmain: () -> Int = f(1)\n",
        ),
    ];
    for (name, src) in cases {
        assert_rejected_cleanly(name, src);
    }
}
