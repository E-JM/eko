//! M7a 独立验收（PLAN M7a）：模块。
//!
//! 文件 = 模块，模块名 = 文件 stem；`import` 把被导入模块的顶层名带进作用域
//! （裸名 + `模块.名` 限定名），`main` / `test_*` 不导出，导入无环、不再导出，
//! 构造器与方法随类型所在模块走。
//!
//! 多文件用例写进同一个临时目录：`import b` 相对当前文件解析为 sibling `b.eko`。
//! 诊断路径一律用文件名字符串断言（如 `b.eko:2:`），不依赖 canonical 绝对路径前缀。

use std::path::PathBuf;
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

/// 一个临时项目目录：目录里每个 `.eko` 文件是一个模块，入口文件由测试指定。
struct Project {
    dir: PathBuf,
}

impl Project {
    fn new(name: &str, files: &[(&str, &str)]) -> Project {
        let n = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("eko-m7a-{}-{n}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for (file, src) in files {
            std::fs::write(dir.join(file), src).unwrap();
        }
        Project { dir }
    }

    /// 项目内某个文件的完整路径，作为 `check` / `run` / `dump-bytecode` 的参数。
    fn entry(&self, file: &str) -> String {
        self.dir.join(file).to_str().unwrap().to_string()
    }
}

/// 正例：`eko check` 通过且无任何输出。
fn assert_checks(project: &Project, entry: &str) {
    let path = project.entry(entry);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    assert_eq!(stderr(&out), "");
}

/// 正例：`eko run` 退出码 0、stdout 恰为 `expected` 加换行、stderr 为空。
fn assert_runs(project: &Project, entry: &str, expected: &str) {
    let path = project.entry(entry);
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), format!("{expected}\n"));
}

/// 失败检查的共同底线：`eko check` 退出码 1、stdout 为空、stderr 是带位置的用户诊断，
/// 诊断路径用 `file_marker`（文件名，不含 canonical 前缀）定位到正确的模块文件。
fn assert_fails(project: &Project, entry: &str, file_marker: &str, keywords: &[&str]) -> String {
    let path = project.entry(entry);
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(1), "{}", stderr(&out));
    assert_eq!(stdout(&out), "");
    let err = stderr(&out);
    for keyword in keywords {
        assert!(err.contains(keyword), "缺少 `{keyword}`：\n{err}");
    }
    if !file_marker.is_empty() {
        assert!(
            err.contains(file_marker),
            "诊断没有指向 `{file_marker}`：\n{err}"
        );
    }
    for marker in ["I0001", "panicked", "RUST_BACKTRACE"] {
        assert!(!err.contains(marker), "不应出现 `{marker}`：\n{err}");
    }
    err
}

// ---------------------------------------------------------------------------
// 1. 基本 import：裸函数 / 值与 module.fn 限定调用
// ---------------------------------------------------------------------------

#[test]
fn m7a_example_checks_and_runs() {
    let out = eko(&["check", "examples/m7a/main.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    let out = eko(&["run", "examples/m7a/main.eko"]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert_eq!(stderr(&out), "");
    assert_eq!(stdout(&out), "51\n");
}

#[test]
fn import_brings_bare_and_qualified_names_into_scope() {
    let project = Project::new(
        "basic",
        &[
            (
                "math.eko",
                "double: (x: Int) -> Int = x * 2\nanswer: Int = 42\n",
            ),
            (
                "main.eko",
                "import math\nmain: () -> Int = double(10) + math.double(1) + answer + math.answer\n",
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "106");

    // 多模块程序照常出字节码。
    let path = project.entry("main.eko");
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(stdout(&out).contains("== fn"), "{}", stdout(&out));
}

// ---------------------------------------------------------------------------
// 2. 跨模块类型：module.Type 注解、泛型函数、构造器表达式、module.Ctor 模式
// ---------------------------------------------------------------------------

#[test]
fn cross_module_types_generics_and_qualified_ctor_patterns() {
    let project = Project::new(
        "types",
        &[
            (
                "shapes.eko",
                r#"Shape: type =
    | Circle Int
    | Square Int
Shape.sides: (s: Shape) -> Int =
    case s:
        Circle _ -> 0
        Square _ -> 4
Box<a>: type = {value: a}
map_box<a, b>: (bx: Box<a>, f: (a) -> b) -> Box<b> = Box {value: f(bx.value)}
"#,
            ),
            (
                "main.eko",
                r#"import shapes
main: () -> Str =
    s: shapes.Shape = Circle 3
    b: shapes.Box<Int> = map_box(Box {value: 21}, (x): x * 2)
    n: Int = case s:
        shapes.Circle r -> r
        shapes.Square a -> a
    "{s.sides()}, {b.value}, {n}"
"#,
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "0, 42, 3");
}

// ---------------------------------------------------------------------------
// 3. 两个 import 带进同名裸名：用到才报 E2005，help 给限定名，限定后成功
// ---------------------------------------------------------------------------

#[test]
fn duplicate_bare_names_error_only_on_use_with_qualification_help() {
    let project = Project::new(
        "ambiguous",
        &[
            ("aa.eko", "value: Int = 1\n"),
            ("bb.eko", "value: Int = 2\n"),
            ("amb.eko", "import aa, bb\nmain: () -> Int = value\n"),
            ("quiet.eko", "import aa, bb\nmain: () -> Int = 7\n"),
            (
                "qual.eko",
                "import aa, bb\nmain: () -> Int = aa.value + bb.value\n",
            ),
        ],
    );

    // 用到歧义名才报错：错误点名两个模块来源，help 给出限定名写法。
    let err = assert_fails(
        &project,
        "amb.eko",
        "amb.eko",
        &["error[E2005]", "value", "aa", "bb"],
    );
    assert!(
        err.contains("aa.value") || err.contains("bb.value"),
        "help 应给出限定名写法：\n{err}"
    );
    // 静态错误在执行和代码生成之前停止。
    let path = project.entry("amb.eko");
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!stdout(&out).contains("== fn"), "{}", stdout(&out));

    // 只 import 不使用：同名不冲突。
    let path = project.entry("quiet.eko");
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    assert!(!stderr(&out).contains("E2005"), "{}", stderr(&out));

    // 写限定名后正常使用。
    assert_runs(&project, "qual.eko", "3");
}

// ---------------------------------------------------------------------------
// 4. main / test_* 不导出：非入口 main 不冲突、不执行
// ---------------------------------------------------------------------------

#[test]
fn entry_main_and_test_names_stay_private_to_their_module() {
    let project = Project::new(
        "entry",
        &[
            (
                "helper.eko",
                "main: () -> Int = 99\ntest_double: (n: Int) -> Int = n * 2\n",
            ),
            ("main.eko", "import helper\nmain: () -> Int = 1\n"),
            (
                "leak.eko",
                "import helper\nmain: () -> Int = test_double(1)\n",
            ),
        ],
    );

    // 被导入模块的 main 不与入口 main 冲突（无 E2001），入口只执行自己的 main。
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "1");

    // test_* 不导出：从别的模块引用是未定义名字。
    assert_fails(
        &project,
        "leak.eko",
        "leak.eko",
        &["error[E2002]", "test_double"],
    );
}

// ---------------------------------------------------------------------------
// 5. 导入环（自环 / 间接环）E2004；缺失 import 定位到写 import 的文件
// ---------------------------------------------------------------------------

#[test]
fn import_cycles_and_missing_modules_are_diagnosed_at_the_import() {
    // 自环：a import a。
    let project = Project::new(
        "self-cycle",
        &[("a.eko", "import a\nmain: () -> Int = 1\n")],
    );
    assert_fails(&project, "a.eko", "a.eko", &["error[E2004]", "a → a"]);

    // 间接环：a import b，b import a。
    let project = Project::new(
        "indirect-cycle",
        &[
            ("a.eko", "import b\nmain: () -> Int = 1\n"),
            ("b.eko", "import a\nvalue: Int = 1\n"),
        ],
    );
    assert_fails(&project, "a.eko", "a.eko", &["error[E2004]", "a → b → a"]);
    let path = project.entry("a.eko");
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");

    // 缺失模块：main import b，b import c（没有 c.eko）——错误落在 b.eko 的 import 名上。
    let project = Project::new(
        "missing",
        &[
            ("main.eko", "import b\nmain: () -> Int = 1\n"),
            ("b.eko", "import c\nvalue: Int = 1\n"),
        ],
    );
    assert_fails(
        &project,
        "main.eko",
        "b.eko:1:",
        &["error[E0001]", "无法加载模块", "`c`"],
    );
}

// ---------------------------------------------------------------------------
// 6. 被 import 文件里的类型错误 / 运行时 panic：诊断路径指向该文件
// ---------------------------------------------------------------------------

#[test]
fn diagnostics_inside_imported_files_point_at_that_file() {
    // 类型错误在被导入文件里：定位 lib.eko 第 2 行，且必须在执行前停止。
    let project = Project::new(
        "imported-type-error",
        &[
            (
                "lib.eko",
                "f: (x: Int) -> Int = x + 1\nbad: Int = f(True)\n",
            ),
            ("main.eko", "import lib\nmain: () -> Int = f(1)\n"),
        ],
    );
    assert_fails(&project, "main.eko", "lib.eko:2:", &["error[E3001]"]);
    let path = project.entry("main.eko");
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
    let out = eko(&["dump-bytecode", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!stdout(&out).contains("== fn"), "{}", stdout(&out));

    // 运行时 panic 发生在被导入文件里：panic 诊断定位 lib.eko 第 1 行。
    let project = Project::new(
        "imported-panic",
        &[
            ("lib.eko", "div: (a: Int, b: Int) ~> Int = a / b\n"),
            ("main.eko", "import lib\nmain: () ~> Int = div(1, 0)\n"),
        ],
    );
    let path = project.entry("main.eko");
    let out = eko(&["check", &path]);
    assert_eq!(out.status.code(), Some(0), "{}", stderr(&out));
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(stdout(&out), "");
    let err = stderr(&out);
    assert!(err.contains("panic[E5002]"), "{err}");
    assert!(
        err.contains("lib.eko:1:"),
        "panic 应定位到 lib.eko：\n{err}"
    );
    assert!(!err.contains("panicked") && !err.contains("I0001"), "{err}");
}

// ---------------------------------------------------------------------------
// 7. import 不再导出：root import b、b import c，root 不能直接用 c 的名字
// ---------------------------------------------------------------------------

#[test]
fn imports_are_not_reexported_to_dependents() {
    let project = Project::new(
        "transitive",
        &[
            ("c.eko", "value: Int = 7\n"),
            ("b.eko", "import c\nget: () -> Int = value\n"),
            ("main.eko", "import b\nmain: () -> Int = get()\n"),
            ("leak1.eko", "import b\nmain: () -> Int = c.value\n"),
            ("leak2.eko", "import b\nmain: () -> Int = value\n"),
        ],
    );

    // b 自己用 c 的名字没问题，b 的导出对 root 可见。
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "7");

    // 但 c 不是 root 的依赖：限定名与裸名都不可见。
    assert_fails(&project, "leak1.eko", "leak1.eko", &["error[E2002]", "`c`"]);
    assert_fails(
        &project,
        "leak2.eko",
        "leak2.eko",
        &["error[E2002]", "value"],
    );
}

// ---------------------------------------------------------------------------
// 8. diamond：b、c 都 import a，共享模块只加载一次，正常使用
// ---------------------------------------------------------------------------

#[test]
fn diamond_imports_load_the_shared_module_once() {
    let project = Project::new(
        "diamond",
        &[
            ("a.eko", "base: Int = 40\n"),
            ("b.eko", "import a\nfrom_b: () -> Int = base + 1\n"),
            ("c.eko", "import a\nfrom_c: () -> Int = base + 2\n"),
            (
                "main.eko",
                "import b, c\nmain: () -> Int = from_b() + from_c()\n",
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "83");
}

// ---------------------------------------------------------------------------
// 9. UFCS 跨模块：类型的方法随模块走，自由函数参与第 3 级 UFCS
// ---------------------------------------------------------------------------

#[test]
fn ufcs_methods_and_free_functions_cross_module_boundaries() {
    let project = Project::new(
        "ufcs",
        &[
            (
                "geom.eko",
                r#"Shape: type =
    | Circle Int
    | Square Int
Shape.sides: (s: Shape) -> Int =
    case s:
        Circle _ -> 0
        Square _ -> 4
double: (n: Int) -> Int = n * 2
"#,
            ),
            (
                "main.eko",
                r#"import geom
main: () -> Int =
    s: Shape = Square 5
    s.sides() + 21.double()
"#,
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "46");
}

#[test]
fn same_named_types_constructors_and_methods_keep_module_identity() {
    let project = Project::new(
        "same-names",
        &[
            (
                "aa.eko",
                "Shape: type =\n    | A Int\nShape.tag: (s: Shape) -> Int = 1\n",
            ),
            (
                "bb.eko",
                "Shape: type =\n    | B Int\nShape.tag: (s: Shape) -> Int = 2\n",
            ),
            (
                "main.eko",
                r#"import aa, bb
read_a: (x: aa.Shape) -> Int =
    case x:
        aa.A n -> n + x.tag()
read_b: (x: bb.Shape) -> Int =
    case x:
        bb.B n -> n + x.tag()
main: () -> Int = read_a(aa.A 10) + read_b(bb.B 20) + aa.Shape.tag(aa.A 0) + bb.Shape.tag(bb.B 0)
"#,
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "36");
}

#[test]
fn newtypes_and_error_flattening_cross_module_boundaries() {
    let project = Project::new(
        "newtype-errors",
        &[
            ("units.eko", "Meters: type = Int\n"),
            (
                "errors.eko",
                "BaseErr: type =\n    | Bad\nParseErr: type =\n    | BaseErr\n",
            ),
            (
                "main.eko",
                r#"import units, errors
length: () -> units.Meters =
    m: units.Meters = units.Meters (0 - 3)
    m.abs()
base: () -> Result<Int, BaseErr> = Err Bad
parsed: () -> Result<Int, ParseErr> =
    x <- base()
    Ok x
main: () -> Str = "{length()}, {parsed()}"
"#,
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "3, Err Bad");
}

#[test]
fn methods_must_belong_to_the_types_module() {
    let project = Project::new(
        "method-owner",
        &[
            ("geom.eko", "Shape: type =\n    | Circle Int\n"),
            (
                "main.eko",
                "import geom\nShape.size: (s: Shape) -> Int = 1\nmain: () -> Int = 0\n",
            ),
        ],
    );
    let err = assert_fails(
        &project,
        "main.eko",
        "main.eko:2:",
        &["必须属于同一模块", "跨模块扩展"],
    );
    assert!(err.contains("geom.eko:1:"), "{err}");
}

#[test]
fn qualified_prelude_names_require_no_fake_module_owner() {
    let project = Project::new(
        "prelude-owner",
        &[
            ("math.eko", "answer: Int = 42\n"),
            (
                "main.eko",
                "import math\nmain: () -> Option<Int> = math.None\n",
            ),
        ],
    );
    assert_fails(
        &project,
        "main.eko",
        "main.eko:2:",
        &["error[E2002]", "没有构造器 `None`"],
    );
}

#[test]
fn local_values_take_precedence_over_module_names() {
    let project = Project::new(
        "local-before-module",
        &[
            ("math.eko", "answer: Int = 42\n"),
            (
                "main.eko",
                r#"import math
record: () -> Int =
    math := {answer: 5}
    math.answer
local_abs: () -> Int =
    math := 0 - 5
    math.abs()
main: () -> Int = record() + local_abs() + math.answer
"#,
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "52");
}

#[test]
fn type_static_methods_win_over_same_named_file_stem() {
    let project = Project::new(
        "type-file-stem",
        &[(
            "Shape.eko",
            "Shape: type =\n    | Circle Int\nShape.tag: (s: Shape) -> Int = 7\nmain: () -> Int = Shape.tag(Circle 1)\n",
        )],
    );
    assert_checks(&project, "Shape.eko");
    assert_runs(&project, "Shape.eko", "7");
}

#[test]
fn imports_do_not_turn_nullary_variants_into_flatten_edges() {
    let project = Project::new(
        "variant-stability",
        &[
            ("aa.eko", "Wrapper: type =\n    | Wrap Int\n"),
            (
                "main.eko",
                r#"import aa
MyErr: type =
    | Wrapper
    | Other
f: (e: MyErr) -> Int =
    case e:
        Wrapper -> 1
        Other -> 2
main: () -> Int = f(Wrapper)
"#,
            ),
        ],
    );
    assert_checks(&project, "main.eko");
    assert_runs(&project, "main.eko", "1");
}

#[test]
fn qualified_ctor_argument_hints_match_unqualified_ctors() {
    let project = Project::new(
        "qualified-ctor-hints",
        &[
            ("geo.eko", "Shape: type =\n    | Circle Int\n"),
            (
                "main.eko",
                "import geo\nmain: () -> Shape = geo.Circle -1\n",
            ),
        ],
    );
    assert_fails(
        &project,
        "main.eko",
        "main.eko:2:",
        &["error[E1007]", "geo.Circle", "加括号"],
    );

    let project = Project::new(
        "qualified-ctor-if-hint",
        &[
            ("geo.eko", "Shape: type =\n    | Circle Int\n"),
            (
                "main.eko",
                "import geo\nmain: () -> Shape = geo.Circle if True: 1 else: 2\n",
            ),
        ],
    );
    assert_fails(
        &project,
        "main.eko",
        "main.eko:2:",
        &["error[E1007]", "geo.Circle", "加括号"],
    );
}

#[test]
fn missing_entry_diagnostic_points_at_the_root_module() {
    let project = Project::new(
        "missing-main",
        &[
            ("lib.eko", "answer: Int = 42\n"),
            ("main.eko", "import lib\nvalue: Int = answer\n"),
        ],
    );
    let path = project.entry("main.eko");
    let out = eko(&["run", &path]);
    assert_eq!(out.status.code(), Some(1));
    let err = stderr(&out);
    assert!(err.contains("error[E0003]"), "{err}");
    assert!(err.contains("main.eko:1:1"), "{err}");
    assert!(!err.contains("lib.eko:1:1"), "{err}");
}
