# eko 设计笔记

eko 的语言设计草案。`design/` 下的十一个 `.eko` 文件是十一个模块（文件 = 模块，见 tour.eko 模块节），各自带 `main` 和 `test`；除 todo.eko import json.eko 外互不 import，独立可读；是模块了，所以重名没关系。

一句话：`~>` 是 panic 通道，不是错误通道——给前置条件被违反（`/ 0`、越界、`assert`），预期失败一律 `-> Result`（json.eko 是范本）。

## 仓库结构

- `design/` — 语言设计：11 个 `.eko` 文件，见 [design/README.md](design/README.md)
- `spec/` — 编译器当前子集：范围、文法、特性支持矩阵
- `src/` — Rust 编译器
- `tests/` — 单元测试、端到端验收、一致性测试来源
- `examples/` — 可运行的 `.eko` 示例
- `PLAN.md` — 编译器实施计划与里程碑
- `NOTES.md` — 未决项与提案

## 阅读顺序

1. [tour.eko](design/tour.eko) — 语言巡览：模块、绑定、类型、函数、容器、运算与索引、Char 与 String、控制流。
2. [core.eko](design/core.eko) — 语言保证与 stdlib 孪生：TCO、任意精度 `Int`、持久化 list、String 表示、内存模型（RC、不移动）、traverse。
3. [types.eko](design/types.eko) — 类型细则：参数位、签名省略、newtype 与上行图、协变、UFCS。
4. [effects.eko](design/effects.eko) — 效应系统：七种箭头、闭包与 var、`<-`、文件 I/O 与资源。
5. [errors.eko](design/errors.eko) — 错误：和类型、只平铺、按组匹配、stdlib 错误类型（替 prelude 声明）。
6. [extern.eko](design/extern.eko) — FFI 与能力：extern 承诺、`!` 必有来源、不透明能力。
7. [thread.eko](design/thread.eko) — 并发与测试能力：两层并行、`spawn` / `join`、`Test`。
8. [units.eko](design/units.eko) — 量纲：opt-in，不用量纲的代码不多写一个字符。
9. [json.eko](design/json.eko) — JSON：和类型承载值、递归下降解析（全程 `->`）、序列化；todo.eko 的地基，可单独复用。
10. [todo.eko](design/todo.eko) — 完整示例：JSON 持久化 + 交互 REPL，把前面的模块拼成一个小程序。
11. [trip.eko](design/trip.eko) — 第二个完整小程序：量纲自驾账本，只用 units.eko 的规则。

## 约定

- `// ---- 标题` 是章节分隔；文件头的"结构"行是目录。
- 文件 I/O 与资源管理归 effects.eko；`<-` 本身在那里，跨错误类型归 errors.eko；tour 不重复这些。
- stdlib 类型是 prelude（tour.eko 模块节）：错误类型在 errors.eko、运行时能力类型在 extern.eko 替 prelude 声明一遍，别的模块直接用，不再声明。
- `test_x: test = body` ≡ `test_x: (t: Test) !~> () = body`：测试可中止（`assert` 即断言）与写状态，能力从 `t` 拿（Test 见 thread.eko）。
- 文件顺序：章节 -> `main` -> `test_*`，测试在 `main` 后、收尾整个文件。`main` 作为入口编译时它就是入口，否则忽略。只演示测试覆盖不到的部分：I/O、打印格式、能力装配。
- `NOTES.md` 记录未决项与提案，已决定的写回 `design/*.eko`。引它用节标题（「推迟清单」「String 表示」），不用节号——节号随插入漂移。
- 量纲的门槛：领域库（物理、货币、trip.eko）公开函数的参数类型写全，调用方照抄就能过，返回类型可省；只有 stdlib 和通用库写量纲变量 `u`（units.eko 用户泛型节）。不用量纲的代码不碰 `<>`——`Float` 就是 `Float<1>`。

## 编译器（M0–M7）

`src/` 是 Rust 写的编译器，目前已打通源码 → 字节码 → VM：任意精度 `Int`、基础值与结构数据、函数值 / 词法闭包 / 尾调用优化、和类型与模式匹配、`Option` / `Result`、中止与世界效应、`<-` early return、容器自由函数、负下标和按码点的 String 索引 / 切片。M5 实现 HM 类型变量与合一、let 泛化 / 实例化、`:=`、返回类型省略、lambda 推断，以及与内建泛型统一的用户泛型 `Tree a` / `Pair a b`；泛型在运行时擦除。M6 加入泛型 newtype、上行图、方差、带约束的泛型实例化、错误平铺、三级 UFCS 与保牌子 `with`。M7a 加入文件模块、直接 import、裸名与限定名、使用点歧义、导入环检测、跨模块类型 / 构造器 / UFCS、根模块入口和可达 `test_*` 收集；多文件诊断与运行时错误都定位到定义文件。M7b 加入完整固定效应检查、过宽箭头 `E3012` 警告、不透明 `Out` / `In` / `Fs` 根能力和 `File` 资源能力；入口按类型注入能力，持有能力不染色，调用才传播 `!`。`Out.println`、`In.readline`、`Fs.open` / `with_open`、`File.read` / `write` / `with` 已可用，普通 IO 失败走 `Option` / `FsErr`，资源回调的 Ok / Err 路径都会关闭文件。`/ 0`、越界、`assert(False)` 与 `abort` 走独立的 `panic[E5002]`，不会伪装成 `Err`。M7c 加入局部 `var`、重新赋值、共享 cell 闭包与相应纯性检查：reader 创建纯、调用 `!->`，writer 创建与调用都 `!->`。M7d 加入 `?` 效应多态、scheme 效应实例化、共享回调效应并集与嵌套 HOF 组合。`test` 糖、`eko test`、extern 与 spawn 仍按 PLAN 的 M9 排除。范围与明确排除项见 `spec/mvp.md`，特性状态见 `spec/support.md`，文法见 `spec/grammar.md`。

```bash
cargo build
cargo run -- check examples/mvp.eko       # 只检查，不执行
cargo run -- run examples/mvp.eko         # double(21) → 42
cargo run -- run examples/functions.eko   # 函数值 / 闭包 / TCO → 1000000
cargo run -- run examples/data.eko        # 数据 / Char / 插值 / 持久化 ++
cargo run -- run examples/m4.eko          # 和类型 / case / Option / Result / <- / panic 效应
cargo run -- run examples/m5.eko          # HM 推断 / 高阶泛型 / Tree / Pair
cargo run -- run examples/m6.eko          # newtype / 上行与方差 / 错误平铺 / UFCS
cargo run -- run examples/m7a/main.eko    # 多模块 / 限定构造器 / 跨模块 UFCS
cargo run -- run examples/m7b/main.eko    # 固定效应 / Out 根能力 / println
cargo run -- run examples/m7b/io.eko      # 从 stdin 读路径，经 In / Fs 读取文件
cargo run -- run examples/m7c.eko         # 局部 var / 共享 cell / 持久化快照
cargo run -- run examples/m7d.eko         # ? 效应多态 / 嵌套 HOF / 能力
cargo test                                # 单元测试 + 端到端 CLI 测试
cargo fmt --check && cargo clippy -- -D warnings
```

尚未支持的特性给 `E4001` 诊断，不会静默按别的语义执行；`design/` 下 11 个设计文件都还不能通过 `eko check`，它们的“检查器会说”与 `test_*` 登记在 `tests/conformance/README.md`，随里程碑转成一致性测试。
