# eko

eko 是一门严格求值、不可变优先、静态类型的语言，以及它的 Rust 参考编译器。

仓库同时维护几类必须区分开的内容：

- **语言设计**：`design/`。这是当前设计规范，目标是直观、易学、好用的通用语言，采用统一静态参数、模块封装和结构化并发等新版规则。
- **编译器现状**：`spec/`、`src/`、`examples/` 和 `tests/`。当前实现已完成 M8 新版表面语法迁移与检查器拆分；Float、alias / opaque 语义、模块可见性过滤、extern、结构化并发、统一位置构造器的完整语义迁移，以及两级 UFCS 简化仍未实现。
- **推迟提案**：`design/proposals/`。量纲等非核心方案只作未来评估材料，不属于当前语言承诺或活跃实施路线。

设计文件不能通过今天的 `eko check` 不代表可以静默按旧语义解释；实现迁移顺序见 [PLAN.md](PLAN.md)，真实能力以 [spec/support.md](spec/support.md) 为准。

## 1. 设计语言

eko 的核心是：

1. **小型 ML 核心**：代数数据类型、模式匹配、HM 推断、proper tail calls、任意精度 `Int`；无载荷构造器写 `C`，位置载荷写 `C(...)`，命名载荷写 `C {...}`，声明、构造与模式同形。
2. **显式失败边界**：可预期失败使用 `Option` / `Result`；panic 只表示程序错误，普通函数边界不可捕获。
3. **单向 newtype 上行**：牌子运行时擦除，表示上行与错误平铺共用一张多父上行图。
4. **不可变数据协变**：内建 list、tuple、record 字段、`Option` / `Result` 协变；函数参数逆变、返回协变；`var` / cell 与自定义泛型不变，第一版不暴露 `in` / `out`。
5. **能力与效应**：`->`、`~>`、`!->`、`!~>` 描述 world / panic，高阶函数使用受限 `?` 效应多态；`->` 不承诺终止。
6. **结构化并发**：任务捕获和结果由深层 `Share` 约束保护，作用域负责取消与回收，`join` 幂等，输出顺序确定。

量纲索引保留为[推迟提案](design/proposals/README.md)，不属于当前核心。普通领域身份优先使用 newtype / opaque type。

一个使用当前设计语法的例子：

```eko
Position: type = {
    x: Float,
    y: Float,
}

distance: (a: Position, b: Position) -> Float =
    dx := a.x - b.x
    dy := a.y - b.y
    (dx^2 + dy^2).sqrt()

main: (o: Out) !-> () =
    a := Position {x: 0.0, y: 0.0}
    b := Position {x: 60.0, y: 80.0}
    o.println("{distance(a, b)}")
```

### 1.1 静态声明总览

```eko
UserId: type = Int                      // newtype：UserId <: Int
PositiveInt: opaque type = Int          // 表示只在定义模块可见
Callback<a>: alias = (a) -> Int         // 普通透明类型同义

Tree<a>: type =                         // 泛型和类型
    | Leaf
    | Node {left: Tree<a>, value: a, right: Tree<a>}

Reading<a>: type = {                    // 普通泛型
    value: Float,
    source: a,
}

id<a>: (x: a) -> a = x                  // 显式静态参数
```

所有静态类型应用统一写 `<...>`：`Option<Int>`、`Result<Int, AppErr>`、`Tree<Int>`。`[a]` 保留为 list 简写；`Float` / `Int` 不带静态索引。

位置构造器统一使用 `Some(value)`、`Err(Negative(n))`，变体声明对应写 `| Some(a)`；无载荷构造器仍写 `None`，记录构造器仍写 `Point {...}`。带载荷构造器可作为一等函数值，例如 `xs.map(Some)`；tuple 的单一载荷写 `Ok((n, p))`，与多位置参数 `C(n, p)` 明确区分。完整规则见 `design/README.md` 2.1.1。

### 1.2 不变的设计边界

- `x.f()` 只查字段和类型上行闭包中显式声明的方法；自由函数只写 `f(x)`，标准库容器 / 字符串方法是明确的 owner 方法，不使用自由函数兜底。
- 合一只处理类型等式；上行只发生在检查位、错误平铺、相等 / 比较和 UFCS 等明确规定的位置。
- 多父上行图中，多个上界必须做共同实例可满足性检查，不能因为两个上界互不上行就断言矛盾。
- 公开函数写全签名和约束；实现体里的推断不能无声改变模块 API。
- 自定义泛型不变；第一版不提供 `in` / `out`，也不要求用户理解方差标注。
- `Int` / `Float` 不携带量纲索引；单位、金额和 ID 等领域身份使用 newtype / opaque type。
- `Eq`、`Hash`、`Show`、`Share` 初版是编译器内建约束，不引入通用 typeclass。
- RRB、RC、移动 / 不移动 GC、引用环处理是运行时实现选择，不写成语言语义。
- 不加入一般依赖类型、任意类型级计算、完整 effect row、全局 `var`、类继承或宏系统。

## 2. 仓库结构

```text
design/                 当前语言设计与综合示例
  README.md             设计总纲：规范语法、效应、模块和并发
  tour.eko              基础语言巡览
  core.eko              数值、持久化数据、Str、dict / set 与求值语义
  types.eko             静态参数、newtype / alias / opaque、上行、方差、约束、UFCS
  effects.eko           效应、var 闭包、<- 与资源
  errors.eko            错误 ADT、平铺与分组匹配
  extern.eko            FFI 信任边界与能力
  thread.eko            结构化并发与测试能力
  json.eko              严格 JSON 示例
  todo.eko              JSON 持久化 + REPL 示例
  proposals/            非核心推迟提案（当前包含量纲）

spec/                   编译器当前实现子集，不是新版设计规范
  grammar.md            当前 parser 接受的 M8 文法与迁移期双读规则
  mvp.md                M0–M8 实现行为与限制
  support.md            当前真实能力矩阵

src/                    Rust 编译器与 VM
examples/               当前编译器可运行的 M8 语法示例
tests/                  单元测试、CLI 验收和一致性测试来源
M8_PROGRESS.md          M8 实施进度与验收记录
PLAN.md                 从当前实现迁移到当前设计的路线图
NOTES.md                尚未决定或明确推迟的事项
```

## 3. 阅读顺序

1. [design/README.md](design/README.md)：先读规范总纲。
2. [design/tour.eko](design/tour.eko) 与 [design/core.eko](design/core.eko)：基础语法和语义。
3. [design/types.eko](design/types.eko)：类型、上行、方差与约束。
4. [design/effects.eko](design/effects.eko)、[design/errors.eko](design/errors.eko)：效应、错误与资源。
5. [design/extern.eko](design/extern.eko)、[design/thread.eko](design/thread.eko)：FFI、能力和结构化并发。
6. [design/json.eko](design/json.eko)、[design/todo.eko](design/todo.eko)：综合程序。
7. [design/proposals/](design/proposals/)：推迟提案，仅供讨论，不属于当前规范阅读路径。
8. [NOTES.md](NOTES.md)：推迟项；[PLAN.md](PLAN.md)：实施顺序。

## 4. 当前编译器（M0–M8）

当前 `src/` 已打通源码 → 字节码 → VM，包含：

- 任意精度 `Int`、基础结构数据、词法闭包和尾调用优化；
- 和类型、模式匹配、`Option` / `Result`、`<-` early return 和独立 panic；
- HM 类型变量、let 泛化、用户泛型和返回类型推断；
- 泛型 newtype、表示上行、旧式方差推断、错误平铺、旧式三级 UFCS 和 `with`；
- 文件模块、固定效应、`Out` / `In` / `Fs` / `File` 能力；
- 局部 `var`、共享 cell 闭包和单 `?` 效应多态；
- 统一 `<...>` 静态参数、`Str`、`where`、尾随逗号和新插值规则；
- 按推断、上行、约束、效应、UFCS 和模式检查拆分的检查器。

当前规范写法是 `Tree<a>`、`Option<Int>`。旧式 `Tree: type a`、`Option Int`、隐式泛型签名和 `String` 仅在 M8 迁移期双读并产生 `warning[E1010]`，M9 删除。`pub` 目前只进入 AST，`alias` / `opaque type` 只完成解析并明确报未实现；旧实现中的用户类型方差推断仍暂时保留，改为新版自定义泛型不变属于 M9。构造器仍保持 M4 的 0 / 1 载荷与原子前缀实现，单个 `C(x)` 虽可作为括号原子被接受，新版变体声明、多位置载荷、一等构造器、显示形式及旧前缀拒绝尚未完成；`examples/` 因而继续使用当前实现语法。Float、extern、结构化任务和完整 `eko test` 能力仍待实施；量纲没有活跃实施阶段。

## 5. 构建与测试

```bash
cargo build
cargo test
cargo fmt --check
cargo clippy -- -D warnings
```

运行当前编译器示例：

```bash
cargo run -- check examples/mvp.eko
cargo run -- run examples/mvp.eko
cargo run -- run examples/functions.eko
cargo run -- run examples/data.eko
cargo run -- run examples/m4.eko
cargo run -- run examples/m5.eko
cargo run -- run examples/m6.eko
cargo run -- run examples/m7a/main.eko
cargo run -- run examples/m7b/main.eko
cargo run -- run examples/m7b/io.eko
cargo run -- run examples/m7c.eko
cargo run -- run examples/m7d.eko
```

CLI 约定：

- `eko check` 只检查，不执行；
- `eko run` 只运行入口模块的 `main`；
- 尚未支持的特性必须明确诊断，不能静默换成其他语义；
- 用户源码错误、panic 和编译器内部错误使用不同诊断类别。

## 6. 文档与一致性纪律

- 语言语义以 `design/` 为准，当前实现行为以 `spec/` 为准，两者不得互相冒充。
- `NOTES.md` 只记录未决项和明确推迟项；已经决定的内容写回 `design/`。
- 每条“检查器会说”必须最终转成指定原因、位置和严重级别的一致性测试。
- 实现发现矛盾时先保存最小 `.eko` 复现，再区分编译器 bug、规格歧义或设计矛盾。
- 新语义必须同时有正例和反例；不能为了通过示例而削弱 panic、能力、资源或 `Share` 边界。
- 当前设计文件已迁移到新版语法，因此在对应里程碑完成前，不要求、也不应该被旧 parser 接受。
