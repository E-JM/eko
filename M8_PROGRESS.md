# M8 实施进度表

对应 `PLAN.md` 的 **M8 — 新版表面语法迁移与检查器拆分**。

状态标记：`[ ]` 未开始，`[~]` 进行中，`[x]` 已完成并验证。

## 0. 基线

- [x] 运行 `cargo test`、`cargo fmt --check`、`cargo clippy -- -D warnings`，记录迁移前状态。
- [x] 确认 M0–M7 示例的检查与运行回归可作为新旧语法差分基线。

## 1. 检查器纯拆分

- [x] 将 `src/check.rs` 拆成 `check/`、`infer/`、`subtype/`、`constraints/`、`effects/`、`ufcs/` 等职责模块。
- [x] 保持 `check_with_hints` 接口、检查顺序、诊断、Span 和运行语义不变。
- [x] 每轮提取后运行相关测试；本阶段不实现 M9 的共同上界求解或新方差规则。

## 2. AST 与新版声明语法

- [x] AST 增加静态类型参数、可见性、where 约束和 alias / opaque 声明类别。
- [x] parser 接受 `Tree<a>: type`、`id<a>: ...`、`Option<Int>`、`Result<Int, AppErr>` 及限定泛型。
- [x] parser 接受 `Name: alias = T`、`Name: opaque type = T`；checker 对未落地语义给出明确诊断。
- [x] 支持 `where`，保留声明、约束和类型的稳定 Span。
- [x] 明确拒绝 `dim` 与 `in` / `out` 方差注解，不静默改写语义。
- [x] 旧泛型声明、旧类型应用和旧隐式泛型函数在迁移期双读并给弃用 warning。

## 3. 其他表面语法

- [x] 新文本类型名为 `Str`；`String` 暂作带弃用 warning 的兼容入口，运行时表示不变。
- [x] 多行逗号分隔构造接受尾随逗号，覆盖类型、表达式和模式中的相应列表。
- [x] 未转义 `{` 一律开始插值，支持 `"{ name }"`；字面 `{` 使用 `\{`。
- [x] 未闭合插值、嵌套插值和嵌套括号保持稳定的用户诊断与深度保护。

## 4. 测试与示例迁移

- [x] 为静态参数、嵌套类型实参、where 和 Span 增加 parser / checker 回归。
- [x] 为 alias / opaque 的解析及未实现诊断、`dim` / `in` / `out` 的拒绝增加负例。
- [x] 为新旧语法 warning、尾随逗号和新插值增加正负例与运行测试。
- [x] 将 `examples/` 和既有正例迁移到新版语法，仅保留专门的旧语法兼容测试。
- [x] 验证 M0–M7 正例的新语法运行结果与迁移前一致。

## 5. 文档与质量门槛

- [x] 更新 `spec/grammar.md`，只描述当前实际文法和迁移期兼容规则。
- [x] 更新 `spec/mvp.md` 与 `spec/support.md`，区分 parser 接受和语义已支持。
- [x] 全部验收后更新 `PLAN.md` 的 M8 状态。
- [x] `cargo fmt --check` 通过。
- [x] `cargo test` 通过。
- [x] `cargo clippy -- -D warnings` 通过。

## 实施日志

- 已创建进度表；开始建立迁移前基线。
- 基线通过：331 个测试全部成功，`cargo fmt --check` 与 `cargo clippy -- -D warnings` 均通过。开始检查器纯拆分。
- 检查器拆分为 `check/`、`check/infer/`、`check/subtype/`、`check/constraints/`、`check/effects/`、`check/ufcs/`、`check/pattern/`；独立基线副本逐函数比对无逻辑差异，331 个测试通过。
- 完成统一静态参数、显式 `where`、`pub` AST、alias / opaque AST 与 M9 未实现诊断；`String` 和旧泛型双读使用 `warning[E1010]`。
- 完成 `Str`、新插值、所有逗号列表的尾随逗号以及多行 `<...>` 布局处理；新词保持上下文关键字，兼容既有 `alias` / `out` 等标识符。
- `examples/` 与既有测试全部迁移；新增 `tests/m8.rs` 9 个专项测试及 parser AST / Span 回归。
- 更新 `README.md`、`spec/grammar.md`、`spec/mvp.md`、`spec/support.md`，未把 M9 语义提前标成已支持。
- 最终验收：344 个测试全部通过，`cargo fmt --check` 与 `cargo clippy -- -D warnings` 通过；M8 完成。
