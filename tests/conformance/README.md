# 一致性测试来源登记

PLAN 8.2：现有 `.eko` 文件里每条“检查器会说”至少对应一个测试，每个 `test_*` 是语言一致性用例。
MVP 子集还跑不了这些文件（见 `spec/support.md`），先把来源登记在这里，随里程碑逐条转成测试：

| 来源 | 内容 | 转化到 |
|---|---|---|
| `design/tour.eko` 各节 + `test_*` | 绑定、类型、函数、容器、运算与索引、Char 与 String、控制流 | M1–M3：`src/parser.rs`、`src/check.rs`、`src/vm.rs` 的单元测试 |
| `design/tour.eko` 模块节、`design/todo.eko` `import json` | 文件模块、裸名 / 限定名、使用点歧义、导入环、入口与测试归属、构造器和方法归属 | M7a：`tests/m7a.rs`、`src/module.rs` 与 `src/driver.rs` 的收集测试；链接名检查随 M9 extern 接入 |
| `design/core.eko` `test_tco` `test_bignum` | 尾递归保证、任意精度 | M2：`ints_are_arbitrary_precision`；M3a：`tail_calls_reuse_the_frame` |
| `design/core.eko` `test_build`、持久化 list 节 | `++` 不修改原 list、数据值跨尾调用传递 | M3b：`list_concat_is_persistent`、`data_flows_through_closures_and_tail_calls`、`tco_with_data_beyond_depth_limit_and_data_thunk_caches_once` |
| `design/core.eko` 孪生节 | `/` `%` `[]` 的 total 孪生 | M4 |
| `design/types.eko` “检查器会说”与声明顺序节 | `==` 两边互不上行、参数类型不符、裸 lambda 不是 newtype、`var` 装不回、混合字面量、后声明类型 / 值的不同规则 | M6：`tests/m6.rs`（`var` 负例仍归 M7c）；另覆盖 `test_newtype` / `test_upcast` / `test_ufcs` 的可运行核心 |
| `design/effects.eko` “检查器会说” | 13 条效应 / `?` / `var` / 资源诊断，6 条警告 | M4、M7 |
| `design/errors.eko` | 和类型、只平铺、按组匹配 | M4；M6：`flattened_errors_*`、`typed_group_patterns_*`、`ordinary_constructors_*` 与 UFCS 组合子测试 |
| `design/extern.eko` | 三条信任边界 | M9 |
| `design/thread.eko` | 结构化并发、测试能力 | M9 |
| `design/units.eko`、`design/trip.eko` | 量纲 | M8 |
| `design/json.eko`、`design/todo.eko` | 综合程序 | 最终验收 |

规则（PLAN 8.2）：错误示例必须因**指定原因**失败（断言错误码与位置，不是“任意错误”）；
警告示例产生警告但继续编译；“通过”示例必须编译并执行；不能只断言“编译器返回了错误”。

## 现在就能跑的子集

`examples/mvp.eko` 与 `examples/bignum.eko` 是从设计里抽出来的最小片段：
`double(21) == 42`（`design/types.eko` `test_arrow_omit`）、`big + 1 == 9223372036854775808`（`design/core.eko` `test_bignum`）。
`examples/functions.eko` 覆盖 M3a：`apply((n): n * 2, 21) == 42` 与 `apply_to`（`design/types.eko` 参数位）、
函数类型值绑定、闭包捕获与 `count_down(1000000, 0)` 的真尾调用（`design/core.eko` 尾递归保证）。
`examples/data.eko` 覆盖 M3b：tuple / list / record、Char 码点比较、字符串插值、String / list `++`、
结构相等，以及数据值经过闭包、记录字段与尾调用；对应 CLI 端到端测试与各层单元测试。

`examples/m6.eko` 与 `tests/m6.rs` 覆盖 M6：`Meters` / `Feet` / `Op`、泛型 newtype、
表示边和裸变体边、用户方差与函数参数安全、随 scheme 传播的约束、`<-` 错误平铺、
类型分组及穷尽性、UFCS 候选与警告、`abs` 保牌子、list 高阶组合子和保牌子 `with`。
原 `design/types.eko` / `design/errors.eko` 文件仍含 `Out`、`test`、dict 等后续特性，因此这里验收的是
逐条提取的语义用例，不宣称两个完整设计文件已经通过。

`examples/m7a/` 与 `tests/m7a.rs` 覆盖 M7a：直接 import、裸名和限定名、使用点歧义、不再导出、
导入环与钻石依赖、跨模块泛型 / newtype / 错误平铺 / UFCS、同名类型身份、方法归属、根模块入口、
可达 `test_*` 收集，以及静态诊断和运行时 panic 的跨文件定位。`test` 糖与 `eko test` 仍待后续能力。
