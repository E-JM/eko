# 一致性测试来源登记

PLAN 8.2：现有 `.eko` 文件里每条“检查器会说”至少对应一个测试，每个 `test_*` 是语言一致性用例。
MVP 子集还跑不了这些文件（见 `spec/support.md`），先把来源登记在这里，随里程碑逐条转成测试：

| 来源 | 内容 | 转化到 |
|---|---|---|
| `tour.eko` 各节 + `test_*` | 绑定、类型、函数、容器、运算与索引、Char 与 String、控制流 | M1–M3：`src/parser.rs`、`src/check.rs`、`src/vm.rs` 的单元测试 |
| `core.eko` `test_tco` `test_bignum` | 尾递归保证、任意精度 | M2：`ints_are_arbitrary_precision`；M3a：`tail_calls_reuse_the_frame` |
| `core.eko` `test_build`、持久化 list 节 | `++` 不修改原 list、数据值跨尾调用传递 | M3b：`list_concat_is_persistent`、`data_flows_through_closures_and_tail_calls`、`tco_with_data_beyond_depth_limit_and_data_thunk_caches_once` |
| `core.eko` 孪生节 | `/` `%` `[]` 的 total 孪生 | M4 |
| `types.eko` “检查器会说” | `==` 两边互不上行、参数类型不符、裸 lambda 不是 newtype、`var` 装不回、混合字面量 | M6 |
| `effects.eko` “检查器会说” | 13 条效应 / `?` / `var` / 资源诊断，6 条警告 | M4、M7 |
| `errors.eko` | 和类型、只平铺、按组匹配 | M4、M6 |
| `extern.eko` | 三条信任边界 | M9 |
| `thread.eko` | 结构化并发、测试能力 | M9 |
| `units.eko`、`trip.eko` | 量纲 | M8 |
| `json.eko`、`todo.eko` | 综合程序 | 最终验收 |

规则（PLAN 8.2）：错误示例必须因**指定原因**失败（断言错误码与位置，不是“任意错误”）；
警告示例产生警告但继续编译；“通过”示例必须编译并执行；不能只断言“编译器返回了错误”。

## 现在就能跑的子集

`examples/mvp.eko` 与 `examples/bignum.eko` 是从设计里抽出来的最小片段：
`double(21) == 42`（`types.eko` `test_arrow_omit`）、`big + 1 == 9223372036854775808`（`core.eko` `test_bignum`）。
`examples/functions.eko` 覆盖 M3a：`apply((n): n * 2, 21) == 42` 与 `apply_to`（`types.eko` 参数位）、
函数类型值绑定、闭包捕获与 `count_down(1000000, 0)` 的真尾调用（`core.eko` 尾递归保证）。
`examples/data.eko` 覆盖 M3b：tuple / list / record、Char 码点比较、字符串插值、String / list `++`、
结构相等，以及数据值经过闭包、记录字段与尾调用；对应 CLI 端到端测试与各层单元测试。
