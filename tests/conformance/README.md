# 一致性测试来源与迁移登记

本目录登记 `design/` 中的规范示例如何转成自动化测试。

## 1. 三类材料不能混淆

- **设计来源**：`design/` 根目录下的核心文件。已采用普通静态类型参数、统一 `C(...)` 位置构造器、两级 UFCS、模块封装和结构化并发；自定义泛型不变，不开放 `in` / `out`。
- **推迟提案**：`design/proposals/`。量纲等方案不是当前一致性目标，没有活跃实施里程碑。
- **当前实现验收**：`examples/`、`tests/*.rs` 和 `spec/`。示例与集成测试已迁移到 M8 表面语法（`Str`、`Type<A, B>`、`Name<A>: type`、`fn<A>: ...`、字面 `{` 写 `\{`）；实际语义支持范围仍以 `spec/support.md` 为准。

因此：

- 当前 `examples/m*.eko` 通过，不代表新版 `design/*.eko` 已通过。
- 新版设计文件被旧 parser 拒绝，不能用修改设计回旧语法的方式“修复”。
- 每个里程碑按 `PLAN.md` 迁移实现、`spec/` 和测试；`spec/support.md` 只登记真实可运行能力。

## 2. 设计来源与目标里程碑

| 来源 | 一致性内容 | 主要转化阶段 |
|---|---|---|
| `design/tour.eko` | 新静态参数、统一构造器声明 / 构造 / 模式、一等构造器、绑定、数据、容器、控制流、显式插值、尾随逗号 | M8–M10；构造器完整迁移 M9 |
| `design/core.eko` | TCO、Int / Float、持久化数据、Str、dict / set、数值边界 | M9–M10；性能部分 M15 |
| `design/types.eko` | 静态参数、alias / opaque、上行、多上界、内建方差、自定义泛型不变、公开约束、两级 UFCS | M8–M9 |
| `design/effects.eko` | 固定箭头、?、var cell、`<-`、资源所有退出路径 | M8–M9；完整资源 M13 |
| `design/errors.eko` | 错误 ADT、平铺、分组匹配、跨模块错误 | M9 |
| `design/proposals/` | 量纲等推迟提案 | 不进入当前一致性套件；重启提案时另立阶段 |
| `design/extern.eko` | pure / noabort / borrow / retain / reentrant、能力和 ABI | M13 |
| `design/thread.eko` | Share、结构化作用域、幂等 join、取消、确定性输出 | M14 |
| `design/json.eko` | 严格 JSON number、Unicode、深度限制、序列化 | M9–M10 |
| `design/todo.eko` | JSON 持久化、纯命令层、IO 壳和 REPL | M10、M13–M14 |
| `design/core.eko` 表示目标 | list / Str / dict 性能和表示替换 | M15，使用基准与差分测试 |

## 3. 转化规则

每条设计示例必须按以下方式转化：

1. **正例**：检查通过；可执行示例还要验证运行结果或输出。
2. **负例**：在 codegen 前拒绝，断言指定错误类别、主 Span、相关约束来源和关键原因。
3. **警告**：验证严重级别、位置和建议，同时确认仍可按设计继续编译。
4. **运行时 panic**：与静态错误、业务 Err、资源限制和编译器内部错误区分。
5. **并发例**：至少用串行与另一个合法调度验证确定性，不能依赖 sleeps 或调度运气。
6. **FFI / 资源例**：覆盖 Ok、Err、panic、取消和关闭失败，不只验证 happy path。
7. **性能目标**：使用可重复基准，不能用“最终返回了正确值”冒充复杂度验证。

不得只写：

```text
assert compiler exited with any error
```

必须证明它是因为设计指定的那条规则而失败。

## 4. 必须优先落地的最小回归

### 类型与公开 API

- 两个上界 `Left` / `Right` 互不上行，但 `IntErr` 同时是二者子类型时，`a = IntErr` 必须可行。
- 自定义泛型 phantom 参数同样不变，不能由旧式方差推断变成双变。
- pub 函数体修改不能无声改变公开静态参数、效应或约束。
- opaque 表示不能在定义模块外构造、匹配或上行。
- `var` / cell 不允许借协变写回较宽类型。

### 数值与表面语法

- 位置构造器声明、构造与嵌套模式统一为 `C(...)`；旧前缀 `Some x` 明确拒绝，`xs.map(Some)` 可作为一等构造器使用。
- `Ok((n, p))` 是一个 tuple 载荷，`Ok(n, p)` 对单载荷 `Ok` 报元数错误；多位置变体与记录 `C {..}` 分别检查。
- 结构显示采用 `Some(3)` / `Ok(1)`，不能沿用当前 M4 的 `Some 3` 显示冒充新版一致性。
- `->` 示例中的 `%` / list / Str 动态索引必须使用 total 孪生或改标 `~>`；tuple 只开放经元数验证的静态索引。
- Int 负数除法 / 余数、负指数和 Float NaN / inf / ±0 使用固定真值表。
- `"{ name }"` 是插值，`"\{name}"` 是字面文本。
- 多行尾随逗号不改变元素或字段顺序。

### UFCS 与模块

- `x.f()` 只查字段与显式 owner 方法；自由函数 `norm` 不能写成 `p.norm()`，诊断建议 `norm(p)`。
- 当前模块、选择性导入或重命名带进来的同名自由函数不改变方法解析，也不再产生旧第 3 级的自由函数遮蔽警告。
- 标准库 `xs.map`、`s.upper`、`mv.or` 仍有明确 owner；`traverse(xs, f)`、`each(rows, f)`、`par_map(xs, f)` 等自由函数使用显式调用。
- 字段优先、上行闭包 BFS、同深度歧义、类型变量上界和 `Type.f(x)` 显式选择保持原规则。

### 内建协变与自定义泛型

- `Pair<Meters>` 不能上行到 `Pair<Int>`，即使 Pair 的字段都是只读的。
- 内建 `[Meters]` 仍可按上行图用作 `[Int]`，协变不会穿过自定义 Pair。
- `var` / cell 不允许借协变写回较宽类型。
- 类型声明体变化不能自动给公开自定义泛型增加上行关系。

### JSON 与容器

- `1+2`、残缺指数、前导零等无效 JSON number 在解析期拒绝。
- 超深输入给规定的 Syntax 错误，不依赖 VM 栈上限。
- dict / set 相等忽略顺序；迭代保插入序；重复键后者取值并保留首次位置。

### Share、任务与资源

- `{out: Out}`、`[() !-> ()]`、泛型实例化为能力和闭包捕获 cell 都不能绕过 Share。
- 第二次 join 返回缓存结果，不重新执行任务、不重复提交输出。
- 正常 scope 退出等待任务；父 panic 先取消并回收；已 panic 任务按规范在边界传播。
- File 回调 Ok、Err、panic、取消路径全部关闭；close / flush 失败不可静默变成 Ok。

## 5. 当前仍可运行的实现验收

以下示例已迁移为 M8 新表面语法，属于当前编译器回归基线：

```text
examples/mvp.eko
examples/bignum.eko
examples/functions.eko
examples/data.eko
examples/m4.eko
examples/m5.eko
examples/m6.eko
examples/m7a/
examples/m7b/
examples/m7c.eko
examples/m7d.eko
```

迁移后保留同样的运行时验收，不允许只留下 parser 测试。

## 6. 每阶段登记要求

完成一个设计切片后，同时更新：

- 对应自动化测试；
- `spec/grammar.md`（若表面语法变化）；
- `spec/mvp.md` 的实际行为与限制；
- `spec/support.md` 的状态和设计文件通过情况；
- 本文件中的剩余来源与特殊限制。

如果设计尚未实现，状态保持“未支持”或“部分支持”，不得因为规范已经写完就标成“已支持”。
