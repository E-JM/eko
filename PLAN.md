# eko 实施计划

本文描述从 **M0–M7 旧表面语法编译器** 迁移到 `design/` 当前设计的实施路线。

语言语义以 `design/` 的核心文件为准（`design/proposals/` 除外）；当前真实能力以 `spec/support.md` 为准；未决或推迟事项见 `NOTES.md`。不得为了沿用现有实现而静默改写设计，也不得在设计落地前把支持矩阵标成“已支持”。

## 1. 当前基线与目标

### 1.1 已完成基线（保留并回归）

M0–M7 已打通：

```text
Source → Lexer → Parser → AST → Resolver → Type Checker
       → Typed AST / HIR → Bytecode → VM
```

现有实现包括：

- 任意精度 Int、基础值与结构数据、闭包、proper tail calls；
- 和类型、模式匹配、Option / Result、`<-`、panic；
- HM 推断、let 泛化、用户泛型；
- newtype、表示上行、方差、错误平铺、UFCS；
- 文件模块、固定效应、Out / In / Fs / File 能力；
- 局部 var、共享 cell 闭包、单 `?` 效应多态。

这些能力及其回归测试是迁移资产，但表面语法仍是 `Tree a`、`Option Int` 等旧形式。当前没有 Float、extern 或结构化任务；旧式用户类型方差推断不是新版核心承诺。

### 1.2 新版目标

最终语言具备：

- `type` / `alias` / `opaque type` 的明确声明类别；
- 无载荷 `C`、位置载荷 `C(...)`、命名载荷 `C {...}` 的统一构造器声明、构造、模式与一等值语义；
- 两级 UFCS：字段与显式 owner 方法；自由函数只写 `f(x)`，标准库方法有明确 owner；
- 统一 `<...>` 静态类型参数和应用；
- 公开函数完整签名、显式静态参数和稳定约束；
- 多父上行图、正确的共同上界可满足性检查；
- 内建不可变结构协变、标准函数方差，自定义泛型与可变位置不变；
- IEEE-754 Float 和完整基础数值语义；
- 内建 Eq / Hash / Show / Share；
- 分层模块、pub、选择性导入和重命名；
- 分离的 FFI 信任承诺；
- 真正的结构化并发、幂等 join 和确定性测试运行时。

量纲、混合 kind 和用户类型方差推断不在当前目标中；量纲仅保留为 `design/proposals/` 的推迟提案。

### 1.3 非目标

路线图不扩展到：

- 一般依赖类型、任意类型级计算；
- 完整 effect row、通用 typeclass；
- 类继承、宏系统、全局 var；
- 完整线性类型或 region 系统；
- `Dim` kind、量纲等式求解和混合 kind；
- 用户类型自动方差推断及 `in` / `out` 注解；
- 一开始就实现高性能运行时或 native 后端。

## 2. 实施原则

1. **先迁移语义骨架，再考虑扩展。** 不在同一里程碑同时改变全部语法、加入 Float 和引入新的静态求解器。
2. **旧能力必须有新语法回归。** 每个迁移阶段保留运行时差分或等价验收，不能只证明 parser 接受新写法。
3. **infer / check 永久分离。** HM 合一仍只做等式；上行只在规定的检查入口发生。
4. **静态参数只表达普通类型。** 当前不引入第二种 kind，也不为未来量纲预留隐式字面量或数值规则。
5. **公开 API 不依赖实现体猜测。** pub 声明写全签名、静态参数和约束；私有声明才充分使用推断，自定义泛型不会因声明体自动获得新方差。
6. **效应与能力边界不可为了示例而削弱。** `->` 不承诺终止，但必须无 world、无 panic。
7. **并发安全是深层性质。** Share 检查必须穿过泛型、容器、newtype、和类型和闭包捕获环境。
8. **资源清理覆盖所有退出路径。** Ok、Err、panic、取消和运行时失败不能因实现方便而跳过关闭。
9. **实现表示不是语言承诺。** RRB、RC、GC、字符串布局由后续基准决定。
10. **每个里程碑同步三类文档。** `design/` 的设计、`spec/` 的实现、测试的实际行为必须一致。

## 3. 目标前端架构

### 3.1 静态参数

内部表示逐步调整为：

```text
StaticParam = {name, span}
TypeArg     = Type
```

- 所有静态参数都是普通类型参数，语法写 `Tree<a>`、`Reading<a>`。
- `Float` / `Int` 是不带索引的普通数值类型。
- 当前没有 `DimTerm`、kind 检查或第二套静态约束求解器。
- 自定义泛型参数不变；只有规范列出的内建只读结构和函数具有方差规则。

### 3.2 约束分类

```text
TypeEq(left, right)
Subtype(actual, expected)
BuiltinBound(var, Eq | Hash | Show | Share)
```

规则：

- `TypeEq` 使用结构合一、occurs check、层级与 scheme。
- `Subtype` 查询 newtype 表示边、裸变体平铺边和规范列出的内建方差；自定义泛型参数不变。
- 内建约束递归检查类型结构和闭包捕获；不能用单一“类型是否不含函数”的布尔判断代替全部规则。
- 同一 scheme 分别量化类型变量和效应变量，实例化时一起新鲜化。

### 3.3 多上界与公开约束

`where` 是唯一的约束书写位置，目标文法固定为 `design/README.md` 2.2.1 的三种形式：

```text
NAME "<:" closed_type
closed_type "<:" NAME
NAME ":" (Eq | Hash | Show | Share)
```

静态参数列表只声明名字，不提供 `<a <: Int>`；逗号只分隔完整约束，不提供 `a <: Left, Right` 缩写。
被约束变量必须来自当前 `<...>`，初版拒绝 `a <: b` 和任意类型表达式作为被约束端。`where` 只用于函数、
方法和带注解顶层值，不扩展到 lambda、局部绑定或 `type` / `alias` 声明。

上行图是多父 DAG。约束验证必须：

1. 保留每条约束的来源 span；
2. 传播经过 SCC、scheme 和实例化；
3. 检查上界合取是否存在共同可行类型；
4. 不以“两个上界互不上行”代替可满足性判断；
5. 无法证明或需要猜测时给出明确诊断和注解建议。

必须加入回归：

```eko
Left: type =
    | IntErr
Right: type =
    | IntErr

use_left: (x: Left) -> Int = 0
use_right: (x: Right) -> Int = 0
both<a>: (x: a) -> Int where a <: Left, a <: Right =
    use_left(x) + use_right(x)

main: () -> Int = both(DivByZero)  // a = IntErr 可行
```

### 3.4 检查器模块边界

在增加更多类型系统扩展前，把现有单体检查职责至少拆成：

```text
check/                 双向表达式检查与声明协调
infer/                 类型变量、合一、scheme、层级
subtype/               上行图、方差、上界可满足性
constraints/           约束来源、传播、公开签名检查
effects/               固定效应与 ? 实例化
ufcs/                  字段与显式 owner 方法解析
```

拆分本身不应改变旧程序行为。模块边界用于防止 Share 和公开约束继续堆进同一个 `Checker` impl。

## 4. 里程碑

## M0–M7 — 已完成：旧语法参考实现

完成标准已满足，现有 `examples/` 和 `tests/` 是回归基线。后续不重写历史，不把旧支持矩阵中的“已支持”自动解释成新版语法也已支持。

---

## M8 — 新版表面语法迁移与检查器拆分

### 任务

- [x] AST 增加静态类型参数、可见性、alias / opaque 声明节点。
- [x] parser 接受 `Tree<a>: type`、`id<a>: ...`、`Option<Int>`、`Result<Int, AppErr>`。
- [x] 内建文本类型的表面名从 `String` 改为 `Str`；迁移期若暂时双读必须给弃用诊断，最终只保留 `Str`。
- [x] parser 接受 `Name: alias = T`、`Name: opaque type = T` 的表面形式。
- [x] 支持 `where` 和稳定 Span；`dim`、`in` / `out` 方差注解作为非核心语法明确拒绝并说明原因，不静默解释成其他声明。
- [x] 多行逗号分隔构造接受尾随逗号。
- [x] 插值改为未转义 `{` 一律开始插值，支持 `"{ name }"`，字面 `{` 使用 `\{`。
- [x] 迁移 `examples/` 和现有测试到新版静态参数语法。
- [x] 可在迁移期暂时双读旧泛型写法并给弃用诊断；M9 完成后删除双读。
- [x] 拆分检查器模块，保持旧语义测试不变。
- [x] 更新 `spec/grammar.md`、`spec/mvp.md`、`spec/support.md` 的真实支持状态。

### 完成标准

- 现有 M0–M7 正例的新版泛型语法具有相同运行结果。
- 旧语法若仍接受必须产生明确弃用诊断，不能无声长期保留两套规范形式。
- 新插值中 `"{ name }"` 正常求值，`"\{name}"` 不产生插值。
- 尾随逗号、嵌套静态参数和 Span 有回归测试。
- `cargo test`、`cargo fmt --check`、`cargo clippy -- -D warnings` 全部通过。

---

## M9 — 公开 API、模块封装、类型约束与基础容器

### M9a：公开签名与类型声明

- [ ] 实现 `opaque type` 的模块内表示 / 构造器可见、模块外无表示边；opaque 和类型只导出类型身份，不导出内部构造器。
- [ ] pub 函数要求完整参数、返回、效应、静态参数和约束。
- [ ] 私有函数保留 HM 推断和可省返回类型。
- [ ] 位置变体声明统一为 `| Some(a)` / `| Segment(Point, Point)`，值构造与模式统一为 `Some(x)` / `Segment(a, b)`；无载荷 `None` 与记录形式 `Rect {...}` 保持不变，ADT 变体支持多位置载荷并按元数检查。
- [ ] 删除构造器的 `C x` 前缀应用和原子参数规则。标量 newtype 写 `Meters(x)`，tuple newtype / 单载荷 tuple 写 `Pair((x, y))` / `Ok((x, y))`，函数 newtype 写 `Op((a, b): a + b)`；不得把单载荷 tuple 错读成多个构造器实参。
- [ ] 带载荷构造器可作为一等纯函数值（如 `xs.map(Some)`），多参数构造器不自动柯里化；无载荷构造器是值。结构显示同步为 `Some(3)` / `Ok(1)`，opaque 可见性和普通函数不可作模式的边界不变。
- [ ] 为旧前缀形式、构造器元数、嵌套模式、记录 rest、构造器函数值和 tuple / 多参数区别添加正负例；实现落地后迁移 `examples/`、`spec/grammar.md`、`spec/mvp.md` 与 `spec/support.md`，不以单个 `C(x)` 碰巧可由旧括号原子解析为完成标准。
- [ ] 将 `where` 收紧到规范三种形式：变量上界、变量下界、内建约束；无体原语也允许在签名末尾携带约束。
- [ ] 拒绝内联 `<a <: Int>`、缩写 `a <: Left, Right`、变量间 `a <: b` 及规范位置之外的 `where`，并给出针对性诊断。
- [ ] 显式 `where` 与实现体约束合并验证；公开接口不随后续函数体编辑而暗中变化，缺失约束在定义处报错。
- [ ] 修复多上界共同实例判断，并加入 `IntErr <: Left` 且 `IntErr <: Right` 的回归。
- [ ] 自定义泛型 `type` / newtype 的参数一律不变；只保留规范列出的内建结构和函数方差。
- [ ] 不提供 `in` / `out`；旧实现的自动方差推断在迁移完成后不再影响新版程序。
- [ ] 最后实现低优先级 `alias`：透明展开、无环检查、展开后参与上行 / 方差，并在诊断中尽量保留源 alias 名。

### M9b：模块与可见性

- [ ] 目录参与模块路径，支持 `geometry.vector`。
- [ ] 顶层默认私有，`pub` 导出；main / 测试入口不导出。
- [ ] 支持 `as` 重命名和选择性导入。
- [ ] opaque 构造器、默认 `Type.make` 智能构造器和方法可见性有跨模块正负例。
- [ ] 跨模块错误平铺使用明确的类型身份，不依赖裸名碰巧相同。
- [ ] UFCS 只保留字段与类型上行闭包中的显式 owner 方法；删除自由函数第 3 级候选及 `E3011` 自由函数遮蔽警告。`Type.f(x)`、字段优先、BFS 深度、同深度歧义和类型变量上界规则保持不变。
- [ ] 标准库 `List` / `Str` / `Option` / `Result` 等组合子登记为明确 owner 方法，不依赖自由函数第一个参数匹配。迁移 `norm(p)`、`traverse(xs, f)`、`each(rows, f)`、`par_map(xs, f)` 等设计示例，跨模块扩展只能显式调用自由函数。
- [ ] UFCS 查找在重命名、选择性导入和私有候选下保持稳定；新增或导入同名自由函数不得改变 `x.f()` 的解析，字段遮蔽方法时用 `Type.f(x)` 显式选择。

### M9c：内建约束与 dict / set

- [ ] 建立 Eq / Hash / Show 内建约束及来源诊断，支持 `where a: Eq` / `Hash` / `Show` 的声明与实例化检查。
- [ ] 实现 dict / set 类型、字面量和持久化操作。
- [ ] 键 / 元素要求 Hash；函数、能力和 Float 默认拒绝作为 Hash 键。
- [ ] 迭代保插入序，相等忽略顺序。
- [ ] 更新已有键保留首次位置；删除重插移到末尾；重复字面量键后者取值、保留首次位置。
- [ ] 补齐无被匹配值 `case:`、两种 tuple 解构绑定的文法、检查和求值。
- [ ] 基础 `test` 糖与 `eko test` 可先使用现有运行时；Test 根能力和任务级失败隔离在 M14 完成。

### 完成标准

- `design/types.eko`、`design/errors.eko` 中不依赖 Float / extern 的部分转成一致性测试。
- 私有辅助函数不能从其他模块访问；opaque 表示无法在外部构造或上行。
- 构造器声明、构造、嵌套模式与一等值使用统一 `C(...)`；`C x` 明确拒绝，`Ok((n, p))` 与多参数 `C(n, p)`、记录 `C {..}`、opaque 构造器边界及显示形式都有回归。
- UFCS 不再接收自由函数兜底；`p.norm()` 拒绝并建议 `norm(p)`，标准库 `xs.map` / `s.upper`、上行方法、字段优先、显式 `Type.f(x)` 和导入稳定性均有回归。
- 多上界、内建容器协变、自定义泛型不变和可变 cell 不变都有正反例。
- dict / set 的顺序、相等、重复键和 Hash 负例全部覆盖。
- 旧泛型双读删除，支持矩阵只列新版规范语法。

---

## M10 — Float、完整数值语义与核心语言验收

### 任务

- [ ] 实现 Float 字面量、binary64 运行时值、显示、插值和 `Float.from_str`。
- [ ] 实现目标侧转换 API：`Int.from_str`、`Float.from_str`、`Int.from_char`、`Char.from_int`、`Str.from_int` / `Str.from_float` / `Str.from_bool` / `Str.from_char` / `Str.from_chars`；不提供 `Int.parse`、`Float.parse`、`Char.to_int` 或旧 `String` 同义入口。
- [ ] `Int.from_str` / `Float.from_str` 的可预期失败返回 `Result`；`Str.from_int` 是 total 的规范十进制转换，其余 `Str.from_*` 与插值共用显示规则。
- [ ] 明确并测试 NaN、±inf、±0、舍入、溢出和 Float 相等 / 比较。
- [ ] `Float.from_int` 使用规定舍入，超出有限范围得到 inf；round / floor / ceil 对 NaN / inf 给 None。
- [ ] Float `/` 按 IEEE 产生 inf / NaN，属于纯运算；Int `/` 除零 panic。
- [ ] Int `/` / `%` 向零截断，固定负数真值表和 `(a / b) * b + a % b == a`（除数非零）。
- [ ] Int 变量负指数走 panic，total 孪生返回 `Err(NegativeExponent(k))`；非负静态字面量指数保持纯，Int 底的静态负字面量指数在检查期拒绝。
- [ ] Float 整数指数幂的负指数和零底数按明确 IEEE 规则处理。
- [ ] 实现 `^` 的解析、类型检查、求值、右结合和优先级；静态负字面量与普通一元 / 二元减法有明确区分。
- [ ] 修正所有设计示例中 `->` 使用 `%` 或 list / Str 动态索引的矛盾；需要安全版本时使用 get / Int.rem 等孪生，tuple 静态索引按专门规则检查。
- [ ] JSON number 在解析期严格验证；深嵌套给 Syntax 错误，不依赖 VM 调用深度。
- [ ] 为 `->` 可 diverge、资源耗尽不属于箭头保证建立文档和测试口径。
- [ ] tuple 索引只收经元数验证的静态非负字面量；合法索引纯，动态 / 越界索引在编译期拒绝。

### 完成标准

- `design/tour.eko`、`design/core.eko` 的已落地部分通过。
- 所有 Float 特殊值运算都有真值表，不以宿主机偶然行为代替规范。
- `1+2`、残缺指数等无效 JSON 数字被解析器拒绝，dump 始终产生有效 JSON。
- 深 JSON 输入只产生规定的用户错误，不产生 Rust backtrace 或未处理栈溢出。
- `design/json.eko` 除尚未实现的外部能力外可完整检查、运行和测试。

---

## M11–M12 — 已推迟：量纲提案

原“具体量纲”和“量纲多态、混合 kind 与 Dim solver”不再是活跃里程碑。方案仅保存在 `design/proposals/units.eko` 与 `design/proposals/trip.eko`，不属于当前完成定义。

当前路线在 M10 后直接进入 M13。只有核心语言、标准库和工具链稳定，并有多个真实程序证明 newtype / opaque type 不足时，才重新评估量纲；重启时应另立阶段，先评估具体量纲，不自动恢复量纲多态。

---

## M13 — extern、FFI 信任边界与完整资源语义

### 任务

- [ ] 实现 extern 声明、链接名和跨模块签名一致性。
- [ ] 分别实现 pure、noabort、borrow、retain、reentrant 承诺及箭头一致性检查。
- [ ] pure / noabort 不暗示参数所有权；borrow / retain 不暗示 pure 或可重入。
- [ ] 非 pure extern 必须有合法能力来源；pure extern 不得借不透明能力隐藏世界效应。
- [ ] extern 不可作为普通值逃逸；回调注册和跨调用保存使用明确 retain / release ABI。
- [ ] Str 去程 `(ptr, len)`，保留内嵌 NUL；需要 C NUL 字符串 API 的包装显式拒绝 NUL。
- [ ] 回程 UTF-8 校验和所有权按签名执行；BadUtf8 等预期失败使用 Result。
- [ ] `File.with` / `Fs.with_open` 回调允许 `!~>`，Ok / Err / panic / 运行时失败均关闭。
- [ ] flush / close 失败进入可观察错误通道，不能返回假 Ok。
- [ ] 文档明确 C segfault、错误 retain 等错误承诺超出 eko 安全保证。

### 完成标准

- `design/extern.eko` 每条信任边界都有正负例。
- NUL、坏 UTF-8、非 reentrant、错误箭头、retain 泄漏路径有专项测试。
- 资源回调的所有退出路径都能观察到正确关闭与关闭错误。

---

## M14 — Share、结构化并发与完整测试运行时

### 任务

- [ ] 实现深层 Share：递归穿过 list / dict / set / tuple / record / newtype / sum / 泛型实例，并支持 `where a: Share` 的公开泛型边界。
- [ ] 闭包 Share 同时检查函数效应、捕获环境和 cell 来源；不接受只看最外层类型的检查。
- [ ] 泛型捕获在定义处要求 Share 或拒绝，不能等实例化到能力后绕过。
- [ ] 纯 par_map 只允许纯回调；仅对可证明 reentrant 的调用链并行，否则串行 fallback，结果始终与 map 一致。
- [ ] 实现结构化并发作用域；根 Spawn 只交给 main / Test，scope 派生不可逃逸的 Scope，所有 spawn 归属于作用域，退出前回收全部子任务。
- [ ] 子任务只获得新鲜 Out，不获得 Fs；捕获与返回值满足 Share；Scope 不得经返回值、外层 var 或返回闭包逃逸。
- [ ] join 缓存结果并幂等；重复 join 不重新执行、不重复提交输出。
- [ ] 正常作用域退出等待未完成任务；父 panic 时取消并回收，再传播。
- [ ] 任务 Aborted / Cancelled / ResourceLimit 等错误分类与测试隔离口径一致。
- [ ] 输出按确定顺序提交，与调度无关。
- [ ] Test 根能力提供捕获 Out、内存 Fs、Spawn 和确定性调度器；一个测试失败不抹掉其他测试。
- [ ] 未 join、重复 join、父 panic、子 panic、取消、发散任务和资源清理都有明确验收。

### 完成标准

- `design/thread.eko` 和完整 `design/effects.eko` 资源部分通过。
- 记录中的 Out、list 中的 `!->` 闭包、泛型 Share 绕过等负例全部被拒绝。
- 同一程序在串行和不同合法调度下输出一致。
- join 幂等和作用域回收有运行时回归，不依赖线程调度运气。
- 完整 `eko test` 能隔离 panic 和资源限制，并继续运行其他测试。

---

## M15 — 表示优化、性能基线与可选 native 后端

### 任务

- [ ] 先建立 list / Str / dict / set 和 JSON 程序的基准，不凭猜测优化。
- [ ] 根据基准选择 RRB、rope、短串、哈希缓存、结构共享或其他表示。
- [ ] 选择 RC / tracing GC / cycle collector 等运行时方案，不改写语言语义。
- [ ] 替换表示前后做 VM 差分测试，覆盖不同构造历史、切片、相等、顺序和并发。
- [ ] 只有参考 VM 与一致性套件稳定后才评估 Cranelift / LLVM / 其他 native 后端。
- [ ] VM 永久保留为语义参考实现。

### 完成标准

- 优化不改变诊断以外的可观察语义。
- 复杂度或性能目标有可重复基准，而不是只验证 100000 元素最终能结束。
- native 与 VM 对同一一致性套件结果一致。

## 5. 测试策略

### 5.1 分层

| 层 | 必测内容 |
|---|---|
| Lexer / parser | 新静态参数、统一构造器声明 / 调用 / 模式、构造器元数、where、尾随逗号、显式插值、Span、错误恢复 |
| Resolver / modules | pub、opaque、目录路径、选择性导入、重命名、环和方法归属 |
| UFCS | 字段优先、显式 owner 方法、上行 BFS、同深度歧义、自由函数不参与、导入不影响解析 |
| HM / subtype | infer/check 分离、SCC、多上界共同实例、内建方差、自定义泛型与 cell 不变、错误平铺 |
| Numeric | Int 负数除余、Float 特殊值、转换、负指数、JSON number |
| Effects / resources | 固定箭头、?、var cell、所有资源退出路径、close 错误 |
| FFI | 五种承诺、能力来源、NUL、UTF-8、所有权、链接签名 |
| Share / concurrency | 深层捕获、泛型绕过、join 幂等、取消、回收、确定性输出 |
| Conformance | design 中每条正负例和综合程序 |
| Differential / benchmark | VM / native、表示替换和性能回归 |

### 5.2 必备最小反例

- `a <: Left` 且 `a <: Right`，共同实例 `IntErr` 可行；必须写 `where a <: Left, a <: Right`，缩写 `a <: Left, Right` 报语法错误。
- `Some x` 报语法错误并建议 `Some(x)`；`Ok((n, p))` 是一个 tuple 载荷，`Ok(n, p)` 对单载荷 `Ok` 报元数错误；多位置变体 `Segment(a, b)` 与 `xs.map(Some)` 均通过。
- 自由函数 `norm` 不能通过 `p.norm()` 调用，诊断建议 `norm(p)`；导入同名自由函数不改变方法候选，标准库 `xs.map` 与显式 owner 方法仍可用。
- `FsErr <: e` 能约束泛型错误下界；`a <: b`、内联 `<a <: Int>` 与规范位置之外的 `where` 被明确拒绝。
- 不透明 phantom 参数保持不变，自定义泛型不能借声明体自动获得协变。
- 纯函数示例使用 `%` / `[]` 必须被拒绝或改用孪生。
- `Pair<Meters>` 不能上行到 `Pair<Int>`；内建 `[Meters]` 仍可按规则上行到 `[Int]`。
- `"{ name }"` 是插值，`"\{name}"` 是文本。
- `1+2` 不是有效 JSON number；超深 JSON 返回 Syntax。
- `{out: Out}`、 `[() !-> ()]`、泛型 `a = Out` 不能绕过 Share。
- 第二次 join 返回缓存结果且不重复输出。
- File 回调 Ok、Err、panic、取消路径都关闭，close 失败不能静默丢失。

### 5.3 诊断要求

- 错误包含主 Span、相关声明 / 约束来源和可执行 help。
- 类型错误显示期望类型、实际类型和上行失败原因；不向初学者暴露 solver 或方差内部术语。
- 不能把“编译器尚不支持”与“程序违反语言规则”混为同一诊断。
- 负例必须断言指定错误原因，不能只匹配任意 E3xxx。

## 6. 每阶段质量门槛

```bash
cargo fmt --check
cargo test
cargo clippy -- -D warnings
```

同时确认：

- [ ] 新能力有正例、负例和跨模块 / 泛型组合测试。
- [ ] 用户错误不触发 Rust panic 或 backtrace。
- [ ] `spec/support.md` 只声明真实可运行的能力。
- [ ] `spec/grammar.md` 与 parser 同步，未把未来设计写成当前文法。
- [ ] 当前 `examples/` 是规范新语法；旧语法迁移没有长期双轨。
- [ ] 设计变化有最小复现，并同步 `design/` 和一致性测试。
- [ ] 未通过放宽 panic、能力、资源、Share 或公开签名检查来让示例通过。
- [ ] 性能优化有语义差分和基准，不依赖实现偶然行为。

## 7. 风险与处理

| 风险 | 处理 |
|---|---|
| 新旧语法同时维护失控 | M8 限时双读并警告，M9 删除；所有示例尽早迁移 |
| 检查器继续单体膨胀 | M8 先拆职责，再实现 Float 和后续能力 |
| HM 与 Subtype 相互污染 | 约束分类；上行只发生在规范规定的检查入口 |
| 多上界误报或漏报 | 使用 DAG 共同实例检查与最小反例，不做 pairwise 简化 |
| 隐式方差扩大公开 API | 自定义泛型不变，不实现 `in` / `out` 或自动方差不动点 |
| Float 特殊值语义漂移 | M10 先固定真值表，再实现后续数值 API |
| Share 被容器 / 泛型绕过 | 深层结构约束、闭包环境和捕获来源共同检查 |
| 结构化任务退出语义含糊 | M14 先写 join / 取消 / 回收状态机测试，再接调度器 |
| extern 承诺被混成一个 unsafe 标签 | pure / noabort / borrow / retain / reentrant 分开验收 |
| 性能优化改变语义 | VM 参考、差分测试和基准门槛 |

## 8. 最终完成定义

参考实现至少达到：

1. `design/` 全部核心设计文件可按支持矩阵检查，相关 `main` / `test_*` 可运行；`design/proposals/` 不计入完成定义。
2. `design/json.eko` 与 `todo.eko` 是完整综合验收，而不是只验证片段。
3. 公开 API 的静态参数、效应和约束稳定可见，不能由实现体无声改变。
4. 多父上行、内建不可变协变、自定义泛型与 cell 不变、错误平铺均有组合测试。
5. panic、能力、资源清理、Share 和结构化任务边界无法通过普通语法绕过。
6. 所有用户错误有稳定诊断；无效输入不会导致编译器崩溃。
7. 规范、实现支持矩阵、示例和测试保持一致。
8. 运行时优化有差分与基准保护，VM 可作为 native 后端的语义参考。

**近期唯一优先项是 M8：迁移新版表面语法并拆分检查器。不要在语法迁移和约束边界尚未稳定时增加新的静态索引、反射或求解器。**
