# eko 设计备忘

未决项与提案。已决定的写进 `.eko`，这里只剩索引和未决项。

## 推迟清单 — 未决 · 等用例

- `where T <: a`：上界注解。只是"体里多处运算时少写几次头"的糖；下界全推断，上界靠体里落具体头。
- `type +a`：extern 泛型类型声明方差。`Join a` 不变的损失只有"不同牌子的 Join 混装"。
- 记录 width 子类型（丢字段）：`{a: X, b: Y, c: Z} <: {a: X, b: Y}`——上行图的第三种边。运行时恒等零成本：数据不可变，多余字段不被读。没有也能写——调用点显式投影（`show_obj(o, {name: a.name, age: a.age})`）。要对齐的口径：`==` 载荷相等跨不跨形状（width 边让 `Animal` 和 `Person` 都能上行到同一 `{name, age}`，比什么）；case 分支是检查位，width 边漏进来后"记录模式字段要列全"守不守得住。用例已活：`show_obj: (o: Out, obj: {name: String, age: Int}) !-> ()` 收 `Person`（表示边）、`Car`（`Id <: Int` 字段位协变）都过，多字段的 `Animal` 不过。
- `Int.gt` 等运算符的方法形：给 `[a].max` 保牌子用。签名 `([a]) -> Option a` 不难，难的是上界：`x > m` 两边都是 `a` 推不出，要 `Int.gt(x, m)` 落头。一元保牌子（types.eko UFCS 节）白给的只有 self 位是裸 `a` 的 `abs`——owner 当上界；`[a].max` 的 `a` 在元素位，owner 给不了。
- `sum_f` / `max_f`：`[Float]` 用 `fold` / `max_by`。
- `join` / 带分隔符的 `split`：stdlib 没有，json.eko 自己写了一个 `join`，序列化和渲染各自 fold 拼接；做成自由函数（tour.eko Char 与 String 节：原生函数是自由函数）。
- `Ch`：共享 cell + 非确定性，等用例。
- 线程拿 `Fs`：要定 `File` 经 `Join a` 转移和线程内 IO 错误的口径。
- `?->` extern、extern 跨调用保存（retain/release + 签名标记）。
- 模块私有（`_` 前缀）、重命名 / 选择性导入、嵌套模块、再导出。
- or-pattern（`'a' || 'A' ->`）：没有也能写——`case:` 守卫 + 码点区间（json.eko hex_digit）；有活下来的用例再谈。

## String 表示 — 已定

身份、布局、边界全部写回 `.eko`，这里只剩索引与实现推迟。

**索引**

- 语义与 API → tour.eko「Char 与 String」节；表示与复杂度 → core.eko String 节；过边界 → extern.eko 借用段；`BadUtf8` → errors.eko。

**实现推迟**（不是语言承诺，等实现说话）

- 叶子上限 K 现在别定大（≤ 255）：给"非 ASCII 叶加每码点 1 字节偏移表"留路，换叶内 O(1) 索引；根上一个全 ASCII 位（字节数 = 码点数，第二个计数免维护、`get` 免扫、`==` 直接 memcmp）更便宜，也先不做。
- Latin-1 的 256 个单字符串静态驻留（`"{c}"` 在 RC 下零分配）；或给 `++` 一个收 `Char` 的原语。
- 实现可从平铺起步：追加靠 take、前插线性、json.eko 的 `get` 在 CJK 上退到 O(n²)，树落地前是已知的慢；语义与 core.eko 的承诺不动。
- 真嫌 `get` 从根下行慢再加光标类型，表示不动。

## 检查器 — 未决

纸面语言没有反馈回路，trip.eko 每一行都是对齐现有文件猜的。各文件「检查器会说」的每条错误注释就该是 checker 的测试用例，先做这个，不加语法。还要它回答的：

- 顶层值能否引用后声明的类型（函数前向引用 json.eko 有先例，值没有；现在没有文件依赖它）。

## 闭包捕获 var — 未决 · 纯性与 spawn

`effects.eko`「闭包与 var」现在用“有没有闭包写”区分局部 / 共享 cell；但“读闭包纯的前提是逃逸后 `var` 不再变”还不是检查规则。顺序执行已能看出纯度问题：

```eko
demo: () -> Int =
    var i := 0
    f: () -> Int = (): i
    a: Int = f()
    i = 1
    f() - a
```

按现有文字规则 `f` 可以是 `->`，但两次调用读到不同值，不能随意记忆化、复制或跨 `i = 1` 重排。并发下更可观察：

```eko
race: (sp: Spawn) !-> Result Int ThreadErr =
    var i := 0
    j := spawn(sp, (_): i)
    i = 1
    join(j)
```

`i` 是 `Int`，不是能力或 `!->` 函数值，现有 spawn 三条规则没盖住直接捕获 cell；结果可能随调度是 0 或 1。

处置选项：

- 纯闭包创建时隐式捕获快照：简单，但读闭包捕获值、写闭包捕获 cell，两套语义反直觉，不倾向。
- 冻结分析：只有闭包创建后在所有路径上都不再写 captured `var`，读闭包才可 `->`。能保留 `frozen_total` 当前写法，但类型依赖创建点之后的代码，分支 / 循环规则也要定。
- 初版倾向：闭包读取 `var` cell 一律 `!->`；要纯就先做不可变快照。外层函数直接读写自己的局部 `var` 仍可纯，写闭包规则不变。

```eko
frozen_total: (xs: [Int]) -> () -> Int =
    var total: Int = 0
    total = xs.sum()
    result: Int = total
    (): result
```

`spawn` 还需独立规则，不能只看捕获值的类型：初版倾向 body 不捕获任何外层 `var` cell，body 内自建 `var` 仍可；要携带计算前状态就显式快照。有真实用例后再考虑用冻结分析放宽。上述 `demo` / `race` / 快照版都应成为 checker 测试。

## 效应组合 ! ∪ ? — 已定 · 待 checker

**索引**

- 语义、文法与活例 → `effects.eko`「?：效应跟随回调」。公开形式只新增 `!?->`；`!?~>` 是 `!~>` 的非规范写法。
- 错误与非规范箭头诊断 → `effects.eko`「检查器会说」。

**实现推迟**（先完成现有 checker，再开放表面语法）

- checker 内部不枚举箭头：效应 = 固定位 `{W, A}` + 可选效应变量。顺序组合取并，调用时替换变量；规范化处理幂等、空集与顶集吸收（`W ∪ A ∪ E = W ∪ A`）。
- 至少覆盖：`each_then_print` 传纯 / `!->` 回调时调用为 `!->`，传 `~>` / `!~>` 时为 `!~>`；`print_table` 的内层 `? := 外层 ? ∪ W`；`print_numbers` 可留在 `!->`；保守声明 `!~>` 可过但警告可写 `!?->`；`!?~>` 报非规范写法；`?` 未绑定仍报错。
- 不在这次扩展里做完整 effect row、handler、命名变量或多个独立 `?`。

## 内存模型 — 环未决

RC、不移动已写进 core.eko。不收环是 RC 的前提，而 eko 现在能造环：`var f: () -> () = (): ()` 再 `f = (): f()`——闭包捕获自己所在的 cell；读它的闭包按 effects.eko 是 `->`（没有闭包写它），thread.eko 三条规则也不拦。String 无环，不受影响；受影响的是闭包 + var 的全部组合。两条路：静态禁（最粗：闭包不进 var，现有 `.eko` 没有一处这么写；细一点：存进 var 的闭包不读 var，间接环也盖住）或容忍泄漏（Koka / Lean 4 的选择，文档写明）。
