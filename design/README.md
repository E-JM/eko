# eko 语言设计

本目录是 **eko 当前语言设计的规范与示例**。`spec/` 描述编译器当前实际接受的实现子集；两者暂时不同。新设计写入本目录，不表示编译器已经支持。

## 1. 语言定位

eko 是一门严格求值、不可变优先、静态类型的**通用语言**，首要目标是直观、易学、好用，服务于工具、游戏、服务和普通软件。核心由四部分组成：

1. ML 风格的代数数据类型、HM 推断与显式公开签名；
2. newtype 的单向表示上行、错误平铺与内建不可变数据协变；
3. `{world, abort}` 效应、根能力与 `Result` 错误通道；
4. 深层 `Share` 约束与结构化并发。

不追求一般依赖类型、任意类型级计算、完整 effect row、类继承、宏系统或全局可变状态。量纲索引是[推迟提案](proposals/README.md)，不属于当前核心。

## 2. 规范语法总览

### 2.1 类型与同义

```eko
UserId: type = Int
Balance: type = Int
PositiveInt: opaque type = Int
Callback<a>: alias = (a) -> Int
```

- `Name: type = T`：newtype，定义模块外也有 `Name <: T`，运行时擦除牌子。
- `Name: opaque type = T`：表示只在定义模块内可见；外部没有表示上行，也不能直接使用表示构造器。opaque 和类型可接变体表，导出类型身份但不导出内部构造器。
- `Name: alias = T`：普通透明类型同义，不产生名义身份、构造器或表示上行边；泛型 alias 展开后再参与类型相等、上行与方差判断。
- alias 只命名和复用类型，不是抽象边界；修改其展开结果仍可能影响所有使用方。
- 所有透明同义定义必须无环。

#### 2.1.1 构造器与模式

```eko
Option<a>: type =
    | None
    | Some(a)

Shape: type =
    | Circle(Float)
    | Segment(Point, Point)
    | Rect {w: Float, h: Float}
```

- 无载荷变体写 `None`；位置载荷变体写 `Some(value)`、`Segment(a, b)`；命名载荷变体写 `Rect {w: 3.0, h: 4.0}`。变体声明、值构造和模式使用同一形状，例如 `Some(a)` / `Some(x)` / `Some(x)` 分别对应声明、构造和模式。
- 位置构造器与普通函数一样用 `(...)` 给出完整参数边界：`Some(x + 1)`、`Err(Negative(n))`。不提供 `Some x` 前缀应用，也没有“原子参数”或按后缀链决定构造器边界的规则；formatter 统一去掉构造器名字与 `(` 之间的空格。
- ADT 变体可有多个位置参数，调用时不自动柯里化。newtype 仍只包装一个表示值，因此 tuple newtype 写 `Pair((1, 2))`，函数 newtype 写 `Op((a, b): a + b)`；外层是构造器调用，内层分别是 tuple 和 lambda。
- `Name: type = T` 的表示构造器写 `Name(value)`，记录表示写 `Name {...}`；`alias` 不产生构造器，`opaque type` 的表示构造器仍只在定义模块内可用。
- 带载荷构造器可作为一等纯函数值，例如 `xs.map(Some)`；多参数构造器是普通非柯里化函数，无载荷构造器是对应类型的值。构造器本身为纯运算，参数求值的效应照常传播。
- 直接记录字面量的规范形式是 `C {...}`，记录模式同样写 `C {x, y}` 或 `C {..}`。结构显示使用同一构造器形状，例如 `Some(3)`、`Ok(1)`；newtype 的显示仍遵循其表示值规则。
- 构造器不是普通函数：它保留 ADT 身份、穷尽性和模式能力；普通函数与智能构造器 `Type.make(...)` 不能用于模式。

### 2.2 静态参数统一写 `<...>`

```eko
Tree<a>: type =
    | Leaf
    | Node {left: Tree<a>, value: a, right: Tree<a>}

Reading<a>: type = {value: Float, source: a}

id<a>: (x: a) -> a = x
```

- 当前静态参数全部是普通类型，不开放其他 kind。
- 使用点写 `Tree<Int>`、`Option<Int>`、`Result<Int, AppErr>`、`Reading<Str>`。
- `[a]` 是 `List<a>` 的专用简写。
- 泛型函数在名字后显式列出静态参数；lambda 和局部表达式仍使用推断。
- 公开函数必须写全参数、返回类型、效应、静态参数和约束；私有声明可省略可推断部分。
- `where` 是唯一的约束书写位置，静态参数列表只声明名字；详细规则见 2.2.1。

#### 2.2.1 `where` 约束

```text
where_clause := "where" constraint ("," constraint)*
constraint   := NAME "<:" closed_type
              | closed_type "<:" NAME
              | NAME ":" BUILTIN_CONSTRAINT

BUILTIN_CONSTRAINT := "Eq" | "Hash" | "Show" | "Share"
```

```eko
pub positives<a>: (xs: [a]) -> [a] where a <: Int = ...
pub Fs.with_open<a, e>: (...) !?-> Result<a, e> where FsErr <: e = ...
pub spawn<a>: (...) !-> Join<a> where a: Share
pub show_abs<a>: (o: Out, x: a) !-> () where a <: Int, a: Show = ...
```

- `where` 放在完整签名之后、`=` 之前；无函数体的运行时原语放在签名末尾。
- `NAME` 必须是当前声明 `<...>` 中的类型参数。`closed_type` 是不含当前声明类型参数的具体类型。
- `a <: Int` 是类型变量上界；`FsErr <: e` 是类型变量下界。二者都查询上行 DAG，方向始终读作“子类型 `<:` 父类型”。
- `a: Share` 等是内建结构约束，不是把 `Share` 当作类型；不能改写成 `a <: Share`。
- 初版只允许上述三种形式，不支持 `a <: b`、以任意类型表达式为被约束端或用户自定义约束。
- 多个约束用逗号分隔并表示合取；**逗号后必须是一条完整约束**。多个上界写 `where a <: Left, a <: Right`，不提供 `where a <: Left, Right` 的缩写。
- 两个上界互不上行不自动等于矛盾，必须检查上行图中是否存在共同可行实例。
- `where` 只用于函数、方法和带注解顶层值；不用于 lambda、局部绑定、`type` / `alias` 声明，也不提供 `<a <: Int>` 内联形式。
- 长签名沿用括号内换行，`where` 仍属于同一逻辑声明行，不引入独立的缩进约束块。
- 公开声明必须显式写全约束；私有声明可从实现体推断。公开签名不足以检查实现体时在定义处报错，不能静默补充公开约束。

### 2.3 方差

- 内建 `[a]`、tuple、`Option`、`Result`、record 字段协变。
- 函数参数逆变、返回协变；效应按集合包含关系。
- `var`、cell 与任何未来可写位置不变。
- 自定义泛型 `type` / newtype 的参数不变；不透明类型同样不变。
- 第一版不提供 `out` / `in`，不把方差推断作为公开 API 的生成机制。旧编译器中的自动方差推断只属于历史实现子集。

### 2.4 数值与领域类型

- `Int` 任意精度；`Float` 是 IEEE-754 binary64，二者都不带静态索引。
- `Int` 与 `Float` 不隐式转换；单位、ID、金额等概念使用 newtype / opaque type 和显式领域 API。
- 量纲等式、单位换算和带量纲字面量只保存在 `proposals/` 中，不是当前语法或类型规则。

### 2.5 效应、错误与资源

```text
->    无世界效应、无 panic
~>    可能 panic
!->   有世界效应、无 panic
!~>   两者都有
?->   效应跟随回调；?~> / !?-> 为组合形式
```

- `->` **不保证终止**；无限递归、宿主资源耗尽不在箭头保证内。
- 可预期失败用 `Option` / `Result`；`~>` 是 panic 通道，不是业务错误通道。
- `<-` 只做 Option / Result 的 early return；Result 错误允许 `F <: E` 平铺上行。
- panic 在普通函数边界不可捕获，只能在结构化任务边界吸收。
- `File.with` / `Fs.with_open` 允许 `!~>` 回调；正常、Err、panic 与取消路径都必须关闭资源，flush / close 失败必须可观察。
- 局部 `var` 的直接读写可以保持纯；捕获 cell 的 reader 创建纯、调用 `!->`，writer 创建与调用都 `!->`。要纯 reader 必须显式复制不可变快照。

### 2.6 内建约束

初版只有编译器内建约束，不开放通用 typeclass：

- `Eq`：可使用结构 / 数值相等；函数和能力不可相等。Float 使用 IEEE 相等，因此 `Eq` 不承诺数学等价关系律。
- `Hash`：可作为 dict / set 键；函数、能力和 Float 默认不满足。
- `Show`：可插值 / 显示；函数和能力不满足。
- `Share`：可跨任务共享或作为任务结果；递归检查数据、闭包捕获和 cell 来源，能力、Join、可变 cell 与不纯闭包默认不满足。

### 2.7 dict / set

- 键 / 元素必须满足 `Hash`。
- 迭代、keys / values 保插入序；相等与顺序无关。
- 更新已有键保留首次位置；删除后重新插入移到末尾。
- 字面量重复键后者取值、保留首次位置；set 重复元素保留首次位置。

### 2.8 并发

- 纯 `par_map` 不引入世界效应。
- 所有 `spawn` 位于结构化并发作用域；根 `Spawn` 只交给 main / Test，并派生不可逃逸的 `Scope`。作用域退出前回收全部子任务。
- 子任务捕获值与返回值必须满足 `Share`；每个任务只获得自己的新鲜 `Out`，不获得 `Fs`。
- `join` 幂等并缓存结果；重复 join 不重复输出或重新执行任务。
- 父任务 panic 时先取消并回收子任务，再传播；正常退出等待未完成任务。
- 任务输出按确定顺序提交，不能暴露调度顺序。

### 2.9 模块与可见性

- 文件是模块，目录参与模块路径；`geometry/vector.eko` 对应 `geometry.vector`。
- 顶层声明默认私有，`pub` 才导出；`main` 与测试入口不导出。
- `import geometry.vector as vec` 导入模块；`import geometry.vector {Vec2, norm}` 选择性导入裸名。opaque 类型的内部构造器不能经选择性导入绕过可见性。
- 类型与方法必须同模块；跨模块扩展使用自由函数并显式写 `f(x)`，见 2.9.1。
- import 环拒绝；`opaque type` 的表示和智能构造器边界由模块可见性保证。

#### 2.9.1 两级 UFCS

`x.f()` 只查两处：

1. 记录字段 `x.f`；字段存在时优先，调用的是该字段里的函数值；
2. `TypeOf(x)` 及其上行闭包中**显式声明的方法** `T.f`，按 BFS 深度选择，同深度多候选仍报歧义。

自由函数不参与方法查找。无论它来自当前模块、import 还是普通作用域，都只能写 `f(x)`；新增或导入同名自由函数不会改变 `x.f()` 的解析，也不再有“自由函数被方法遮蔽”的第 3 级警告。字段遮住类型方法时，可写 `T.f(x)` 显式调用方法。

标准库的 `xs.map`、`s.upper`、`mv.or` 等是 `List`、`Str`、`Option` 等 owner 类型上注册的内建方法，不是自由函数兜底。用户方法仍必须与类型同模块；跨模块扩展只能提供自由函数并显式写 `f(x)`。完整查找与类型变量规则见 [types.eko](types.eko)。

### 2.10 构造与转换命名

- 透明类型仍使用表示构造器 `Type(value)` / `Type {...}`。需要隐藏表示、校验、补默认值或派生字段时，默认智能构造器写 `Type.make(...)`。
- `make` 不是所有返回 `Type` 的函数的强制名字；多个工厂并存的类型为默认入口保留 `make`，其他工厂使用具体语义名。
- 类型转换以目标类型为命名空间：`Target.from_source`。例如 `Int.from_str`、`Float.from_str`、`Int.from_char`、`Char.from_int`、`Float.from_int` 和 `Str.from_int`；不提供 `Int.parse`、`Float.parse` 或 `Char.to_int`。
- `Int.from_str` / `Float.from_str` 返回 `Result`；`Str.from_int` 是 total 的规范十进制转换。`Str.from_float` / `Str.from_bool` / `Str.from_char` 与插值共用显示规则，`Str.from_chars` 从 `[Char]` 构造字符串。
- `from_str` 不统一表示“解析文本”：`Json.from_str` 构造 JSON 字符串值，`parse_json` 才按 JSON 文法解析文本。领域解析器继续使用有明确文法含义的 `parse_*` 名字。

### 2.11 其他表面语法

- 多行逗号分隔构造允许尾随逗号。
- 字符串中未转义 `{` 一律开始插值，允许 `"{ name }"`；字面 `{` 写 `\{`。
- Char / Str 仍是 Unicode 标量值序列，不承诺字素簇索引。tuple 只接受经编译期元数验证的静态字面量索引，合法 tuple 索引为纯运算。
- 语言语义不规定 RC、RRB、移动 / 不移动 GC 或是否允许引用环泄漏；这些属于运行时实现文档。

## 3. 文件职责与阅读顺序

| 文件 | 内容 |
|---|---|
| [tour.eko](tour.eko) | 模块、绑定、数据、函数、容器、运算、控制流和基础语法 |
| [core.eko](core.eko) | 求值、TCO、Int / Float、持久化数据、Str、dict / set 和语义保证 |
| [types.eko](types.eko) | 静态参数、newtype / opaque / alias、上行图、内建方差、约束和 UFCS |
| [effects.eko](effects.eko) | 效应箭头、效应多态、var 闭包、`<-` 和资源管理 |
| [errors.eko](errors.eko) | 错误 ADT、平铺、分组匹配和 stdlib 错误 |
| [extern.eko](extern.eko) | FFI 信任边界、pure / noabort / borrow / retain / reentrant 和能力来源 |
| [thread.eko](thread.eko) | 纯并行、结构化任务、Share、Join 和测试能力 |
| [json.eko](json.eko) | 严格 JSON 解析、序列化、错误处理与深度限制 |
| [todo.eko](todo.eko) | JSON 持久化与交互 REPL 综合示例 |

## 4. 推迟提案

[proposals/](proposals/) 保存量纲等非核心方案。提案示例不属于当前规范、一致性目标或第一版完成定义。

## 5. 设计示例约定

- 每个核心文件仍是独立模块，除 `todo.eko` 导入 `json.eko` 外不互相导入；stdlib / prelude 名称直接使用。
- `test_x: test = body` 等价于以 `Test` 能力运行、允许世界效应和 panic 的测试；一个测试失败不影响其他测试。
- `// 检查器会说` 下的示例是负例或警告来源，必须转成指定错误类别和位置的一致性测试，不能只断言“任意编译错误”。
- `main` 只在作为入口模块时执行。
- 设计文件中的新版语法目前**不要求被当前编译器接受**。迁移顺序见根目录 `PLAN.md`；真实支持状态始终以 `spec/support.md` 为准。
