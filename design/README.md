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
- `Name: alias = T`：普通透明类型同义，不产生名义身份。
- 所有透明同义定义必须无环。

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
- 约束写在签名末尾：`where a <: Int`。多个约束写成合取；两个上界互不上行不自动等于矛盾，必须检查上行图中是否存在共同可行实例。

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
- 类型与方法必须同模块；跨模块扩展使用自由函数。
- import 环拒绝；`opaque type` 的表示和智能构造器边界由模块可见性保证。

### 2.10 构造与转换命名

- 透明类型仍使用表示构造器 `Type value` / `Type {...}`。需要隐藏表示、校验、补默认值或派生字段时，默认智能构造器写 `Type.make(...)`。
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
