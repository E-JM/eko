# 当前文法（M0–M7 旧表面语法）

随当前实现维护的规范文法。只列当前 parser 接受的产生式；`design/` 已采用新版统一 `<...>` 静态参数等语法，迁移前不会出现在本文。词法器认出但 parser 不接受的 token 在 `support.md` 里标为“未支持”。
记号：`*` 零或多次，`+` 一或多次，`?` 可选；`NEWLINE` / `INDENT` / `DEDENT` 是布局 token（括号内换行被吸收）。
`NAME` 是小写开头的标识符（绑定、函数、类型变量），`CNAME` 是大写开头的标识符（类型名、构造器名，M4 起区分）。

## 布局

```text
program     := (NEWLINE* (import_decl | decl))* NEWLINE* EOF
import_decl := "import" NAME ("," NAME)*            // M7a：一条声明一行；模块名小写开头，
                                                   // 点路径 / `as` 改名 / 选择性导入报 E4001
decl        := NAME ":" type "=" body                       // 顶层值 / 函数
             | NAME ":=" body                              // 顶层推断绑定（M5）
             | CNAME ":" "type" NAME* "=" NEWLINE INDENT variant+ DEDENT   // 和类型 / 用户泛型（M4 / M5）
             | CNAME ":" "type" NAME* "=" type               // newtype（M6）
             | CNAME "." NAME ":" type "=" body              // UFCS 方法声明（M6）
body        := NEWLINE INDENT block DEDENT          // 块形式
             | expr                                 // 单行形式
block       := (NEWLINE* item)+
item        := NAME ":" type "=" rhs                // 局部不可变绑定
             | NAME ":=" rhs                          // 局部推断不可变绑定（M5）
             | "var" NAME ":" type "=" rhs            // 局部 var（M7c）
             | "var" NAME ":=" rhs                    // 推断局部 var（M7c）
             | NAME "=" rhs | NAME "+=" rhs            // var 重新赋值（M7c，独立块项）
             | NAME "<-" expr | NAME ":" type "<-" expr | "_" "<-" expr   // <- early return（M4）
             | expr                                 // 只有块里最后一个 expr 是值；前面的表达式语句类型必须是 ()（否则 E3001，M4）
rhs         := NEWLINE INDENT block DEDENT | expr
variant     := "|" CNAME payload?                    // 每行一个变体；无载荷且引用其他类型时是 M6 裸变体上行边
payload     := type                               // 单载荷（可为 Tree a 等应用），或记录载荷 {字段: 类型, …}
```

顶层声明从行首开始；缩进只用空格，Tab 在任何位置都报 `E1005`；`DEDENT` 一次可以连续出现多个，每个关闭一层块。文件开头的 UTF-8 BOM 被跳过。

- `Name: type = T` 与 `Name: type a = T` 自 M6 起接受，`T` 是表示类型。和类型与 newtype 的
  类型参数必须小写开头且不可重复（否则 `E1007`）。类型名与构造器名必须大写开头；newtype 的
  类型名同时是表达式位的同名透明构造器。方法写 `Type.name: (self: T, …) -> R = …`，不占自由函数名。
- `<-` 只出现在函数体的块里（顶层值是纯的，不能提前返回）：`x <- rhs` 绑定 `Some` / `Ok` 的载荷，`_ <- rhs` 只做提前返回，`x: T <- rhs` 可带注解；它不是块的值，后面还要有一个表达式。
- 块里只有最后一个表达式是值；M4 起前面的表达式语句允许类型为 `()`（典型是 `assert(…)`），其他类型报 `E3001`。
- `var` 只允许在函数或 lambda 里；顶层声明与顶层值块的直接 `var` 都报 `E4001`。赋值是独立块项，结果为 `()`，
  不能链式赋值，也不能作为块最后的值；目标必须是已声明的局部 `var`，不可变绑定重新赋值报 `E3001`。
  lambda 可以读取或写入外层 `var` cell：reader 创建纯、调用为 `!->`，writer 创建与调用都为 `!->`；纯 reader 先复制到不可变快照。

## 类型

```text
type         := (NAME | CNAME) type_atom*     // 无参数：类型名 / 类型变量；有参数：内建或用户泛型应用
              | NAME "." CNAME type_atom*     // 模块限定类型名（M7a）：core.Shape、core.Box Int
              | list_type | record_type | paren_type
type_atom    := NAME | CNAME | NAME "." CNAME | list_type | record_type | paren_type
list_type    := "[" type "]"
record_type  := "{" type_field ("," type_field)* "}"
type_field   := NAME ":" type
paren_type   := "(" ")" (effect_arrow type)?
              | "(" param ("," param)* ")" (effect_arrow type)?
param        := NAME ":" type | type        // 函数参数名只是文档，不参与类型相等
effect_arrow := "->" | "~>" | "!->" | "!~>" | "?->" | "?~>" | "!?->" | "!?~>"
```

- 类型名包括 `Int` `Bool` `String` `Char` `()`、用户和类型（含 `Tree a` 等泛型应用）、泛型 / 非泛型 newtype、prelude 的 `IntErr` / `FsErr`，以及不透明能力 `Out` / `In` / `Fs` / `File`（M7b）；
  函数签名里裸小写名字是类型变量，其他未知名字在检查时报 `E3002`。`[T]` 是内建 list 结构类型，不是泛型类型应用。
- 模块限定类型名 `core.Shape` / `core.Box Int`（M7a）：模块名小写、类型名大写，限定名与 `App` 同一口径地带类型实参。
  只接受单个 `模块.类型`；`a.b.C` 这类更长的点路径报 `E4001`，不作嵌套点路径解析。未知模块 / 类型
  或该模块未导入时由检查器报 `E3002`；同类型名的裸名歧义在使用点报 `E2005`。
- `Option T` 与 `Result T E` 是内建泛型类型（M4）：参数写全，`E` 是错误类型（M6 起 `<-` 接受错误类型满足 `F <: E` 的 `Result`）。M5 起 `Tree a` 等用户泛型使用同一参数应用与替换机制，参数个数错误报 `E3002`。
- 非空括号后接任一效应箭头与返回类型时是函数类型；`() -> T` 是无参函数类型。M7d 开放 `?->` / `?~>` / `!?->`：同一签名所有 `?` 共享，必须由参数位的 `?` 箭头绑定；未绑定或出现在 `type` / list / tuple / record / 类型应用的数据位置会拒绝。`!?~>` 虽被 parser 识别，但 checker 以 `E4001` 报非规范写法（等价于 `!~>`）。
- 非空括号后没有箭头且参数全部无名时，一个参数是括号类型（`(Int)` 就是 `Int`），两个或更多参数是 tuple 类型；
  参数全命名且非空时是省略 `-> 返回类型` 的纯函数声明形式（M5，例如 `(x: Int)`），其他类型位置仍拒绝这种省略。
  箭头只能跟在括号参数表后面，箭头后必须写返回类型。
- tuple 类型至少两个元素，record 类型至少一个字段；`(T)` 不是单元素 tuple。空 record `{}` 报 `E4001`。容器类型、函数参数表、变体记录载荷都不接受尾随逗号。

## 表达式（Pratt，绑定力低 → 高）

```text
expr         := or
or           := and ("||" and)*            // 1
and          := cmp ("&&" cmp)*            // 3
cmp          := sum (("==" | "!=" | "<" | ">" | "<=" | ">=") sum)*   // 5
sum          := product (("+" | "-" | "++") product)*                 // 7
product      := unary (("*" | "/" | "%") unary)*                     // 9
unary        := "-" unary | unary_pow      // 前缀 -，11
unary_pow    := postfix ("^" unary)?       // 右结合，11；^ 检查报 E4001
postfix      := atom ("(" args? ")" | "." NAME | with | "[" bracket "]")*   // 20：调用、字段 / UFCS、with、索引 / 切片
with         := "." "with" "(" with_field ("," with_field)* ")"
with_field   := NAME ":" expr
args         := expr ("," expr)*
bracket      := expr                       // x[i]：list 元素 / String 码点；越界中止，负下标从末尾数（M4）
              | expr? ":" expr?            // x[a:b]：切片，两端 clamp、不中止（M4）；a 或 b 可省略
atom         := INT | CHAR | STRING | "True" | "False" | "(" ")"
              | NAME
              | CNAME atom?                 // 构造器应用：吃一个原子（Some 1、Dog "rex"、Err (Negative n)）；无原子是空构造器
              | "(" expr ")"               // 括号表达式，不是单元素 tuple
              | tuple | list | record
              | lambda
              | "if" expr ":" branch ("else" ":" branch)?
              | "case" expr ":" case_branches
              | "abort" "(" expr ")" | "assert" "(" expr ")"
tuple        := "(" expr ("," expr)+ ")"   // 至少两个元素
list         := "[" (expr ("," expr)*)? "]"
record       := "{" record_field ("," record_field)* "}"
record_field := NAME ":" expr
lambda       := "(" params? ")" ":" branch // 参数写名字或 _；类型注解报 E4001
params       := (NAME | "_") (("," (NAME | "_"))* )
branch       := NEWLINE INDENT block DEDENT | expr
case_branches := NEWLINE INDENT case_branch+ DEDENT      // 分支与普通块一样缩进，一行一个
case_branch  := pattern ("if" expr)? "->" branch        // 守卫为 False 时落到下一分支
pattern      := CNAME pattern_arg?                      // 构造器模式：Some v、Err (Msg m)、Rect {w, h: hh, _, ..}
              | NAME "." CNAME pattern_arg?             // 模块限定构造器模式（M7a）：core.Circle x、core.None
              | "{" pattern_field ("," pattern_field)* "}"   // 记录模式（只作构造器的载荷）
              | "(" pattern ("," pattern)+ ")"          // tuple 模式，元数必须相等
              | INT | CHAR | STRING | "True" | "False" | "()"
              | "_"                                    // 通配
              | NAME                                   // 绑定
              | NAME ":" type                          // M6 类型分组：e: ParseErr
pattern_arg  := "(" pattern ")" | pattern              // 载荷模式：嵌套构造器要括号（Some (Some v)）
pattern_field := NAME | "_" | NAME ":" pattern         // 简写绑定 / 丢弃 / 改名；".." 只能一次、放最后
```

- tuple / list / record 字面量分别写成 `(a, b)`、`[a, b]`、`{x: a, y: b}`；`[]` 是空 list，`(a)` 是括号表达式，record 至少一个字段。空 record `{}` 报 `E4001`。这些字面量、调用实参与 lambda 参数表都不接受尾随逗号。
- 模块限定构造器模式（M7a）与限定类型名同一口径：模块名小写、构造器名大写，只接受单个 `模块.构造器`，
  更长的点路径报 `E4001`；载荷实参、记录载荷与 `..` 收尾的规则与未限定构造器模式相同。
  表达式位的 `core.value` / `core.Circle` 不新增形式，仍按 `.` 后缀解析成字段 / UFCS（`Member`）。
- 构造器应用（M4）吃**一个原子**；newtype 的同名构造器也遵守这条规则（`Meters 3`、`Meters (0 - 3)`）：单个字面量或名字免括号（`Some 5`、`Dog "rex"`、`Circle r`），原子的后缀链随原子（`Ok s.strip()`、`Circle double(3)`、`Circle pt.x`）；实参带中缀运算或本身是构造器应用才括起来（`Some (n - 1)`、`Err (Negative n)`），运算归外层：`Some 1 + 2` 读作 `(Some 1) + 2`。`None` / `Horse` 这类空构造器就是名字本身。
- newtype 构造器模式在 M6 仍报 `E4001`；普通通配 / 绑定 / 类型分组模式不受影响。
- `case` 的分支是 `模式 -> 值`，分支体可以是缩进块；分支必须穷尽（用户和类型覆盖全部构造器，Bool 覆盖 True / False，`Int` / `String` / `Char` 等要有 `_` 或绑定收尾），不可达分支报错（M4）。没有被匹配值的 `case:` 守卫形、`..` 收尾、tuple 模式与守卫见 `support.md` 的状态。
- 后缀调用、字段读取与索引 / 切片可以链式组合（`r.f(1).x`、`reverse(xs)[0]`、`xs[1:][0]`）。
  `x.f()` 按字段 → 上行闭包方法 → 自由函数解析；`x.with(field: value)` 是不可变记录更新并保留牌子。
  `.with` 按实参形状区分：`x.with(field: value)` 走记录更新，`f.with(callback)` / `f.with((x): …)` 是 M7b `File.with` 的普通 UFCS 调用。
  `x[a..b]` / `x[a..=b]` 与 `x[a:b]` 同义。
- `abort(msg)` 的类型是“任意”：在任何期望类型的位置都接受，但它的效应是中止（E3010：`->` 装不下）；`assert(cond)` 的类型是 `()`，效应同样是中止。
- `if` 没有 `else` 时类型为 `()`。
- 单行 then 的 `else:` 必须与其在同一行；另起一行会得到针对性的 `E1007`。块形式的 `else:` 与对应 `if` 对齐。
- 只有 `if` 条件根部的 `(expr):` 不识别为 lambda；更深层括号、函数实参等独立表达式里的 `(x): body` 仍按 lambda 解析。例如 `if ((x): x)(1) > 0:` 会进入类型检查并推导 / 检查 lambda，而不是误报括号语法。
- lambda 的参数类型来自期望的函数类型，或由 M5 HM 推断：绑定注解、参数类型、返回类型与调用实参都会传播约束；
  `id := (x): x` 可泛化。调用实参里的 lambda 体只能是单个表达式（括号内换行被吸收），含绑定的块体 lambda 写在绑定右边或函数体里。
- 表达式、类型和嵌套绑定块的最大深度为 200，左结合链也计入；字符串插值的子 parser 深度预算逐级减半。超过限制报 `E1009`，而不是让 Rust 进程栈溢出。
- 前缀 `-` 与二元 `-` 由位置区分：`x - 1` 是减，`f(-1)`、`3 - -2` 里是负号。
- 识别但拒绝的原子 / 形式：`#{`（dict / set 字面量）、空 record `{}`、`x ^ n`（都是 `E4001`）。`case`、`type`、`_`（模式位）、`<-`、`/` `%`、索引与切片自 M4 起接受，局部 `var`、赋值与 cell 捕获自 M7c 起接受。

## 词法

```text
INT         := [0-9]+                      // 任意精度；后接字母是 E1004；1.5 / 1e3 / 1E-3 等 Float 是 E4001
STRING      := '"' (TEXT_CHAR | ESCAPE | INTERP)* '"'     // 不能跨行
CHAR        := "'" (SCALAR_CHAR | ESCAPE) "'"            // 恰好一个 Unicode 标量值；转义集与 String 共用
INTERP      := "{" (IDENT_START | "[") … "}"            // `{` 紧跟标识符或 list 的 `[` 才是插值，内部重新进入普通词法 / 语法；
                                                         // 只接受一个表达式；其他 `{` 是字面量（design/json.eko 的 "{\n" 依赖这一点，设计未明说，待确认）
ESCAPE      := "\n" | "\t" | "\r" | "\\" | "\"" | "\'" | "\/" | "\u{" HEX{1,6} "}"
IDENT_START := [A-Za-z_]
IDENT       := IDENT_START [A-Za-z0-9_]*        // 大写开头是类型 / 构造器名，小写开头是绑定
KEYWORD     := if else case var type test import True False
COMMENT     := "//" … 行尾
```

`\u{…}` 取 1–6 位十六进制且必须表示合法 Unicode 标量值。插值最多嵌套 32 层，超过报 `E4001`；
插值内 record 字面量的 `{` / `}` 参与普通括号配对，不会提前结束外层插值。

运算符与标点（最长匹配）：`!?~>` `!?->` `!~>` `!->` `?~>` `?->` `~>` `->` `<-` `..=` `..` `:=` `==` `!=` `<=` `>=` `&&` `||` `++` `+=` `#{`，以及单个的 `( ) [ ] { } , : . = < > + - * / % ^ ! ? # |`。
