# MVP 文法

随实现维护的规范文法。只列 MVP 接受的产生式；词法器认出但 parser 不接受的 token 在 `support.md` 里标为“未支持”。
记号：`*` 零或多次，`+` 一或多次，`?` 可选；`NEWLINE` / `INDENT` / `DEDENT` 是布局 token（括号内换行被吸收）。

## 布局

```text
program     := (NEWLINE* decl)* NEWLINE* EOF
decl        := NAME ":" type "=" body
body        := NEWLINE INDENT block DEDENT          // 块形式
             | expr                                 // 单行形式
block       := (NEWLINE* item)+                     
item        := NAME ":" type "=" rhs                // 局部绑定
             | expr                                 // 只有最后一个 item 可以是 expr
rhs         := NEWLINE INDENT block DEDENT | expr
```

顶层声明从行首开始；缩进只用空格，Tab 在任何位置都报 `E1005`；`DEDENT` 一次可以连续出现多个，每个关闭一层块。文件开头的 UTF-8 BOM 被跳过。

## 类型

```text
type         := NAME type_atom*            // 无参数时是类型名；有参数时是类型应用，检查报 E4001
              | list_type | record_type | paren_type
type_atom    := NAME | list_type | record_type | paren_type
list_type    := "[" type "]"
record_type  := "{" type_field ("," type_field)* "}"
type_field   := NAME ":" type
paren_type   := "(" ")" ("->" type)?
              | "(" param ("," param)* ")" ("->" type)?
param        := NAME ":" type | type        // 函数参数名只是文档，不参与类型相等
```

- 类型名包括 `Int` `Bool` `String` `Char`；其他名字在检查时报 `E3002`。`[T]` 是内建 list 结构类型，
  不是泛型类型应用。
- 非空括号后接 `->` 与返回类型时是函数类型；`() -> T` 是无参函数类型。纯函数类型是普通值类型，
  可以出现在参数、返回类型与绑定注解里（M3a）。parser 也认识其他效应箭头，但检查时报 `E4001`。
- 非空括号后没有箭头且参数全部无名时，一个参数是括号类型（`(Int)` 就是 `Int`），两个或更多参数是
  tuple 类型；有名字却省略箭头 / 返回类型时报 `E4001`。箭头只能跟在括号参数表后面。
- tuple 类型至少两个元素，record 类型至少一个字段；`(T)` 不是单元素 tuple。空 record `{}` 报 `E4001`。
  容器类型、函数参数表都不接受尾随逗号。

## 表达式（Pratt，绑定力低 → 高）

```text
expr         := or
or           := and ("||" and)*            // 1
and          := cmp ("&&" cmp)*            // 3
cmp          := sum (("==" | "!=" | "<" | ">" | "<=" | ">=") sum)*   // 5
sum          := product (("+" | "-" | "++") product)*                 // 7
product      := unary (("*" | "/" | "%") unary)*                     // 9
unary        := "-" unary | unary_pow      // 前缀 -，11
unary_pow    := postfix ("^" unary)?       // 右结合，11；/ % ^ 检查报 E4001
postfix      := atom ("(" args? ")" | "." NAME)*                      // 20
args         := expr ("," expr)*
atom         := INT | CHAR | STRING | "True" | "False" | "(" ")"
              | NAME
              | "(" expr ")"               // 括号表达式，不是单元素 tuple
              | tuple | list | record
              | lambda
              | "if" expr ":" branch ("else" ":" branch)?
tuple        := "(" expr ("," expr)+ ")"   // 至少两个元素
list         := "[" (expr ("," expr)*)? "]"
record       := "{" record_field ("," record_field)* "}"
record_field := NAME ":" expr
lambda       := "(" params? ")" ":" branch // 参数只写名字；类型注解与 _ 通配报 E4001
params       := NAME ("," NAME)*
branch       := NEWLINE INDENT block DEDENT | expr
```

- tuple / list / record 字面量分别写成 `(a, b)`、`[a, b]`、`{x: a, y: b}`；`[]` 是空 list，
  `(a)` 是括号表达式，record 至少一个字段。空 record `{}` 报 `E4001`。这些字面量、调用实参与
  lambda 参数表都不接受尾随逗号。
- 后缀调用与字段读取可以链式组合（`r.f(1).x`）。`x.f` 的语法普遍接受，但类型检查只对 record
  字段读取开放；record 的函数字段可以调用。其他方法调用 / UFCS 报 `E4001`。索引与切片不是后缀产生式。

- `if` 没有 `else` 时类型为 `()`。
- 单行 then 的 `else:` 必须与其在同一行；另起一行会得到针对性的 `E1007`。块形式的 `else:` 与对应 `if` 对齐。
- 只有 `if` 条件根部的 `(expr):` 不识别为 lambda；更深层括号、函数实参等独立表达式里的 `(x): body` 仍按 lambda 解析。例如 `if ((x): x)(1) > 0:` 会进入类型检查并报 `E3006`，而不是误报括号语法。
- lambda 的参数类型来自期望的函数类型：绑定注解、参数类型、返回类型、期望函数类型的 `if` 分支；
  推断位遇到 lambda 报 `E3006`。调用实参里的 lambda 体只能是单个表达式（括号内换行被吸收），
  含绑定的块体 lambda 写在绑定右边或函数体里。
- 表达式、类型和嵌套绑定块的最大深度为 200，左结合链也计入；字符串插值的子 parser 深度预算逐级减半。超过限制报 `E1009`，而不是让 Rust 进程栈溢出。
- 前缀 `-` 与二元 `-` 由位置区分：`x - 1` 是减，`f(-1)`、`3 - -2` 里是负号。
- 识别但拒绝的原子 / 形式：`#{`（dict / set 字面量）、`case`、`var`、`_`、空 record `{}`（都是 `E4001`）。

## 词法

```text
INT         := [0-9]+                      // 任意精度；后接字母是 E1004；1.5 / 1e3 / 1E-3 等 Float 是 E4001
STRING      := '"' (TEXT_CHAR | ESCAPE | INTERP)* '"'     // 不能跨行
CHAR        := "'" (SCALAR_CHAR | ESCAPE) "'"            // 恰好一个 Unicode 标量值；转义集与 String 共用
INTERP      := "{" IDENT_START … "}"                      // `{` 紧跟标识符起始字符才是插值，内部重新进入普通词法 / 语法；
                                                         // 只接受一个表达式；其他 `{` 是字面量（json.eko 的 "{\n" 依赖这一点，设计未明说，待确认）
ESCAPE      := "\n" | "\t" | "\r" | "\\" | "\"" | "\'" | "\/" | "\u{" HEX{1,6} "}"
IDENT_START := [A-Za-z_]
IDENT       := IDENT_START [A-Za-z0-9_]*
KEYWORD     := if else case var type test import True False
COMMENT     := "//" … 行尾
```

`\u{…}` 取 1–6 位十六进制且必须表示合法 Unicode 标量值。插值最多嵌套 32 层，超过报 `E4001`；
插值内 record 字面量的 `{` / `}` 参与普通括号配对，不会提前结束外层插值。

运算符与标点（最长匹配）：`!?~>` `!?->` `!~>` `!->` `?~>` `?->` `~>` `->` `<-` `..=` `..` `:=` `==` `!=` `<=` `>=` `&&` `||` `++` `#{`，以及单个的 `( ) [ ] { } , : . = < > + - * / % ^ ! ? # |`。
