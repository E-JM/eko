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
type        := atom ("->" type)?          // 仅 `(`…`)` 之后可接箭头
             | NAME atom+                 // 类型应用，parser 记录，检查报 E4001
atom        := NAME                        // Int Bool String；其他名字在检查时报 E3002
             | "(" ")"                     // ()
             | "(" ")" "->" type            // 无参函数类型
             | "(" param ("," param)* ")" ("->" type)?
             | "[" type "]"                // 未支持
param       := NAME ":" type | type        // 名字只是文档，不参与类型相等
```

纯函数类型（`->` + 返回类型写全）是普通值类型，可以出现在参数与绑定注解里（M3a）；
箭头不是 `->`、返回类型或箭头省略，都报 `E4001`。

## 表达式（Pratt，绑定力低 → 高）

```text
expr        := or
or          := and ("||" and)*             // 1
and         := cmp ("&&" cmp)*             // 3
cmp         := sum (("==" | "!=" | "<" | ">" | "<=" | ">=") sum)*   // 5
sum         := product (("+" | "-") product)*                       // 7
product     := unary (("*" | "/" | "%") unary)*                     // 9
unary       := "-" unary_pow               // 前缀 -，11
unary_pow   := postfix ("^" unary_pow)?    // 右结合，11；/ % ^ 检查报 E4001
postfix     := atom ("(" args? ")")*       // 调用，20；"." NAME 记录为字段访问，检查报 E4001
args        := expr ("," expr)*
atom        := INT | STRING | "True" | "False" | "(" ")"
             | NAME
             | "(" expr ")"                // "(a, b)" 是元组，报 E4001
             | lambda
             | "if" expr ":" branch ("else" ":" branch)?
lambda      := "(" params? ")" ":" branch  // 参数只写名字；类型注解与 _ 通配报 E4001
params      := NAME ("," NAME)*
branch      := NEWLINE INDENT block DEDENT | expr
```

- `if` 没有 `else` 时类型为 `()`。
- 单行 then 的 `else:` 必须与其在同一行；另起一行会得到针对性的 `E1007`。块形式的 `else:` 与对应 `if` 对齐。
- 只有 `if` 条件根部的 `(expr):` 不识别为 lambda；更深层括号、函数实参等独立表达式里的 `(x): body` 仍按 lambda 解析。例如 `if ((x): x)(1) > 0:` 会进入类型检查并报 `E3006`，而不是误报括号语法。
- lambda 的参数类型来自期望的函数类型：绑定注解、参数类型、返回类型、期望函数类型的 `if` 分支；
  推断位遇到 lambda 报 `E3006`。调用实参里的 lambda 体只能是单个表达式（括号内换行被吸收），
  含绑定的块体 lambda 写在绑定右边或函数体里。
- 表达式、类型和嵌套绑定块的最大深度为 200，左结合链也计入；字符串插值的子 parser 深度预算逐级减半。超过限制报 `E1009`，而不是让 Rust 进程栈溢出。
- 前缀 `-` 与二元 `-` 由位置区分：`x - 1` 是减，`f(-1)`、`3 - -2` 里是负号。
- 识别但拒绝的原子：`[`、`{`、`#{`、`case`、`var`、`_`、字符字面量（都是 `E4001`）。

## 词法

```text
INT         := [0-9]+                      // 任意精度；后接字母是 E1004；1.5 / 1e3 / 1E-3 等 Float 是 E4001
STRING      := '"' (CHAR | ESCAPE | INTERP)* '"'          // 不能跨行
INTERP      := "{" IDENT_START … "}"                      // `{` 紧跟标识符起始字符才是插值，内部重新进入普通词法 / 语法；
                                                         // 其他 `{` 是字面量（json.eko 的 "{\n" 依赖这一点，设计未明说，待确认）
ESCAPE      := "\n" | "\t" | "\r" | "\\" | "\"" | "\'" | "\/" | "\u{" HEX{1,6} "}"
IDENT       := [A-Za-z_][A-Za-z0-9_]*
KEYWORD     := if else case var type test import True False
COMMENT     := "//" … 行尾
```

运算符与标点（最长匹配）：`!?~>` `!?->` `!~>` `!->` `?~>` `?->` `~>` `->` `<-` `..=` `..` `:=` `==` `!=` `<=` `>=` `&&` `||` `++` `#{`，以及单个的 `( ) [ ] { } , : . = < > + - * / % ^ ! ? # |`。
