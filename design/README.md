# 语言设计

本目录的 11 个 `.eko` 文件是 eko 的语言设计草案。文件 = 模块，模块名取文件 stem，目录本身不参与模块名。

阅读顺序与各文件职责见根目录 [README.md](../README.md#阅读顺序)。文档里用 `tour.eko`、`core.eko` 这类简称时，均指本目录下的文件。

| 文件 | 主题 |
|---|---|
| [tour.eko](tour.eko) | 语言巡览：模块、绑定、类型、函数、容器、运算与索引、Char 与 String、控制流 |
| [core.eko](core.eko) | 语言保证与 stdlib 孪生：TCO、任意精度 `Int`、持久化 list、String 表示、内存模型 |
| [types.eko](types.eko) | 类型细则：参数位、签名省略、newtype 与上行图、协变、UFCS |
| [effects.eko](effects.eko) | 效应系统：七种箭头、闭包与 `var`、`<-`、文件 I/O 与资源 |
| [errors.eko](errors.eko) | 错误：和类型、只平铺、按组匹配、stdlib 错误类型 |
| [extern.eko](extern.eko) | FFI 与能力：extern 承诺、`!` 必有来源、不透明能力 |
| [thread.eko](thread.eko) | 并发与测试能力：两层并行、`spawn` / `join`、`Test` |
| [units.eko](units.eko) | 量纲：opt-in，不用量纲的代码不多写一个字符 |
| [json.eko](json.eko) | JSON：和类型承载值、递归下降解析、序列化 |
| [todo.eko](todo.eko) | 完整示例：JSON 持久化 + 交互 REPL |
| [trip.eko](trip.eko) | 第二个完整小程序：量纲自驾账本 |
