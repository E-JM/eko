//! 诊断：错误码、级别、主位置、相关位置与 help。
//!
//! 用户源码错误永远是 `Diagnostic`，不是 Rust panic；内部不变量失败用 `Level::Internal`
//! 单独标记，不伪装成语法错误。测试关注错误码与位置，不只比较整段字符串。

use crate::source::SourceFile;
use crate::span::Span;

pub mod codes {
    pub const IO: &str = "E0001";
    pub const INVALID_UTF8: &str = "E0002";
    pub const NO_ENTRY: &str = "E0003";
    // 词法
    pub const INVALID_CHAR: &str = "E1001";
    pub const UNTERMINATED_STRING: &str = "E1002";
    pub const INVALID_ESCAPE: &str = "E1003";
    pub const INVALID_INT: &str = "E1004";
    pub const BAD_INDENT: &str = "E1005";
    pub const UNMATCHED_BRACKET: &str = "E1006";
    // 语法
    pub const SYNTAX: &str = "E1007";
    pub const BLOCK_END: &str = "E1008";
    pub const NESTING: &str = "E1009";
    /// M8 迁移期旧表面语法的弃用警告；M9 删除双读后不再产生。
    pub const DEPRECATED: &str = "E1010";
    // 名称解析
    pub const DUPLICATE_DEF: &str = "E2001";
    pub const UNDEFINED_NAME: &str = "E2002";
    pub const FORWARD_REF: &str = "E2003";
    pub const IMPORT_CYCLE: &str = "E2004";
    pub const AMBIGUOUS_NAME: &str = "E2005";
    // 类型检查
    pub const TYPE_MISMATCH: &str = "E3001";
    pub const UNKNOWN_TYPE: &str = "E3002";
    pub const ARITY: &str = "E3003";
    pub const NOT_CALLABLE: &str = "E3004";
    pub const BRANCH_MISMATCH: &str = "E3005";
    pub const NO_INFER: &str = "E3007";
    pub const NON_EXHAUSTIVE: &str = "E3008";
    pub const UNREACHABLE: &str = "E3009";
    /// 声明的箭头装不下函数体的效应（如 `->` 的函数体可能中止）。
    pub const EFFECT_MISMATCH: &str = "E3010";
    /// UFCS 方法候选遮蔽了可直接接收原值的自由函数。
    pub const UFCS_SHADOW: &str = "E3011";
    /// 声明的箭头比函数体实际效应宽（如 `~>` 的函数体是纯的），建议收窄。
    pub const WIDE_ARROW: &str = "E3012";
    // 支持范围
    pub const UNSUPPORTED: &str = "E4001";
    // 运行时 / 内部
    pub const RUNTIME: &str = "E5001";
    /// VM panic：`/ 0`、越界索引、`assert` 失败、`abort`。中止不是 `Err`，也不是内部错误。
    pub const PANIC: &str = "E5002";
    pub const INTERNAL: &str = "I0001";
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Level {
    Error,
    /// 警告不阻止代码生成；例如 UFCS 方法遮蔽自由函数（M6）。
    Warning,
    /// VM 中止（M4）：`~>` 通道真的停了。是用户可见的运行时失败，退出码 1，
    /// 渲染成 `panic[…]`，与 Rust panic（编译器 bug）区分。
    Panic,
    /// 编译器内部不变量失败，不伪装成用户错误；退出码 101。
    Internal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub message: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub level: Level,
    pub code: &'static str,
    pub message: String,
    pub span: Option<Span>,
    pub labels: Vec<Label>,
    pub help: Option<String>,
}

impl Diagnostic {
    pub fn error(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            level: Level::Error,
            code,
            message: message.into(),
            span: Some(span),
            labels: Vec::new(),
            help: None,
        }
    }

    pub fn warning(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            level: Level::Warning,
            code,
            message: message.into(),
            span: Some(span),
            labels: Vec::new(),
            help: None,
        }
    }

    pub fn internal(
        code: &'static str,
        span: Option<Span>,
        message: impl Into<String>,
    ) -> Diagnostic {
        Diagnostic {
            level: Level::Internal,
            code,
            message: message.into(),
            span,
            labels: Vec::new(),
            help: None,
        }
    }

    /// VM 中止（`E5002`）：位置来自出错的指令。
    pub fn panic(code: &'static str, span: Span, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            level: Level::Panic,
            code,
            message: message.into(),
            span: Some(span),
            labels: Vec::new(),
            help: None,
        }
    }

    pub fn with_label(mut self, span: Span, message: impl Into<String>) -> Diagnostic {
        self.labels.push(Label {
            span,
            message: message.into(),
        });
        self
    }

    pub fn with_help(mut self, help: impl Into<String>) -> Diagnostic {
        self.help = Some(help.into());
        self
    }

    pub fn is_error(&self) -> bool {
        self.level != Level::Warning
    }
}

pub fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(Diagnostic::is_error)
}

/// 渲染成类似 rustc 的文本。`source` 为 `None` 时只有首行（例如读文件失败）。
pub fn render(diag: &Diagnostic, source: Option<&SourceFile>) -> String {
    render_with(diag, |span| source.map(|src| (src, span)))
}

/// 多文件渲染：`locate` 把每个全局 Span 映射到所属文件与文件内 Span，
/// 主位置和每个 label 分别调用，因此 label 可以落在与主位置不同的文件。
/// `locate` 返回 `None` 时只省略该处的位置与 snippet，不 panic。
pub fn render_with<'a>(
    diag: &Diagnostic,
    mut locate: impl FnMut(Span) -> Option<(&'a SourceFile, Span)>,
) -> String {
    let level = match diag.level {
        Level::Error => "error",
        Level::Warning => "warning",
        Level::Panic => "panic",
        Level::Internal => "internal error",
    };
    let mut out = format!("{level}[{}]: {}\n", diag.code, diag.message);
    if let Some(span) = diag.span {
        if let Some((src, local)) = locate(span) {
            out.push_str(&format!("  --> {}\n", location(src, local)));
            out.push_str(&snippet(src, local, ""));
        }
    }
    for label in &diag.labels {
        if let Some((src, local)) = locate(label.span) {
            out.push_str(&format!("  ::: {}\n", location(src, local)));
            out.push_str(&snippet(src, local, &format!(" {}", label.message)));
        }
    }
    if let Some(help) = &diag.help {
        out.push_str(&format!("   = help: {help}\n"));
    }
    out
}

/// Span 夹到所在行之后的位置：任何 Span 都不能让渲染 panic。
struct Placed {
    line: usize,
    col: usize,
    start: usize,
    end: usize,
    /// 行末（不含换行）的字节偏移；Span 超过它说明跨行或指向换行符本身。
    line_end: usize,
}

/// 指向换行符的位置（CRLF 里 `\n` 在 `\r` 之后）显示成行尾之后的一格，
/// 而不是负长度切片；超出文本的位置夹回文本末尾。
fn place(src: &SourceFile, span: Span) -> Placed {
    let text_len = src.text.len();
    let span_start = span.start.min(span.end).min(text_len);
    let span_end = span.end.max(span.start).min(text_len);
    let (line, _) = src.line_col(span_start);
    let (line_start, line_end) = src.line_range(line);
    let start = span_start.clamp(line_start, line_end);
    let end = span_end.clamp(start, line_end);
    let col = src.text[line_start..start].chars().count() + 1;
    Placed {
        line,
        col,
        start,
        end,
        line_end,
    }
}

fn location(src: &SourceFile, span: Span) -> String {
    let p = place(src, span);
    format!("{}:{}:{}", src.path.display(), p.line, p.col)
}

fn snippet(src: &SourceFile, span: Span, note: &str) -> String {
    let p = place(src, span);
    let text = src.line_text(p.line);
    let width = src.text[p.start..p.end].chars().count().max(1);
    let line_no = p.line.to_string();
    let gutter = " ".repeat(line_no.len() + 2);
    let carets = format!(
        "{}{}{}",
        " ".repeat(p.col - 1),
        "^".repeat(width),
        if p.line_end < span.end.max(span.start).min(src.text.len()) {
            "..."
        } else {
            ""
        }
    );
    format!(" {line_no} | {text}\n{gutter}| {carets}{note}\n{gutter}|\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    fn src(text: &str) -> SourceFile {
        SourceFile::new(PathBuf::from("demo.eko"), text.to_string())
    }

    #[test]
    fn render_points_at_line_and_char_column() {
        let source = src("// 名字\ndouble: (x: Int) -> Int = x * 2\n");
        let diag = Diagnostic::error(codes::UNDEFINED_NAME, Span::new(36, 37), "未定义的名字 `x`")
            .with_help("构造器与和类型尚未支持");
        let text = render(&diag, Some(&source));
        // 字节 36 是第 2 行第 27 个字符：等号后面的 `x`。
        assert!(text.contains("error[E2002]: 未定义的名字 `x`\n"), "{text}");
        assert!(text.contains("  --> demo.eko:2:27\n"), "{text}");
        assert!(
            text.contains(" 2 | double: (x: Int) -> Int = x * 2\n"),
            "{text}"
        );
        let caret_line = format!("   | {}^\n", " ".repeat(26));
        assert!(text.contains(&caret_line), "{text}");
        assert!(
            text.contains("   = help: 构造器与和类型尚未支持\n"),
            "{text}"
        );
    }

    #[test]
    fn render_related_label_and_multi_line_span() {
        let source = src("f: () -> Int = 1\nf: () -> Int = 2\n");
        let diag = Diagnostic::error(codes::DUPLICATE_DEF, Span::new(17, 18), "重复定义 `f`")
            .with_label(Span::new(0, 1), "第一次在这里定义");
        let text = render(&diag, Some(&source));
        assert!(text.contains("  ::: demo.eko:1:1\n"), "{text}");
        assert!(text.contains("   | ^ 第一次在这里定义\n"), "{text}");

        let multi = Diagnostic::error(codes::SYNTAX, Span::new(0, 18), "跨行");
        let text = render(&multi, Some(&source));
        // 第 1 行 16 个字符全部标出，跨行部分用省略号
        let expected = format!("   | {}...\n", "^".repeat(16));
        assert!(text.contains(&expected), "{text}");
    }

    #[test]
    fn render_crlf_newline_span_does_not_slice_backwards() {
        let source = src("f: () -> Int = 1 +\r\nnext: Int = 2\r\n");
        let newline = source.text.find('\n').unwrap();
        let text = render(
            &Diagnostic::error(codes::SYNTAX, Span::at(newline), "行尾错误"),
            Some(&source),
        );
        // 行内容有 18 个字符，指向 CRLF 的 `\n` 时标在行尾后的第 19 列。
        assert!(text.contains("  --> demo.eko:1:19\n"), "{text}");
        assert!(text.contains(" 1 | f: () -> Int = 1 +\n"), "{text}");

        // 即使内部调用者给了越界 Span，诊断渲染也应夹回合法范围。
        let text = render(
            &Diagnostic::error(codes::SYNTAX, Span::at(usize::MAX), "越界位置"),
            Some(&source),
        );
        assert!(text.contains("越界位置"), "{text}");
    }

    #[test]
    fn render_with_maps_labels_to_different_files() {
        let a = src("main: () -> Int = f\n");
        let b = SourceFile::new(PathBuf::from("b.eko"), "f: Int = 1\n".to_string());
        let a_len = a.text.len();
        // 全局 Span：a 占 [0, a_len)，b 紧随其后；locate 换算成文件内 Span。
        let locate = |span: Span| {
            if span.start < a_len {
                Some((&a, span))
            } else {
                Some((&b, Span::new(span.start - a_len, span.end - a_len)))
            }
        };
        let diag = Diagnostic::error(codes::UNDEFINED_NAME, Span::new(18, 19), "未定义的名字 `f`")
            .with_label(Span::new(a_len, a_len + 1), "在这里定义");
        let text = render_with(&diag, locate);
        // 主位置在 a.eko，label 在 b.eko。
        assert!(text.contains("  --> demo.eko:1:19\n"), "{text}");
        assert!(text.contains(" 1 | main: () -> Int = f\n"), "{text}");
        assert!(text.contains("  ::: b.eko:1:1\n"), "{text}");
        assert!(text.contains(" 1 | f: Int = 1\n"), "{text}");
        assert!(text.contains("   | ^ 在这里定义\n"), "{text}");
    }

    #[test]
    fn render_with_omits_unlocatable_spans_without_panic() {
        let diag = Diagnostic::error(codes::SYNTAX, Span::at(0), "语法错误")
            .with_label(Span::at(5), "相关位置");
        let text = render_with(&diag, |_| None);
        assert_eq!(text, "error[E1007]: 语法错误\n");
    }

    #[test]
    fn render_without_source_and_warning_level() {
        let diag = Diagnostic::error(codes::NO_ENTRY, Span::default(), "没有 main");
        assert_eq!(render(&diag, None), "error[E0003]: 没有 main\n");
        let warn = Diagnostic {
            level: Level::Warning,
            ..Diagnostic::error(codes::UNSUPPORTED, Span::at(0), "w")
        };
        assert!(render(&warn, None).starts_with("warning[E4001]: w\n"));
        assert!(!warn.is_error());
        assert!(diag.is_error());
        assert!(Diagnostic::internal(codes::INTERNAL, None, "ice").is_error());
        // VM 中止是独立的用户诊断：panic 前缀、PANIC 码、有位置、算错误
        let p = Diagnostic::panic(codes::PANIC, Span::new(14, 18), "中止：除数为 0");
        let text = render(&p, Some(&src("f: () ~> Int = 1 / 0\n")));
        assert!(
            text.contains("panic[E5002]: 中止：除数为 0\n  --> demo.eko:1:15\n"),
            "{text}"
        );
        assert!(p.is_error() && p.level != Level::Internal);
    }
}
