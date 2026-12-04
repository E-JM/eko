//! 源文件：路径、文本、字节偏移到行列的换算。所有 Span 都指向这里的字节偏移。

use std::path::{Path, PathBuf};

#[derive(Debug)]
pub struct SourceFile {
    pub path: PathBuf,
    pub text: String,
    /// 每一行第一个字节的偏移，首项恒为 0。
    line_starts: Vec<usize>,
}

#[derive(Debug)]
pub enum LoadError {
    NotFound,
    Io(std::io::Error),
    InvalidUtf8,
}

impl SourceFile {
    pub fn new(path: PathBuf, text: String) -> SourceFile {
        // 文件开头的 UTF-8 BOM 直接跳过：它不是源码的一部分，Span 从 BOM 之后算起。
        let text = match text.strip_prefix('\u{feff}') {
            Some(rest) => rest.to_string(),
            None => text,
        };
        let mut line_starts = vec![0];
        for (i, b) in text.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(i + 1);
            }
        }
        SourceFile {
            path,
            text,
            line_starts,
        }
    }

    /// 读取文件；不存在与非法 UTF-8 是两种不同的、可区分的错误。
    pub fn load(path: &Path) -> Result<SourceFile, LoadError> {
        let bytes = match std::fs::read(path) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Err(LoadError::NotFound),
            Err(e) => return Err(LoadError::Io(e)),
        };
        match String::from_utf8(bytes) {
            Ok(text) => Ok(SourceFile::new(path.to_path_buf(), text)),
            Err(_) => Err(LoadError::InvalidUtf8),
        }
    }

    /// 1 起始的 (行, 列)。列按字符数而不是字节数，中文注释里也指向正确的字符。
    pub fn line_col(&self, offset: usize) -> (usize, usize) {
        let mut offset = offset.min(self.text.len());
        while !self.text.is_char_boundary(offset) {
            offset -= 1;
        }
        let line = match self.line_starts.binary_search(&offset) {
            Ok(l) => l,
            Err(l) => l - 1,
        };
        let start = self.line_starts[line];
        (line + 1, self.text[start..offset].chars().count() + 1)
    }

    /// 第 `line` 行（1 起始）的文本，不含行尾换行。
    pub fn line_text(&self, line: usize) -> &str {
        let (start, end) = self.line_range(line);
        &self.text[start..end]
    }

    /// 第 `line` 行（1 起始）内容的字节范围，不含行尾换行。
    pub fn line_range(&self, line: usize) -> (usize, usize) {
        let start = self.line_starts[line - 1];
        let end = self
            .line_starts
            .get(line)
            .copied()
            .unwrap_or(self.text.len());
        let mut raw = &self.text[start..end];
        if let Some(stripped) = raw.strip_suffix('\n') {
            raw = stripped;
        }
        if let Some(stripped) = raw.strip_suffix('\r') {
            raw = stripped;
        }
        (start, start + raw.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn src(text: &str) -> SourceFile {
        SourceFile::new(PathBuf::from("t.eko"), text.to_string())
    }

    #[test]
    fn line_col_counts_chars_not_bytes() {
        let s = src("// 注释\nx: Int = 1\n");
        // `x` 在第 10 个字节（注释含两个 3 字节的中文）。
        assert_eq!(s.text.find('x'), Some(10));
        assert_eq!(s.line_col(10), (2, 1));
        assert_eq!(s.line_col(0), (1, 1));
        assert_eq!(s.line_col(6), (1, 5));
        assert_eq!(s.line_col(s.text.len()), (3, 1));
    }

    #[test]
    fn line_text_strips_newlines_and_handles_crlf() {
        let s = src("a\r\nbb\n\nc");
        assert_eq!(s.line_text(1), "a");
        assert_eq!(s.line_text(2), "bb");
        assert_eq!(s.line_text(3), "");
        assert_eq!(s.line_text(4), "c");
        assert_eq!(s.line_range(2), (3, 5));
    }

    #[test]
    fn utf8_bom_is_not_part_of_the_source() {
        let s = src("\u{feff}main: () -> Int = 42\n");
        assert_eq!(s.text, "main: () -> Int = 42\n");
        assert_eq!(s.line_col(0), (1, 1));
        assert_eq!(s.line_text(1), "main: () -> Int = 42");
    }

    #[test]
    fn missing_file_is_a_distinct_error() {
        let err = SourceFile::load(Path::new("/nonexistent/dir/file.eko")).unwrap_err();
        assert!(matches!(err, LoadError::NotFound));
    }
}
