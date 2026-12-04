//! 源码位置：稳定的字节偏移范围，由 `SourceFile` 转成行列。

/// 半开区间 `[start, end)`，字节偏移。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Span {
        Span { start, end }
    }

    /// 零宽位置。
    pub fn at(pos: usize) -> Span {
        Span {
            start: pos,
            end: pos,
        }
    }

    /// 从 `self.start` 到 `end.end`。
    pub fn to(self, end: Span) -> Span {
        Span {
            start: self.start,
            end: end.end,
        }
    }
}
