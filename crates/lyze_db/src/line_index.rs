use std::sync::Arc;

use ::line_index::{LineIndex, TextSize, WideEncoding, WideLineCol};

use crate::db::Db;
use crate::file::SourceFile;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PositionEncoding {
    Utf8,
    Utf16,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub struct SourceLineIndex {
    inner: LineIndex,
}

impl SourceLineIndex {
    pub fn new(text: &str) -> Self {
        Self {
            inner: LineIndex::new(text),
        }
    }

    pub fn line_col(&self, offset: u32, encoding: PositionEncoding, text: &str) -> LineCol {
        let max_len = text.len().min(u32::from(self.inner.len()) as usize);
        let idx = floor_char_boundary(text, (offset as usize).min(max_len));

        let Some(utf8) = self.inner.try_line_col(TextSize::from(idx as u32)) else {
            return LineCol { line: 0, col: 0 };
        };

        let col = match encoding {
            PositionEncoding::Utf8 => utf8.col,
            PositionEncoding::Utf16 => self
                .inner
                .to_wide(WideEncoding::Utf16, utf8)
                .map(|wide: WideLineCol| wide.col)
                .unwrap_or_else(|| {
                    let line_start = self
                        .inner
                        .line(utf8.line)
                        .map(|r| u32::from(r.start()) as usize)
                        .unwrap_or(0)
                        .min(text.len());
                    text[line_start..idx].encode_utf16().count() as u32
                }),
        };

        LineCol {
            line: utf8.line,
            col,
        }
    }

    pub fn offset(&self, pos: LineCol, encoding: PositionEncoding, text: &str) -> u32 {
        let Some(range) = self.inner.line(pos.line) else {
            return text.len().min(u32::MAX as usize) as u32;
        };

        let start = (u32::from(range.start()) as usize).min(text.len());
        let end = (u32::from(range.end()) as usize).min(text.len());
        let content = text[start..end]
            .strip_suffix('\n')
            .unwrap_or(&text[start..end]);
        let content = content.strip_suffix('\r').unwrap_or(content);

        let col_bytes = match encoding {
            PositionEncoding::Utf8 => {
                floor_char_boundary(content, (pos.col as usize).min(content.len()))
            }
            PositionEncoding::Utf16 => utf16_col_to_byte_offset(content, pos.col as usize),
        };

        (start + col_bytes).min(u32::MAX as usize) as u32
    }

    pub fn apply_incremental_edit(
        text: &str,
        start: LineCol,
        end: LineCol,
        encoding: PositionEncoding,
        replacement: &str,
    ) -> String {
        let idx = Self::new(text);
        let a = idx.offset(start, encoding, text) as usize;
        let b = idx.offset(end, encoding, text) as usize;
        let (s, e) = if a <= b { (a, b) } else { (b, a) };

        let mut out = String::with_capacity(text.len().saturating_sub(e - s) + replacement.len());
        out.push_str(&text[..s]);
        out.push_str(replacement);
        out.push_str(&text[e..]);
        out
    }
}

fn floor_char_boundary(text: &str, mut idx: usize) -> usize {
    while idx > 0 && !text.is_char_boundary(idx) {
        idx -= 1;
    }
    idx
}

fn utf16_col_to_byte_offset(content: &str, target: usize) -> usize {
    let mut utf16_units = 0usize;
    for (byte_idx, ch) in content.char_indices() {
        let next_units = utf16_units + ch.len_utf16();
        if utf16_units >= target || next_units > target {
            return byte_idx;
        }
        utf16_units = next_units;
    }
    content.len()
}

#[salsa::tracked]
pub fn line_index(db: &dyn Db, file: SourceFile) -> Arc<SourceLineIndex> {
    Arc::new(SourceLineIndex::new(file.text(db)))
}
