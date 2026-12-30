mod parser;
#[cfg(test)]
mod tests;
mod value;

use crate::span::TextSpan;

type SpecifierEntries = Vec<(Box<str>, Box<str>)>;
type SpecifierSpans = Vec<(TextSpan, TextSpan)>;

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ImportMapData {
    pub imports: SpecifierEntries,
    pub scopes: Vec<(Box<str>, SpecifierEntries)>,
    pub integrity: SpecifierEntries,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImportMapSourceMap {
    pub import_spans: SpecifierSpans,
    pub scope_spans: Vec<(TextSpan, SpecifierSpans)>,
    pub integrity_spans: SpecifierSpans,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ImportMapDiagnosticSeverity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ImportMapDiagnostic {
    pub severity: ImportMapDiagnosticSeverity,
    pub message: String,
    pub span: TextSpan,
}

impl ImportMapDiagnostic {
    pub fn offset_by(&self, base: u32) -> Self {
        Self {
            severity: self.severity,
            message: self.message.clone(),
            span: self.span.offset_by(base),
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ImportMapParseResult {
    pub data: ImportMapData,
    pub source_map: ImportMapSourceMap,
    pub diagnostics: Vec<ImportMapDiagnostic>,
}

pub fn parse_importmap(raw_json: &str) -> ImportMapParseResult {
    let mut parser = parser::Parser::new(raw_json);
    parser.parse_root();
    parser.into_result()
}
