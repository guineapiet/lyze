#![deny(unsafe_code)]

mod html;
mod importmap;
mod js;
mod span;

pub use html::{
    BaseHref, HtmlParseResult, HtmlSourceMap, HtmlStructure, ScriptDescriptor, ScriptKind,
    ScriptSpans, parse_html,
};
pub use importmap::{
    ImportMapData, ImportMapDiagnostic, ImportMapDiagnosticSeverity, ImportMapParseResult,
    ImportMapSourceMap, parse_importmap,
};
pub use js::{JsParseMode, parse_js_diagnostics, parse_js_with};
pub use span::{DiagnosticLabel, SyntaxDiagnostic, TextSpan};
