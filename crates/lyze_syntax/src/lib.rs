#![deny(unsafe_code)]

mod html;
mod js;
mod span;

pub use html::{
    BaseHref, HtmlParseResult, HtmlSourceMap, HtmlStructure, ScriptDescriptor, ScriptKind,
    ScriptSpans, parse_html,
};
pub use js::{JsParseMode, parse_js_diagnostics, parse_js_with};
pub use span::{DiagnosticLabel, SyntaxDiagnostic, TextSpan};
