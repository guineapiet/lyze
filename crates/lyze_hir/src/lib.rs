mod html;
mod js;

pub use crate::html::{html_script_body, html_source_map, html_structure, html_syntax_diagnostics};
pub use crate::js::{unit_parse_mode, unit_syntax_diagnostics};
pub use lyze_syntax::{
    BaseHref, DiagnosticLabel, HtmlSourceMap, HtmlStructure, JsParseMode, ScriptDescriptor,
    ScriptKind, ScriptSpans, SyntaxDiagnostic, TextSpan,
};
