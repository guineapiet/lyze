#![deny(unsafe_code)]

mod canon_f64;
mod early_errors;
mod early_errors_expr;
mod html;
mod ide_scan;
mod importmap;
mod js;
mod jsdoc;
mod span;

pub use canon_f64::CanonF64;

pub use html::{
    BaseHref, HtmlDomAttr, HtmlDomElement, HtmlParseResult, HtmlSourceMap, HtmlStructure,
    ScriptDescriptor, ScriptKind, ScriptSpans, parse_html,
};
pub use ide_scan::{
    CallScanContext, count_top_level_commas, find_matching_open_paren, repair_unclosed_calls,
    scan_call_context,
};
pub use importmap::{
    ImportMapData, ImportMapDiagnostic, ImportMapDiagnosticSeverity, ImportMapParseResult,
    ImportMapSourceMap, parse_importmap,
};
pub use js::{JsParseMode, parse_js_diagnostics, parse_js_with, parse_js_with_parse_flag};
pub use jsdoc::{
    DtsExport, JsDocInfo, JsDocParam, JsDocTemplateDecl, ParsedJsDoc, TypeDefDecl, TypeExpr,
    TypeExprFnSig, TypeExprParam, TypeExprProp, extract_all_typedefs, extract_leading_jsdoc,
    parse_jsdoc_block, parse_type_expr,
};
pub use span::{DiagnosticLabel, SyntaxDiagnostic, TextSpan};
