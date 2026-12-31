#![deny(unsafe_code)]

mod html;
mod importmap;
mod js;
mod jsdoc;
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
pub use jsdoc::{
    DtsExport, JsDocInfo, JsDocParam, JsDocTemplateDecl, ParsedJsDoc, TypeDefDecl, TypeExpr,
    TypeExprFnSig, TypeExprParam, TypeExprProp, extract_all_typedefs, extract_leading_jsdoc,
    parse_jsdoc_block, parse_type_expr,
};
pub use span::{DiagnosticLabel, SyntaxDiagnostic, TextSpan};
