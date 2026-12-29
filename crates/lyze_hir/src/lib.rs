mod hir;
mod html;
mod js;
mod lower;

pub use crate::hir::{
    ArrayItem, AssignOp, AssignTarget, BinaryOp, BindingData, BindingId, BindingKind, ClassData,
    ClassField, ClassMethod, Expr, ExprId, FunctionData, HirSourceMap, HirUnit, ImportSpec,
    LogicalOp, ObjectProp, ParamData, Pattern, Redeclaration, RedeclarationSpan, RefId,
    ReferenceData, ScopeData, ScopeId, ScopeKind, Stmt, StmtId, SwitchCase, TopLevelDecl, UnaryOp,
    VarDeclarator,
};
pub use crate::html::{
    html_importmap_data, html_importmap_diagnostics, html_importmap_source_map, html_script_body,
    html_source_map, html_structure, html_syntax_diagnostics,
};
pub use crate::js::{unit_hir, unit_parse_mode, unit_source_map, unit_syntax_diagnostics};
pub use lyze_syntax::{
    BaseHref, DiagnosticLabel, HtmlSourceMap, HtmlStructure, ImportMapData, ImportMapDiagnostic,
    ImportMapDiagnosticSeverity, ImportMapSourceMap, JsParseMode, ScriptDescriptor, ScriptKind,
    ScriptSpans, SyntaxDiagnostic, TextSpan,
};
