mod dts;
mod dts_types;
mod hir;
mod html;
mod js;
mod lower;

pub use crate::hir::{
    ArrayItem, AssignOp, AssignTarget, BinaryOp, BindingData, BindingId, BindingKind, CallArg,
    ClassData, ClassField, ClassMethod, ClassMethodKind, Expr, ExprId, FunctionData, HirSourceMap,
    HirUnit, ImportSpec, LogicalOp, ObjectProp, ParamData, Pattern, Redeclaration,
    RedeclarationSpan, RefId, ReferenceData, ScopeData, ScopeId, ScopeKind, Stmt, StmtId,
    SwitchCase, TopLevelDecl, UnaryOp, VarDeclarator,
};
pub use crate::html::{
    html_dom_elements, html_importmap_data, html_importmap_diagnostics, html_importmap_source_map,
    html_script_body, html_source_map, html_structure, html_syntax_diagnostics,
};
pub use crate::js::{unit_hir, unit_parse_mode, unit_source_map, unit_syntax_diagnostics};
pub use lyze_syntax::{
    BaseHref, CanonF64, DiagnosticLabel, DtsExport, HtmlDomElement, HtmlSourceMap, HtmlStructure,
    ImportMapData, ImportMapDiagnostic, ImportMapDiagnosticSeverity, ImportMapSourceMap, JsDocInfo,
    JsDocParam, JsDocTemplateDecl, JsParseMode, ScriptDescriptor, ScriptKind, ScriptSpans,
    SyntaxDiagnostic, TextSpan, TypeDefDecl, TypeExpr, TypeExprFnSig, TypeExprParam, TypeExprProp,
};
