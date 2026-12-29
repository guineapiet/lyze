mod builtins;
mod html;
mod modules;

use std::collections::HashSet;
use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{
    BindingId, BindingKind, DiagnosticLabel, HirSourceMap, HirUnit, ScopeId, SyntaxDiagnostic,
    TextSpan, unit_hir, unit_source_map, unit_syntax_diagnostics,
};
use lyze_types::{EnvKind, InferOptions, TypeDiagnostic, UnitInferenceResult, infer_unit};

use crate::builtins::{is_builtin_global, is_node_cjs_global};
use crate::html::{check_html_file, infer_html_units};
use crate::modules::resolve_unit_imports;
pub use crate::modules::{
    ClassicScriptSummary, HostContext, HostContextKind, ModuleSummary, classic_script_summary,
    host_context_for_file, module_summary,
};

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CheckOptions {
    pub strict: bool,
    pub verify_invariants: bool,
}

pub struct InferredUnit {
    pub base_offset: u32,
    pub hir: Arc<HirUnit>,
    pub source_map: Arc<HirSourceMap>,
    pub inference: UnitInferenceResult,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Severity {
    Error,
    Warning,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Diagnostic {
    pub code: &'static str,
    pub severity: Severity,
    pub message: String,
    pub span: TextSpan,
    pub help: Option<String>,
    pub labels: Vec<DiagnosticLabel>,
}

impl Diagnostic {
    fn from_syntax(code: &'static str, diag: SyntaxDiagnostic) -> Self {
        Self {
            code,
            severity: Severity::Error,
            message: diag.message,
            span: diag.span,
            help: diag.help,
            labels: diag.labels,
        }
    }
}

pub(crate) fn check_unit_hir(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    is_dts: bool,
    is_allowed_global: impl Fn(&str) -> bool,
    suppress_unresolved: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for (redecl, spans) in hir
        .redeclarations
        .iter()
        .zip(source_map.redeclaration_spans.iter())
    {
        diagnostics.push(Diagnostic {
            code: "redeclared-binding",
            severity: Severity::Error,
            message: format!("Cannot redeclare binding `{}`", redecl.name),
            span: spans.duplicate.offset_by(base_offset),
            help: None,
            labels: vec![DiagnosticLabel {
                message: Some("previously declared here".to_string()),
                span: spans.original.offset_by(base_offset),
            }],
        });
    }

    for (ref_data, span) in hir.references.iter().zip(source_map.reference_spans.iter()) {
        if ref_data.is_tdz {
            diagnostics.push(Diagnostic {
                code: "tdz-violation",
                severity: Severity::Error,
                message: format!("Cannot access `{}` before initialization", ref_data.name),
                span: span.offset_by(base_offset),
                help: None,
                labels: Vec::new(),
            });
            continue;
        }

        if !is_dts
            && !hir.has_syntax_errors
            && !suppress_unresolved
            && ref_data.resolved.is_none()
            && !ref_data.in_typeof
            && !is_allowed_global(&ref_data.name)
        {
            diagnostics.push(Diagnostic {
                code: "unresolved-reference",
                severity: Severity::Error,
                message: format!("Cannot find name `{}`", ref_data.name),
                span: span.offset_by(base_offset),
                help: None,
                labels: Vec::new(),
            });
        }
    }

    if !is_dts && !hir.has_syntax_errors {
        let mut unused_params = HashSet::new();
        for group in &hir.param_groups {
            for &binding_id in group.iter().rev() {
                let Some(binding) = hir.bindings.get(binding_id.0 as usize) else {
                    continue;
                };
                if binding.is_read || binding.exported || binding.name.starts_with('_') {
                    break;
                }
                unused_params.insert(binding_id);
            }
        }

        for (idx, binding) in hir.bindings.iter().enumerate() {
            if binding.is_read || binding.exported || binding.name.starts_with('_') {
                continue;
            }
            if binding.kind == BindingKind::CatchParam {
                continue;
            }
            if !hir.is_module && binding.scope == ScopeId(0) {
                continue;
            }
            if binding.kind == BindingKind::Param && !unused_params.contains(&BindingId(idx as u32))
            {
                continue;
            }
            if let Some(span) = source_map.binding_spans.get(idx) {
                diagnostics.push(Diagnostic {
                    code: "unused-binding",
                    severity: Severity::Warning,
                    message: format!("Unused binding `{}`", binding.name),
                    span: span.offset_by(base_offset),
                    help: None,
                    labels: Vec::new(),
                });
            }
        }
    }

    if !hir.has_syntax_errors {
        for span in &source_map.unreachable_spans {
            diagnostics.push(Diagnostic {
                code: "unreachable-code",
                severity: Severity::Warning,
                message: "Unreachable code".to_string(),
                span: span.offset_by(base_offset),
                help: None,
                labels: Vec::new(),
            });
        }
    }
}

pub(crate) fn push_type_diagnostics(
    type_diags: &[TypeDiagnostic],
    source_map: &HirSourceMap,
    base_offset: u32,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for diag in type_diags {
        let span = source_map
            .expr_spans
            .get(diag.expr.0 as usize)
            .copied()
            .unwrap_or_else(|| TextSpan::new(0, 0))
            .offset_by(base_offset);
        let severity = if diag.code.is_warning() {
            Severity::Warning
        } else {
            Severity::Error
        };
        diagnostics.push(Diagnostic {
            code: diag.code.as_str(),
            severity,
            message: diag.message.clone(),
            span,
            help: diag.help.clone(),
            labels: Vec::new(),
        });
    }
}

fn standalone_env_kind(db: &dyn Db, file: SourceFile, kind: FileKind) -> EnvKind {
    let is_cjs = kind == FileKind::Js
        && file
            .path(db)
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("cjs"));
    if is_cjs {
        EnvKind::NodeCjs
    } else {
        EnvKind::Universal
    }
}

pub fn check_file(db: &dyn Db, file: SourceFile) -> Vec<Diagnostic> {
    check_file_with_options(db, file, CheckOptions::default())
}

pub fn check_file_with_options(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut verified_units = Vec::new();
    let kind = file.kind(db);

    match kind {
        FileKind::Html => {
            verified_units = check_html_file(db, file, options, &mut diagnostics);
        }
        FileKind::Js | FileKind::Jsx | FileKind::Dts => {
            let unit = JsUnit::Standalone(file);
            for diag in unit_syntax_diagnostics(db, unit).iter() {
                diagnostics.push(Diagnostic::from_syntax("js-syntax", diag.clone()));
            }

            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            let is_dts = kind == FileKind::Dts;
            let env_kind = standalone_env_kind(db, file, kind);

            check_unit_hir(
                &hir,
                &source_map,
                0,
                is_dts,
                |name| is_builtin_global(name, env_kind) || is_node_cjs_global(name),
                is_dts,
                &mut diagnostics,
            );

            if !is_dts {
                let host_ctx = host_context_for_file(db, file);
                let imported_types = resolve_unit_imports(
                    db,
                    file,
                    &hir,
                    Some(&source_map),
                    0,
                    host_ctx,
                    Some(&mut diagnostics),
                );
                let infer_opts = InferOptions {
                    strict: options.strict,
                    env: env_kind,
                    external_globals: Vec::new(),
                    imported_types,
                };
                let inference = infer_unit(&hir, &infer_opts);
                push_type_diagnostics(&inference.diagnostics, &source_map, 0, &mut diagnostics);
                if options.verify_invariants {
                    verified_units.push(InferredUnit {
                        base_offset: 0,
                        hir,
                        source_map,
                        inference,
                    });
                }
            }
        }
    }

    diagnostics.sort_by(|a, b| {
        (a.span.start, a.span.end, a.code, a.message.as_str()).cmp(&(
            b.span.start,
            b.span.end,
            b.code,
            b.message.as_str(),
        ))
    });

    if options.verify_invariants {
        verify_file_invariants(db, file, &diagnostics, &verified_units);
    }

    diagnostics
}

fn verify_file_invariants(
    db: &dyn Db,
    file: SourceFile,
    diagnostics: &[Diagnostic],
    units: &[InferredUnit],
) {
    let text_len = file.text(db).len() as u32;
    let path = file.path(db);
    let mut seen: HashSet<(Severity, TextSpan, &str, &str)> = HashSet::new();

    for diag in diagnostics {
        assert!(
            seen.insert((diag.severity, diag.span, diag.code, diag.message.as_str())),
            "invariant violation in {}: duplicate diagnostic {:?}[{}] at {:?}: {}",
            path.display(),
            diag.severity,
            diag.code,
            diag.span,
            diag.message
        );
        assert!(
            diag.span.start <= diag.span.end && diag.span.end <= text_len,
            "invariant violation in {}: diagnostic span {:?} out of bounds (len {text_len}) for [{}] {}",
            path.display(),
            diag.span,
            diag.code,
            diag.message
        );
        for label in &diag.labels {
            assert!(
                label.span.start <= label.span.end && label.span.end <= text_len,
                "invariant violation in {}: label span {:?} out of bounds (len {text_len}) for [{}] {}",
                path.display(),
                label.span,
                diag.code,
                diag.message
            );
        }
        if matches!(diag.code, "nullable-access" | "not-callable") {
            assert!(
                !diag.message.contains("`unknown`"),
                "invariant violation in {}: diagnostic [{}] reports `unknown` type: {}",
                path.display(),
                diag.code,
                diag.message
            );
        }
    }

    for unit in units {
        assert!(
            unit.inference.dynamic_expr_count <= unit.inference.total_expr_count,
            "invariant violation in {}: dynamic_expr_count ({}) > total_expr_count ({})",
            path.display(),
            unit.inference.dynamic_expr_count,
            unit.inference.total_expr_count
        );
        assert_eq!(
            unit.inference.expr_types.len(),
            unit.hir.exprs.len(),
            "invariant violation in {}: expr_types.len() ({}) != hir.exprs.len() ({})",
            path.display(),
            unit.inference.expr_types.len(),
            unit.hir.exprs.len()
        );
        assert_eq!(
            unit.inference.binding_types.len(),
            unit.hir.bindings.len(),
            "invariant violation in {}: binding_types.len() ({}) != hir.bindings.len() ({})",
            path.display(),
            unit.inference.binding_types.len(),
            unit.hir.bindings.len()
        );
    }
}

pub fn infer_file_units(db: &dyn Db, file: SourceFile, options: CheckOptions) -> Vec<InferredUnit> {
    let kind = file.kind(db);
    match kind {
        FileKind::Html => {
            let mut units = Vec::new();
            infer_html_units(db, file, options, &mut units);
            units
        }
        FileKind::Dts => Vec::new(),
        FileKind::Js | FileKind::Jsx => {
            let unit = JsUnit::Standalone(file);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            let env_kind = standalone_env_kind(db, file, kind);
            let host_ctx = host_context_for_file(db, file);
            let imported_types =
                resolve_unit_imports(db, file, &hir, Some(&source_map), 0, host_ctx, None);
            let inference = infer_unit(
                &hir,
                &InferOptions {
                    strict: options.strict,
                    env: env_kind,
                    external_globals: Vec::new(),
                    imported_types,
                },
            );
            vec![InferredUnit {
                base_offset: 0,
                hir,
                source_map,
                inference,
            }]
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex};

    use lyze_db::{Durability, RootDatabase, Setter};

    use super::*;

    fn slice(text: &str, span: TextSpan) -> &str {
        &text[span.start as usize..span.end as usize]
    }

    #[test]
    fn valid_and_invalid_js_jsx_dts_files() {
        let mut db = RootDatabase::new();

        let _foo_js = db
            .set_file_from_path(
                "foo.js",
                "export function foo(x = 0) { return x; }",
                Durability::LOW,
            )
            .unwrap();
        let valid_js = db
            .set_file_from_path(
                "valid.js",
                "import { foo } from './foo.js'; export const x = foo(1);",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, valid_js).is_empty());

        let valid_cjs = db
            .set_file_from_path(
                "valid.cjs",
                "var x = 1; module.exports = x;",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, valid_cjs).is_empty());

        let invalid_js = db
            .set_file_from_path("invalid.js", "const x = ;", Durability::LOW)
            .unwrap();
        let diags = check_file(&db, invalid_js);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "js-syntax");
        assert_eq!(diags[0].severity, Severity::Error);
        assert_eq!(slice("const x = ;", diags[0].span), ";");

        let valid_jsx = db
            .set_file_from_path(
                "App.jsx",
                "export const App = () => <div>Hello</div>;",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, valid_jsx).is_empty());

        let invalid_jsx = db
            .set_file_from_path(
                "Broken.jsx",
                "export const App = () => <div>;",
                Durability::LOW,
            )
            .unwrap();
        assert!(!check_file(&db, invalid_jsx).is_empty());

        let valid_dts = db
            .set_file_from_path(
                "types.d.ts",
                "export declare function greet(name: string): string;",
                Durability::HIGH,
            )
            .unwrap();
        assert!(check_file(&db, valid_dts).is_empty());

        let invalid_dts = db
            .set_file_from_path(
                "bad.d.ts",
                "export declare function greet(name: ): string;",
                Durability::HIGH,
            )
            .unwrap();
        assert!(!check_file(&db, invalid_dts).is_empty());
    }

    #[test]
    fn html_classic_vs_module_top_level_await_and_span_remapping() {
        let mut db = RootDatabase::new();

        let classic = "<script>const x = await fetch('/api');</script>";
        let classic_file = db
            .set_file_from_path("classic.html", classic, Durability::LOW)
            .unwrap();
        let classic_diags = check_file(&db, classic_file);
        assert!(
            !classic_diags.is_empty(),
            "top-level await must be rejected in classic <script>"
        );
        assert_eq!(classic_diags[0].code, "js-syntax");
        assert_eq!(classic_diags[0].severity, Severity::Error);
        assert!(
            classic_diags[0].span.start >= "<script>".len() as u32,
            "expected remapped host offset, got {:?}",
            classic_diags[0].span
        );

        let module = r#"<script type="module">export const x = await fetch('/api').catch(() => null);</script>"#;
        let module_file = db
            .set_file_from_path("module.html", module, Durability::LOW)
            .unwrap();
        assert!(
            check_file(&db, module_file).is_empty(),
            "top-level await must be allowed in <script type=\"module\">"
        );

        let err_html = "<div>ok</div>\n<script>\nconst y = ;\n</script>";
        let err_file = db
            .set_file_from_path("err.html", err_html, Durability::LOW)
            .unwrap();
        let err_diags = check_file(&db, err_file);
        assert_eq!(err_diags.len(), 1);
        assert_eq!(slice(err_html, err_diags[0].span), ";");
    }

    #[test]
    fn html_ignores_importmap_and_template_and_reports_unclosed_script() {
        let mut db = RootDatabase::new();

        let _ext_js = db
            .set_file_from_path("/ext.js", "var extVal = 1;", Durability::LOW)
            .unwrap();
        let html = concat!(
            r#"<script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#,
            r#"<template><script>const broken = ;</script></template>"#,
            r#"<script type="application/json">{ not js }</script>"#,
            r#"<script src="./ext.js">const ignored = ;</script>"#,
        );
        let file = db
            .set_file_from_path("/ignored.html", html, Durability::LOW)
            .unwrap();
        assert!(check_file(&db, file).is_empty());

        let unclosed = "<div>hi</div><script>const x = 1;";
        let unclosed_file = db
            .set_file_from_path("unclosed.html", unclosed, Durability::LOW)
            .unwrap();
        let diags = check_file(&db, unclosed_file);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].code, "html-syntax");
        assert_eq!(diags[0].severity, Severity::Error);
    }

    #[test]
    fn unresolved_reference_and_typeof_exemption() {
        let mut db = RootDatabase::new();
        let file = db
            .set_file_from_path(
                "unresolved.js",
                "const a = unknownThing;\nconst b = typeof anotherMissing;\nexport { a, b };\n",
                Durability::LOW,
            )
            .unwrap();
        let diags = check_file(&db, file);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, "unresolved-reference");
        assert_eq!(diags[0].severity, Severity::Error);
        assert!(diags[0].message.contains("unknownThing"));

        let cjs_file = db
            .set_file_from_path(
                "cjs.cjs",
                "const el = window;\nmodule.exports = el;\n",
                Durability::LOW,
            )
            .unwrap();
        let cjs_diags = check_file(&db, cjs_file);
        assert_eq!(cjs_diags.len(), 1, "{cjs_diags:?}");
        assert_eq!(cjs_diags[0].code, "unresolved-reference");
        assert!(cjs_diags[0].message.contains("window"));

        let html_file = db
            .set_file_from_path(
                "node_in_html.html",
                "<script>console.log(process);</script>",
                Durability::LOW,
            )
            .unwrap();
        let html_diags = check_file(&db, html_file);
        assert_eq!(html_diags.len(), 1, "{html_diags:?}");
        assert_eq!(html_diags[0].code, "unresolved-reference");
        assert!(html_diags[0].message.contains("process"));
    }

    #[test]
    fn unused_binding_rules() {
        let mut db = RootDatabase::new();
        let src = concat!(
            "export const exported = 1;\n",
            "const _ignored = 2;\n",
            "const unusedLocal = 3;\n",
            "export function fn(a, b, unusedTrailing) { return b; }\n",
            "export function withCatch() { try { return 1; } catch (err) { return 0; } }\n",
        );
        let file = db
            .set_file_from_path("unused.mjs", src, Durability::LOW)
            .unwrap();
        let diags = check_file(&db, file);
        let names: Vec<&str> = diags
            .iter()
            .filter(|d| d.code == "unused-binding" && d.severity == Severity::Warning)
            .map(|d| slice(src, d.span))
            .collect();
        assert_eq!(names, vec!["unusedLocal", "unusedTrailing"], "{diags:?}");

        let classic_html = db
            .set_file_from_path(
                "classic_unused.html",
                "<script>const globalVal = 1;</script>",
                Durability::LOW,
            )
            .unwrap();
        assert!(check_file(&db, classic_html).is_empty());
    }

    #[test]
    fn tdz_violation_vs_closure() {
        let mut db = RootDatabase::new();
        let src = concat!(
            "export const f = () => later;\n",
            "const later = 1;\n",
            "console.log(before);\n",
            "let before = 2;\n",
            "f();\n",
        );
        let file = db
            .set_file_from_path("tdz.mjs", src, Durability::LOW)
            .unwrap();
        let diags = check_file(&db, file);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, "tdz-violation");
        assert_eq!(diags[0].severity, Severity::Error);
        assert!(diags[0].message.contains("before"));
    }

    #[test]
    fn redeclared_binding_intra_unit_and_cross_script() {
        let mut db = RootDatabase::new();
        let intra = db
            .set_file_from_path(
                "intra.js",
                "let dup = 1;\nlet dup = 2;\nexport { dup };\n",
                Durability::LOW,
            )
            .unwrap();
        let intra_diags = check_file(&db, intra);
        assert_eq!(intra_diags.len(), 1, "{intra_diags:?}");
        assert_eq!(intra_diags[0].code, "redeclared-binding");
        assert_eq!(intra_diags[0].severity, Severity::Error);
        assert_eq!(intra_diags[0].labels.len(), 1);
        assert_eq!(
            intra_diags[0].labels[0].message.as_deref(),
            Some("previously declared here")
        );
        assert!(intra_diags[0].span.start > intra_diags[0].labels[0].span.start);

        let cross_html = "<script>const shared = 1;</script><script>var shared = 2;</script>";
        let cross_file = db
            .set_file_from_path("cross.html", cross_html, Durability::LOW)
            .unwrap();
        let cross_diags = check_file(&db, cross_file);
        assert_eq!(cross_diags.len(), 1, "{cross_diags:?}");
        assert_eq!(cross_diags[0].code, "redeclared-binding");
        assert_eq!(cross_diags[0].severity, Severity::Error);
        assert_eq!(cross_diags[0].labels.len(), 1);
        assert_eq!(
            cross_diags[0].labels[0].message.as_deref(),
            Some("previously declared here")
        );

        let restricted_html = "<script>let window = 1;</script>";
        let restricted_file = db
            .set_file_from_path("restricted.html", restricted_html, Durability::LOW)
            .unwrap();
        let restricted_diags = check_file(&db, restricted_file);
        assert_eq!(restricted_diags.len(), 1, "{restricted_diags:?}");
        assert_eq!(restricted_diags[0].code, "redeclared-binding");
        assert!(restricted_diags[0].message.contains("window"));
    }

    #[test]
    fn unreachable_code_warning() {
        let mut db = RootDatabase::new();
        let file = db
            .set_file_from_path(
                "dead.mjs",
                "export function f() { return 1; console.log(2); }\n",
                Durability::LOW,
            )
            .unwrap();
        let diags = check_file(&db, file);
        assert_eq!(diags.len(), 1, "{diags:?}");
        assert_eq!(diags[0].code, "unreachable-code");
        assert_eq!(diags[0].severity, Severity::Warning);
    }

    #[test]
    fn importmap_invalid_diagnostics() {
        let mut db = RootDatabase::new();

        let bad_json = r#"<script type="importmap">{ invalid }</script>"#;
        let bad_file = db
            .set_file_from_path("bad_map.html", bad_json, Durability::LOW)
            .unwrap();
        let bad_diags = check_file(&db, bad_file);
        assert!(
            bad_diags
                .iter()
                .any(|d| d.code == "importmap-invalid" && d.severity == Severity::Error),
            "{bad_diags:?}"
        );

        let slash_warn =
            r#"<script type="importmap">{ "imports": { "pkg/": "./vendor/pkg" } }</script>"#;
        let slash_file = db
            .set_file_from_path("slash_map.html", slash_warn, Durability::LOW)
            .unwrap();
        let slash_diags = check_file(&db, slash_file);
        assert_eq!(slash_diags.len(), 1, "{slash_diags:?}");
        assert_eq!(slash_diags[0].code, "importmap-invalid");
        assert_eq!(slash_diags[0].severity, Severity::Warning);

        let ext_map = r#"<script type="importmap" src="./map.json"></script>"#;
        let ext_file = db
            .set_file_from_path("ext_map.html", ext_map, Durability::LOW)
            .unwrap();
        let ext_diags = check_file(&db, ext_file);
        assert_eq!(ext_diags.len(), 1, "{ext_diags:?}");
        assert_eq!(ext_diags[0].code, "importmap-invalid");
        assert_eq!(ext_diags[0].severity, Severity::Error);
        assert_eq!(slice(ext_map, ext_diags[0].span), "./map.json");

        let late_base = concat!(
            r#"<script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#,
            r#"<base href="/app/">"#,
        );
        let late_file = db
            .set_file_from_path("late_base.html", late_base, Durability::LOW)
            .unwrap();
        let late_diags = check_file(&db, late_file);
        assert_eq!(late_diags.len(), 1, "{late_diags:?}");
        assert_eq!(late_diags[0].code, "importmap-invalid");
        assert_eq!(late_diags[0].severity, Severity::Warning);
        assert!(late_diags[0].message.contains("base href"));
    }

    #[test]
    fn html_two_phase_blocking_vs_defer_and_module_and_external_suppression() {
        let mut db = RootDatabase::new();

        let _deferred = db
            .set_file_from_path("/deferred.js", "var fromDeferred = 1;", Durability::LOW)
            .unwrap();
        let ordering = concat!(
            r#"<script defer src="./deferred.js"></script>"#,
            r#"<script>console.log(fromDeferred);</script>"#,
            r#"<script type="module">console.log(fromDeferred);</script>"#,
        );
        let ordering_file = db
            .set_file_from_path("/ordering.html", ordering, Durability::LOW)
            .unwrap();
        let ordering_diags = check_file(&db, ordering_file);
        assert_eq!(ordering_diags.len(), 1, "{ordering_diags:?}");
        assert_eq!(ordering_diags[0].code, "unresolved-reference");
        assert!(ordering_diags[0].message.contains("fromDeferred"));

        let inline_defer = concat!(
            r#"<script defer>const inlineDeferred = 1;</script>"#,
            r#"<script>console.log(inlineDeferred);</script>"#,
        );
        let inline_defer_file = db
            .set_file_from_path("/inline_defer.html", inline_defer, Durability::LOW)
            .unwrap();
        assert!(check_file(&db, inline_defer_file).is_empty());

        let _lib = db
            .set_file_from_path("/lib.js", "var fromLib = 1;", Durability::LOW)
            .unwrap();
        let with_external =
            r#"<script src="./lib.js"></script><script>console.log(fromLib);</script>"#;
        let with_external_file = db
            .set_file_from_path("/ext.html", with_external, Durability::LOW)
            .unwrap();
        assert!(check_file(&db, with_external_file).is_empty());

        let nomodule_isolated = concat!(
            r#"<script nomodule>const legacyOnly = 1;</script>"#,
            r#"<script>console.log(legacyOnly);</script>"#,
        );
        let nomodule_file = db
            .set_file_from_path("nomodule.html", nomodule_isolated, Durability::LOW)
            .unwrap();
        let nomodule_diags = check_file(&db, nomodule_file);
        assert_eq!(nomodule_diags.len(), 1, "{nomodule_diags:?}");
        assert_eq!(nomodule_diags[0].code, "unresolved-reference");
        assert!(nomodule_diags[0].message.contains("legacyOnly"));
    }

    #[salsa::db]
    #[derive(Clone)]
    struct EventDb {
        storage: salsa::Storage<Self>,
        executed: Arc<Mutex<Vec<String>>>,
        files: Arc<std::sync::RwLock<std::collections::HashMap<std::path::PathBuf, SourceFile>>>,
    }

    impl EventDb {
        fn new() -> Self {
            let executed = Arc::new(Mutex::new(Vec::new()));
            let log = Arc::clone(&executed);
            let storage = salsa::Storage::new(Some(Box::new(move |event: salsa::Event| {
                if let salsa::EventKind::WillExecute { database_key } = event.kind {
                    log.lock().unwrap().push(format!("{database_key:?}"));
                }
            })));
            Self {
                storage,
                executed,
                files: Arc::new(std::sync::RwLock::new(std::collections::HashMap::new())),
            }
        }

        fn register(&self, file: SourceFile) {
            let norm = lyze_db::normalize_path(file.path(self));
            self.files.write().unwrap().insert(norm, file);
        }

        fn take_executed(&self) -> Vec<String> {
            std::mem::take(&mut *self.executed.lock().unwrap())
        }
    }

    #[salsa::db]
    impl salsa::Database for EventDb {}

    #[salsa::db]
    impl Db for EventDb {
        fn file_for_path(&self, path: &std::path::Path) -> Option<SourceFile> {
            let norm = lyze_db::normalize_path(path);
            self.files.read().unwrap().get(&norm).copied()
        }

        fn all_files(&self) -> Vec<SourceFile> {
            self.files.read().unwrap().values().copied().collect()
        }
    }

    #[test]
    fn early_cutoff_skips_js_reparse_on_markup_edit() {
        let mut db = EventDb::new();
        let html_v1 = "<div>a</div><script>const x = 1;</script>";
        let file = SourceFile::new(&db, "page.html".into(), FileKind::Html, Arc::from(html_v1));

        assert!(check_file(&db, file).is_empty());
        let initial = db.take_executed();
        assert!(
            initial.iter().any(|e| e.contains("lower_embedded_raw")),
            "expected initial lower_embedded_raw execution, got {initial:?}"
        );

        let html_v2 =
            "<section class=\"big\">\n  <p>hello</p>\n</section><script>const x = 1;</script>";
        file.set_text(&mut db).to(Arc::from(html_v2));

        assert!(check_file(&db, file).is_empty());
        let after = db.take_executed();
        assert!(
            !after.iter().any(|e| e.contains("lower_embedded_raw")),
            "markup edit outside <script> must NOT re-execute lower_embedded_raw, got {after:?}"
        );
    }

    #[test]
    fn early_cutoff_skips_other_script_when_editing_one_script() {
        let mut db = EventDb::new();
        let html_v1 = "<script>const a = 1;</script><script>const b = 2;</script>";
        let file = SourceFile::new(&db, "two.html".into(), FileKind::Html, Arc::from(html_v1));

        assert!(check_file(&db, file).is_empty());
        let initial = db.take_executed();
        let initial_js_runs = initial
            .iter()
            .filter(|e| e.contains("lower_embedded_raw"))
            .count();
        assert_eq!(
            initial_js_runs, 2,
            "expected 2 initial runs, got {initial:?}"
        );

        let html_v2 = "<script>const a = 999;</script><script>const b = 2;</script>";
        file.set_text(&mut db).to(Arc::from(html_v2));

        assert!(check_file(&db, file).is_empty());
        let after = db.take_executed();
        let after_js_runs: Vec<&String> = after
            .iter()
            .filter(|e| e.contains("lower_embedded_raw"))
            .collect();
        assert_eq!(
            after_js_runs.len(),
            1,
            "editing <script #0> must only re-execute <script #0>, NOT <script #1>; got {after:?}"
        );
    }

    #[test]
    fn early_cutoff_skips_importmap_reparse_on_markup_edit() {
        let mut db = EventDb::new();
        let html_v1 =
            r#"<div>a</div><script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#;
        let file = SourceFile::new(&db, "map.html".into(), FileKind::Html, Arc::from(html_v1));

        assert!(check_file(&db, file).is_empty());
        let initial = db.take_executed();
        assert!(
            initial.iter().any(|e| e.contains("parse_importmap_raw")),
            "expected initial parse_importmap_raw execution, got {initial:?}"
        );

        let html_v2 = r#"<main><p>changed</p></main><script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#;
        file.set_text(&mut db).to(Arc::from(html_v2));

        assert!(check_file(&db, file).is_empty());
        let after = db.take_executed();
        assert!(
            !after.iter().any(|e| e.contains("parse_importmap_raw")),
            "markup edit outside <script type=\"importmap\"> must NOT re-execute parse_importmap_raw, got {after:?}"
        );
    }

    #[test]
    fn early_cutoff_skips_importer_recheck_on_body_only_edit() {
        let mut db = EventDb::new();
        let util = SourceFile::new(
            &db,
            "/util.js".into(),
            FileKind::Js,
            Arc::from("export function add(a = 0, b = 0) { const x = 1; return a + b; }"),
        );
        let main = SourceFile::new(
            &db,
            "/main.js".into(),
            FileKind::Js,
            Arc::from("import { add } from './util.js'; export const sum = add(1, 2);"),
        );
        db.register(util);
        db.register(main);

        let host_ctx = host_context_for_file(&db, main);
        assert!(check_file(&db, main).is_empty());
        let s1 = (*module_summary(&db, util, host_ctx)).clone();
        let _ = module_summary(&db, main, host_ctx);
        let initial = db.take_executed();
        assert!(
            initial.iter().any(|e| e.contains("module_summary")),
            "expected initial module_summary execution, got {initial:?}"
        );

        util.set_text(&mut db).to(Arc::from(
            "export function add(a = 0, b = 0) { const x = 999; return a + b; }",
        ));

        assert!(check_file(&db, main).is_empty());
        let host_ctx = host_context_for_file(&db, main);
        let s2 = (*module_summary(&db, util, host_ctx)).clone();
        let _ = module_summary(&db, main, host_ctx);
        assert_eq!(s1, s2);
        let after = db.take_executed();
        let summary_runs: Vec<&String> = after
            .iter()
            .filter(|e| e.contains("module_summary"))
            .collect();
        assert_eq!(
            summary_runs.len(),
            1,
            "body-only edit in util.js must only re-run module_summary(util.js), NOT module_summary(main.js); got {after:?}"
        );
    }

    #[test]
    fn circular_esm_imports_converge_without_panic() {
        let mut db = RootDatabase::new();
        let a = db
            .set_file_from_path(
                "/a.js",
                "import { b } from './b.js'; export const a = 1; export function getB() { return b; }",
                Durability::LOW,
            )
            .unwrap();
        let b = db
            .set_file_from_path(
                "/b.js",
                "import { a } from './a.js'; export const b = 'hi'; export function getA() { return a; }",
                Durability::LOW,
            )
            .unwrap();

        let diags_a = check_file(&db, a);
        let diags_b = check_file(&db, b);
        assert!(diags_a.is_empty(), "{diags_a:?}");
        assert!(diags_b.is_empty(), "{diags_b:?}");
    }

    #[test]
    fn slice3_early_cutoff_on_console_and_throw_message_edit() {
        let mut db = EventDb::new();
        let math = SourceFile::new(
            &db,
            "/math.js".into(),
            FileKind::Js,
            Arc::from(
                "export function divide(a, b) { console.debug('div', a, b); if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('nums'); if (b === 0) throw new RangeError('div by zero'); return a / b; }",
            ),
        );
        let app = SourceFile::new(
            &db,
            "/app.js".into(),
            FileKind::Js,
            Arc::from("import { divide } from './math.js'; export const x = divide(10, 2);"),
        );
        db.register(math);
        db.register(app);

        let host_ctx = host_context_for_file(&db, app);
        assert!(check_file(&db, app).is_empty());
        let s1 = (*module_summary(&db, math, host_ctx)).clone();
        let _ = module_summary(&db, app, host_ctx);
        let _ = db.take_executed();

        math.set_text(&mut db).to(Arc::from(
            "export function divide(a, b) { console.log('updated debug'); if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('must be numbers'); if (b === 0) throw new RangeError('cannot divide by 0'); return a / b; }",
        ));

        assert!(check_file(&db, app).is_empty());
        let host_ctx = host_context_for_file(&db, app);
        let s2 = (*module_summary(&db, math, host_ctx)).clone();
        let _ = module_summary(&db, app, host_ctx);
        assert_eq!(s1, s2);
        let after = db.take_executed();
        let summary_runs: Vec<&String> = after
            .iter()
            .filter(|e| e.contains("module_summary"))
            .collect();
        assert_eq!(
            summary_runs.len(),
            1,
            "editing console/throw message must preserve early cutoff; got {after:?}"
        );
    }
}
