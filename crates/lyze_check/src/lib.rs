mod builtins;
mod deps;
pub mod explain;
mod html;
mod invariants;
mod modules;
mod rules;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_incremental;

use std::sync::Arc;

use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{
    DiagnosticLabel, HirSourceMap, HirUnit, SyntaxDiagnostic, TextSpan, unit_hir, unit_source_map,
    unit_syntax_diagnostics,
};
use lyze_types::{EnvKind, InferOptions, UnitInferenceResult, infer_unit};

use crate::builtins::is_builtin_global;
pub use crate::deps::hydrate_reachable_dependencies;
pub use crate::explain::{
    BindingFlowSummary, CallableAnatomy, ExplainDiag, ExplainReport, HotspotEntry, PointExplain,
    TimelineEntry, TypeAnatomy, explain_file,
};
use crate::html::{
    check_html_file, check_html_file_with_stats, infer_html_units, infer_html_units_with_trace,
};
use crate::invariants::verify_file_invariants;
pub use crate::modules::{
    AnalysisMode, ClassicScriptSummary, HostContext, HostContextKind, ModuleSummary,
    classic_script_summary, host_context_for_file, module_summary, module_summary_with_mode,
};
use crate::modules::{resolve_unit_imports, resolve_unit_jsdoc_imports, resolve_unit_requires};
pub(crate) use crate::rules::{check_unit_hir, push_type_diagnostics};
pub use lyze_types::EpistemicStats;

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct CheckOptions {
    pub strict: bool,
    pub strict_null: bool,
    pub strict_throws: bool,
    pub verify_invariants: bool,
    pub certified: bool,
}

impl CheckOptions {
    pub fn analysis_mode(&self) -> AnalysisMode {
        if self.certified {
            AnalysisMode::Certified
        } else if self.strict {
            AnalysisMode::Strict
        } else {
            AnalysisMode::Default
        }
    }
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

fn standalone_env_kind(db: &dyn Db, file: SourceFile, kind: FileKind) -> EnvKind {
    if kind != FileKind::Js {
        return EnvKind::Universal;
    }
    let ext = file
        .path(db)
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| e.to_ascii_lowercase());
    match ext.as_deref() {
        Some("cjs") => EnvKind::NodeCjs,
        Some("mjs") => EnvKind::IsomorphicEsm,
        _ => {
            let hir = unit_hir(db, JsUnit::Standalone(file));
            if hir.is_module {
                EnvKind::IsomorphicEsm
            } else {
                EnvKind::Universal
            }
        }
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
    check_file_impl(db, file, options, false).0
}

pub fn check_file_with_options_and_stats(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
) -> (Vec<Diagnostic>, EpistemicStats) {
    check_file_impl(db, file, options, true)
}

fn check_file_impl(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    collect_stats: bool,
) -> (Vec<Diagnostic>, EpistemicStats) {
    let mut diagnostics = Vec::new();
    let mut verified_units = Vec::new();
    let mut stats = EpistemicStats::default();
    let kind = file.kind(db);

    match kind {
        FileKind::Html => {
            if collect_stats {
                let (units, html_stats) =
                    check_html_file_with_stats(db, file, options, &mut diagnostics);
                verified_units = units;
                stats = html_stats;
            } else {
                verified_units = check_html_file(db, file, options, &mut diagnostics);
            }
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
                |name| is_builtin_global(name, env_kind),
                is_dts,
                &mut diagnostics,
            );

            if !is_dts {
                let host_ctx = host_context_for_file(db, file);
                let mut imported_nominals = Vec::new();
                let mut imported_regexes = Vec::new();
                let mode = options.analysis_mode();
                let imported_types = resolve_unit_imports(
                    db,
                    file,
                    &hir,
                    Some(&source_map),
                    0,
                    host_ctx,
                    mode,
                    Some(&mut diagnostics),
                    &mut imported_nominals,
                    &mut imported_regexes,
                );
                let cjs_requires =
                    resolve_unit_requires(db, file, &hir, host_ctx, mode, &mut imported_nominals);
                let jsdoc_imports = resolve_unit_jsdoc_imports(
                    db,
                    file,
                    &hir,
                    host_ctx,
                    mode,
                    &mut imported_nominals,
                );
                let window_globals = match host_ctx.kind(db) {
                    HostContextKind::HtmlHost(html_file) => {
                        html::collect_html_host_window_globals(db, *html_file, options)
                    }
                    HostContextKind::Standalone => Vec::new(),
                };
                let infer_opts = InferOptions {
                    strict: options.strict || options.certified,
                    strict_null: options.strict_null || options.certified,
                    strict_throws: options.strict_throws || options.certified,
                    certified: options.certified,
                    emit_proof_cert: options.verify_invariants || options.certified,
                    env: env_kind,
                    file_hash: path_file_hash(db, file),
                    external_globals: Vec::new(),
                    window_globals,
                    imported_nominals,
                    imported_types,
                    imported_regexes,
                    cjs_requires,
                    jsdoc_imports,
                    html_dom: None,
                    trace_flow: options.verify_invariants,
                    interface_only: false,
                    export_top_level: false,
                    export_module: false,
                };
                let inference = infer_unit(&hir, &infer_opts);
                if collect_stats {
                    stats = EpistemicStats::compute(&inference);
                }
                push_type_diagnostics(
                    &inference.diagnostics,
                    &source_map,
                    0,
                    options.strict,
                    &mut diagnostics,
                );
                if options.verify_invariants || options.certified {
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

    if options.verify_invariants || options.certified {
        let mut invariant_diags = Vec::new();
        let proof_stats = verify_file_invariants(
            db,
            file,
            options,
            &diagnostics,
            &verified_units,
            &mut invariant_diags,
        );
        stats.proof_units += proof_stats.units;
        stats.proof_obligations += proof_stats.obligations;
        stats.proof_violations += proof_stats.violations;
        if !invariant_diags.is_empty() {
            diagnostics.extend(invariant_diags);
            diagnostics.sort_by(|a, b| {
                (a.span.start, a.span.end, a.code, a.message.as_str()).cmp(&(
                    b.span.start,
                    b.span.end,
                    b.code,
                    b.message.as_str(),
                ))
            });
        }
    }

    (diagnostics, stats)
}

pub(crate) fn path_file_hash(db: &dyn Db, file: SourceFile) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in file.path(db).to_string_lossy().as_bytes() {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x100000001b3);
    }
    h
}

pub fn infer_file_units(db: &dyn Db, file: SourceFile, options: CheckOptions) -> Vec<InferredUnit> {
    infer_file_units_impl(db, file, options, false)
}

pub(crate) fn infer_file_units_with_trace(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
) -> Vec<InferredUnit> {
    infer_file_units_impl(db, file, options, true)
}

fn infer_file_units_impl(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    trace_flow: bool,
) -> Vec<InferredUnit> {
    let kind = file.kind(db);
    match kind {
        FileKind::Html => {
            let mut units = Vec::new();
            if trace_flow {
                infer_html_units_with_trace(db, file, options, &mut units);
            } else {
                infer_html_units(db, file, options, &mut units);
            }
            units
        }
        FileKind::Dts => Vec::new(),
        FileKind::Js | FileKind::Jsx => {
            let unit = JsUnit::Standalone(file);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            let env_kind = standalone_env_kind(db, file, kind);
            let host_ctx = host_context_for_file(db, file);
            let mut imported_nominals = Vec::new();
            let mut imported_regexes = Vec::new();
            let mode = options.analysis_mode();
            let imported_types = resolve_unit_imports(
                db,
                file,
                &hir,
                Some(&source_map),
                0,
                host_ctx,
                mode,
                None,
                &mut imported_nominals,
                &mut imported_regexes,
            );
            let cjs_requires =
                resolve_unit_requires(db, file, &hir, host_ctx, mode, &mut imported_nominals);
            let jsdoc_imports =
                resolve_unit_jsdoc_imports(db, file, &hir, host_ctx, mode, &mut imported_nominals);
            let inference = infer_unit(
                &hir,
                &InferOptions {
                    strict: options.strict || options.certified,
                    strict_null: options.strict_null || options.certified,
                    strict_throws: options.strict_throws || options.certified,
                    certified: options.certified,
                    emit_proof_cert: options.verify_invariants || options.certified,
                    env: env_kind,
                    file_hash: path_file_hash(db, file),
                    external_globals: Vec::new(),
                    window_globals: Vec::new(),
                    imported_nominals,
                    imported_types,
                    imported_regexes,
                    cjs_requires,
                    jsdoc_imports,
                    html_dom: None,
                    trace_flow,
                    interface_only: false,
                    export_top_level: false,
                    export_module: false,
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
