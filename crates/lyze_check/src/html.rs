use std::collections::HashMap;

use lyze_db::{Db, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    BindingKind, DiagnosticLabel, ImportMapDiagnostic, ImportMapDiagnosticSeverity,
    ScriptDescriptor, ScriptKind, ScriptSpans, TextSpan, html_importmap_diagnostics,
    html_source_map, html_structure, html_syntax_diagnostics, unit_hir, unit_source_map,
    unit_syntax_diagnostics,
};

use lyze_resolve::{ResolutionResult, document_import_map, resolve_html_script_src};
use lyze_types::{
    EnvKind, ExportedTy, HtmlDomContext, InferOptions, UnitInferenceResult, infer_unit,
};

use crate::builtins::{is_builtin_global, is_restricted_global};
use crate::modules::{
    ClassicScriptSummary, HostContext, HostContextKind, classic_script_summary,
    resolve_unit_imports,
};
use crate::{
    CheckOptions, Diagnostic, InferredUnit, Severity, check_unit_hir, push_type_diagnostics,
};

struct ClassicGlobalEnv {
    decls: HashMap<Box<str>, (BindingKind, TextSpan)>,
    top_level_types: Vec<(Box<str>, ExportedTy)>,
    has_external_classic: bool,
}

impl ClassicGlobalEnv {
    fn new() -> Self {
        Self {
            decls: HashMap::new(),
            top_level_types: Vec::new(),
            has_external_classic: false,
        }
    }

    fn is_allowed_global(&self, name: &str) -> bool {
        is_builtin_global(name, EnvKind::Browser) || self.decls.contains_key(name)
    }

    fn fold_script(
        &mut self,
        db: &dyn Db,
        file: SourceFile,
        script: &ScriptDescriptor,
        base_offset: u32,
        inference: &UnitInferenceResult,
        mut diagnostics: Option<&mut Vec<Diagnostic>>,
    ) {
        let unit = JsUnit::Embedded {
            host: file,
            script: ScriptId(script.index),
        };
        let hir = unit_hir(db, unit);
        let unit_sm = unit_source_map(db, unit);

        for decl in &hir.top_level_decls {
            let decl_span = unit_sm
                .binding_spans
                .get(decl.binding.0 as usize)
                .copied()
                .unwrap_or_else(|| TextSpan::new(0, 0))
                .offset_by(base_offset);

            if decl.kind.is_lexical() && is_restricted_global(&decl.name) {
                if let Some(diags) = diagnostics.as_deref_mut() {
                    diags.push(Diagnostic {
                        code: "redeclared-binding",
                        severity: Severity::Error,
                        message: format!(
                            "Cannot redeclare restricted global `{}` with `{}`",
                            decl.name,
                            binding_kind_keyword(decl.kind)
                        ),
                        span: decl_span,
                        help: None,
                        labels: Vec::new(),
                    });
                }
                continue;
            }

            if let Some(&(prev_kind, prev_span)) = self.decls.get(&decl.name) {
                if (prev_kind.is_lexical() || decl.kind.is_lexical())
                    && let Some(diags) = diagnostics.as_deref_mut()
                {
                    diags.push(Diagnostic {
                        code: "redeclared-binding",
                        severity: Severity::Error,
                        message: format!(
                            "Cannot redeclare global binding `{}` across classic scripts",
                            decl.name
                        ),
                        span: decl_span,
                        help: None,
                        labels: vec![DiagnosticLabel {
                            message: Some("previously declared here".to_string()),
                            span: prev_span,
                        }],
                    });
                }
            } else {
                self.decls.insert(decl.name.clone(), (decl.kind, decl_span));
            }
        }

        for (name, ty) in &inference.top_level_types {
            if let Some(slot) = self.top_level_types.iter_mut().find(|(n, _)| n == name) {
                slot.1 = ty.clone();
            } else {
                self.top_level_types.push((name.clone(), ty.clone()));
            }
        }
    }

    fn fold_external_classic(
        &mut self,
        summary: &ClassicScriptSummary,
        src_span: TextSpan,
        mut diagnostics: Option<&mut Vec<Diagnostic>>,
    ) {
        for (name, kind, ty) in &summary.top_level_decls {
            if kind.is_lexical() && is_restricted_global(name) {
                if let Some(diags) = diagnostics.as_deref_mut() {
                    diags.push(Diagnostic {
                        code: "redeclared-binding",
                        severity: Severity::Error,
                        message: format!(
                            "Cannot redeclare restricted global `{name}` with `{}`",
                            binding_kind_keyword(*kind)
                        ),
                        span: src_span,
                        help: None,
                        labels: Vec::new(),
                    });
                }
                continue;
            }

            if let Some(&(prev_kind, prev_span)) = self.decls.get(name) {
                if (prev_kind.is_lexical() || kind.is_lexical())
                    && let Some(diags) = diagnostics.as_deref_mut()
                {
                    diags.push(Diagnostic {
                        code: "redeclared-binding",
                        severity: Severity::Error,
                        message: format!(
                            "Cannot redeclare global binding `{name}` across classic scripts"
                        ),
                        span: src_span,
                        help: None,
                        labels: vec![DiagnosticLabel {
                            message: Some("previously declared here".to_string()),
                            span: prev_span,
                        }],
                    });
                }
            } else {
                self.decls.insert(name.clone(), (*kind, src_span));
            }

            if let Some(slot) = self.top_level_types.iter_mut().find(|(n, _)| n == name) {
                slot.1 = ty.clone();
            } else {
                self.top_level_types.push((name.clone(), ty.clone()));
            }
        }
    }
}

fn binding_kind_keyword(kind: BindingKind) -> &'static str {
    match kind {
        BindingKind::Let => "let",
        BindingKind::Const => "const",
        BindingKind::Class => "class",
        BindingKind::Import => "import",
        BindingKind::Var => "var",
        BindingKind::Function => "function",
        BindingKind::Param => "param",
        BindingKind::CatchParam => "catch",
    }
}

fn importmap_diagnostic(diag: &ImportMapDiagnostic, base_offset: u32) -> Diagnostic {
    Diagnostic {
        code: "importmap-invalid",
        severity: match diag.severity {
            ImportMapDiagnosticSeverity::Error => Severity::Error,
            ImportMapDiagnosticSeverity::Warning => Severity::Warning,
        },
        message: diag.message.clone(),
        span: diag.span.offset_by(base_offset),
        help: None,
        labels: Vec::new(),
    }
}

fn script_base_offset(script_spans: Option<&ScriptSpans>) -> u32 {
    script_spans
        .and_then(|spans| spans.body_span)
        .map_or(0, |span| span.start)
}

fn is_valid_html_global_id(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

#[allow(clippy::too_many_arguments)]
fn process_embedded_script(
    db: &dyn Db,
    file: SourceFile,
    script: &ScriptDescriptor,
    base_offset: u32,
    options: CheckOptions,
    trace_flow: bool,
    structure: &lyze_hir::HtmlStructure,
    env: Option<&ClassicGlobalEnv>,
    mut diagnostics: Option<&mut Vec<Diagnostic>>,
) -> InferredUnit {
    let unit = JsUnit::Embedded {
        host: file,
        script: ScriptId(script.index),
    };
    let hir = unit_hir(db, unit);
    let unit_sm = unit_source_map(db, unit);

    let mut imported_nominals = Vec::new();
    let mut imported_regexes = Vec::new();
    let imported_types = if script.kind == ScriptKind::Module {
        let canonical = crate::modules::canonical_importmap_host(db, file);
        let host_ctx = HostContext::new(db, HostContextKind::HtmlHost(canonical));
        resolve_unit_imports(
            db,
            file,
            &hir,
            Some(&unit_sm),
            base_offset,
            host_ctx,
            diagnostics.as_deref_mut(),
            &mut imported_nominals,
            &mut imported_regexes,
        )
    } else {
        Vec::new()
    };

    let html_dom = Some(HtmlDomContext {
        element_ids: structure.element_ids.clone(),
        script_index: script.index,
        is_module_or_defer: script.kind == ScriptKind::Module || script.defer,
    });
    let external_globals = env.map_or_else(Vec::new, |e| e.top_level_types.clone());
    let inference = infer_unit(
        &hir,
        &InferOptions {
            strict: options.strict,
            env: EnvKind::Browser,
            file_hash: crate::path_file_hash(db, file),
            external_globals,
            imported_nominals,
            imported_types,
            imported_regexes,
            cjs_requires: Vec::new(),
            jsdoc_imports: Vec::new(),
            html_dom,
            trace_flow,
            interface_only: false,
            export_top_level: script.kind != ScriptKind::Module,
            export_module: false,
        },
    );

    if let Some(diags) = diagnostics {
        for diag in unit_syntax_diagnostics(db, unit).iter() {
            diags.push(Diagnostic::from_syntax(
                "js-syntax",
                diag.offset_by(base_offset),
            ));
        }

        let suppress_unresolved = env.is_some_and(|e| e.has_external_classic);
        check_unit_hir(
            &hir,
            &unit_sm,
            base_offset,
            false,
            |name| {
                let is_named_elem = !options.strict
                    && is_valid_html_global_id(name)
                    && structure
                        .element_ids
                        .iter()
                        .any(|(id, _, _)| id.as_ref() == name);
                is_named_elem
                    || match env {
                        Some(e) => e.is_allowed_global(name),
                        None => is_builtin_global(name, EnvKind::Browser),
                    }
            },
            suppress_unresolved,
            diags,
        );

        push_type_diagnostics(
            &inference.diagnostics,
            &unit_sm,
            base_offset,
            options.strict,
            diags,
        );
    }

    InferredUnit {
        base_offset,
        hir,
        source_map: unit_sm,
        inference,
    }
}

pub(crate) fn check_html_file(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    diagnostics: &mut Vec<Diagnostic>,
) -> Vec<InferredUnit> {
    let mut inferred = options.verify_invariants.then(Vec::new);
    run_html_file(
        db,
        file,
        options,
        false,
        Some(diagnostics),
        inferred.as_mut(),
    );
    inferred.unwrap_or_default()
}

pub(crate) fn check_html_file_with_stats(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    diagnostics: &mut Vec<Diagnostic>,
) -> (Vec<InferredUnit>, lyze_types::EpistemicStats) {
    let mut inferred = Vec::new();
    run_html_file(
        db,
        file,
        options,
        false,
        Some(diagnostics),
        Some(&mut inferred),
    );
    let mut stats = lyze_types::EpistemicStats::default();
    for unit in &inferred {
        stats.merge(&lyze_types::EpistemicStats::compute(&unit.inference));
    }
    (inferred, stats)
}

pub(crate) fn infer_html_units(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    inferred: &mut Vec<InferredUnit>,
) {
    run_html_file(db, file, options, false, None, Some(inferred));
}

pub(crate) fn infer_html_units_with_trace(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    inferred: &mut Vec<InferredUnit>,
) {
    run_html_file(db, file, options, true, None, Some(inferred));
}

fn run_html_file(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    trace_flow: bool,
    mut diagnostics: Option<&mut Vec<Diagnostic>>,
    mut inferred: Option<&mut Vec<InferredUnit>>,
) {
    if let Some(diags) = diagnostics.as_deref_mut() {
        for diag in html_syntax_diagnostics(db, file).iter() {
            diags.push(Diagnostic::from_syntax("html-syntax", diag.clone()));
        }
    }

    let structure = html_structure(db, file);
    let source_map = html_source_map(db, file);

    if let Some(base_href) = &structure.base_href {
        let out_of_order = structure.scripts.iter().any(|s| {
            !s.in_template
                && s.kind == ScriptKind::ImportMap
                && base_href.before_script_index > s.index
        });
        if out_of_order && let Some(diags) = diagnostics.as_deref_mut() {
            diags.push(Diagnostic {
                code: "importmap-invalid",
                severity: Severity::Warning,
                message: "`<base href>` appears after `<script type=\"importmap\">` and will not affect it".to_string(),
                span: source_map
                    .base_href_span
                    .unwrap_or_else(|| TextSpan::new(0, 0)),
                help: None,
                labels: Vec::new(),
            });
        }
    }

    let mut phase1_blocking = Vec::new();
    let mut phase2_defer = Vec::new();
    let mut phase3_modules = Vec::new();
    let mut independent = Vec::new();

    for script in &structure.scripts {
        if script.in_template {
            continue;
        }
        match script.kind {
            ScriptKind::ImportMap => {
                if let Some(diags) = diagnostics.as_deref_mut() {
                    let script_spans = source_map.scripts.get(script.index as usize);
                    if !script.is_inline {
                        let span = script_spans
                            .and_then(|s| s.src_value_span.or(Some(s.tag_span)))
                            .unwrap_or_else(|| TextSpan::new(0, 0));
                        diags.push(Diagnostic {
                            code: "importmap-invalid",
                            severity: Severity::Error,
                            message: "External `<script type=\"importmap\" src=\"...\">` is not supported; inline the import map JSON".to_string(),
                            span,
                            help: None,
                            labels: Vec::new(),
                        });
                    } else {
                        let base_offset = script_base_offset(script_spans);
                        for diag in
                            html_importmap_diagnostics(db, file, ScriptId(script.index)).iter()
                        {
                            diags.push(importmap_diagnostic(diag, base_offset));
                        }
                    }
                }
            }
            ScriptKind::Classic => {
                if script.nomodule || (!script.is_inline && script.async_) {
                    independent.push(script);
                } else if !script.is_inline && script.defer {
                    phase2_defer.push(script);
                } else {
                    phase1_blocking.push(script);
                }
            }
            ScriptKind::Module => {
                phase3_modules.push(script);
            }
            ScriptKind::SpeculationRules | ScriptKind::Data => {}
        }
    }

    let doc_import_map = document_import_map(db, file);
    if let Some(diags) = diagnostics.as_deref_mut() {
        for warn in &doc_import_map.merge_warnings {
            diags.push(Diagnostic {
                code: "importmap-invalid",
                severity: Severity::Warning,
                message: warn.message.clone(),
                span: warn.span,
                help: None,
                labels: Vec::new(),
            });
        }
    }

    let mut env = ClassicGlobalEnv::new();

    for script in phase1_blocking {
        if !script.is_inline {
            let src_span = source_map
                .scripts
                .get(script.index as usize)
                .and_then(|s| s.src_value_span.or(Some(s.tag_span)))
                .unwrap_or_else(|| TextSpan::new(0, 0));
            if let Some(src) = &script.src {
                match resolve_html_script_src(db, file, src) {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = db.file_for_path(&path) {
                            let summary = classic_script_summary(db, target);
                            env.fold_external_classic(
                                summary,
                                src_span,
                                diagnostics.as_deref_mut(),
                            );
                        } else {
                            env.has_external_classic = true;
                        }
                    }
                    ResolutionResult::ExternalUrl(_) => {
                        env.has_external_classic = true;
                    }
                    ResolutionResult::Unresolved => {
                        if let Some(diags) = diagnostics.as_deref_mut() {
                            diags.push(Diagnostic {
                                code: "unresolved-import",
                                severity: Severity::Error,
                                message: format!("Cannot resolve script '{src}'"),
                                span: src_span,
                                help: None,
                                labels: Vec::new(),
                            });
                        }
                    }
                }
            }
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        let unit = process_embedded_script(
            db,
            file,
            script,
            base_offset,
            options,
            trace_flow,
            structure,
            Some(&env),
            diagnostics.as_deref_mut(),
        );
        env.fold_script(
            db,
            file,
            script,
            base_offset,
            &unit.inference,
            diagnostics.as_deref_mut(),
        );
        if let Some(out) = inferred.as_deref_mut() {
            out.push(unit);
        }
    }

    for script in phase2_defer {
        if !script.is_inline {
            let src_span = source_map
                .scripts
                .get(script.index as usize)
                .and_then(|s| s.src_value_span.or(Some(s.tag_span)))
                .unwrap_or_else(|| TextSpan::new(0, 0));
            if let Some(src) = &script.src {
                match resolve_html_script_src(db, file, src) {
                    ResolutionResult::LocalFile(path) => {
                        if let Some(target) = db.file_for_path(&path) {
                            let summary = classic_script_summary(db, target);
                            env.fold_external_classic(
                                summary,
                                src_span,
                                diagnostics.as_deref_mut(),
                            );
                        } else {
                            env.has_external_classic = true;
                        }
                    }
                    ResolutionResult::ExternalUrl(_) => {
                        env.has_external_classic = true;
                    }
                    ResolutionResult::Unresolved => {
                        if let Some(diags) = diagnostics.as_deref_mut() {
                            diags.push(Diagnostic {
                                code: "unresolved-import",
                                severity: Severity::Error,
                                message: format!("Cannot resolve script '{src}'"),
                                span: src_span,
                                help: None,
                                labels: Vec::new(),
                            });
                        }
                    }
                }
            }
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        let unit = process_embedded_script(
            db,
            file,
            script,
            base_offset,
            options,
            trace_flow,
            structure,
            Some(&env),
            diagnostics.as_deref_mut(),
        );
        env.fold_script(
            db,
            file,
            script,
            base_offset,
            &unit.inference,
            diagnostics.as_deref_mut(),
        );
        if let Some(out) = inferred.as_deref_mut() {
            out.push(unit);
        }
    }

    for script in phase3_modules {
        if !script.is_inline {
            if let Some(src) = &script.src
                && matches!(
                    resolve_html_script_src(db, file, src),
                    ResolutionResult::Unresolved
                )
                && let Some(diags) = diagnostics.as_deref_mut()
            {
                let src_span = source_map
                    .scripts
                    .get(script.index as usize)
                    .and_then(|s| s.src_value_span.or(Some(s.tag_span)))
                    .unwrap_or_else(|| TextSpan::new(0, 0));
                diags.push(Diagnostic {
                    code: "unresolved-import",
                    severity: Severity::Error,
                    message: format!("Cannot resolve script '{src}'"),
                    span: src_span,
                    help: None,
                    labels: Vec::new(),
                });
            }
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        let unit = process_embedded_script(
            db,
            file,
            script,
            base_offset,
            options,
            trace_flow,
            structure,
            Some(&env),
            diagnostics.as_deref_mut(),
        );
        if let Some(out) = inferred.as_deref_mut() {
            out.push(unit);
        }
    }

    for script in independent {
        if !script.is_inline {
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        let unit = process_embedded_script(
            db,
            file,
            script,
            base_offset,
            options,
            trace_flow,
            structure,
            None,
            diagnostics.as_deref_mut(),
        );
        if let Some(out) = inferred.as_deref_mut() {
            out.push(unit);
        }
    }
}
