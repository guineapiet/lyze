use std::collections::HashMap;

use lyze_db::{Db, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    BindingKind, DiagnosticLabel, ImportMapDiagnostic, ImportMapDiagnosticSeverity,
    ScriptDescriptor, ScriptKind, ScriptSpans, TextSpan, html_importmap_diagnostics,
    html_source_map, html_structure, html_syntax_diagnostics, unit_hir, unit_source_map,
    unit_syntax_diagnostics,
};

use crate::builtins::{is_browser_global, is_es_global, is_restricted_global};
use crate::{Diagnostic, Severity, check_unit_hir};

struct ClassicGlobalEnv {
    decls: HashMap<Box<str>, (BindingKind, TextSpan)>,
    has_external_classic: bool,
}

impl ClassicGlobalEnv {
    fn new() -> Self {
        Self {
            decls: HashMap::new(),
            has_external_classic: false,
        }
    }

    fn is_allowed_global(&self, name: &str) -> bool {
        is_es_global(name) || is_browser_global(name) || self.decls.contains_key(name)
    }

    fn fold_script(
        &mut self,
        db: &dyn Db,
        file: SourceFile,
        script: &ScriptDescriptor,
        base_offset: u32,
        diagnostics: &mut Vec<Diagnostic>,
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
                diagnostics.push(Diagnostic {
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
                continue;
            }

            if let Some(&(prev_kind, prev_span)) = self.decls.get(&decl.name) {
                if prev_kind.is_lexical() || decl.kind.is_lexical() {
                    diagnostics.push(Diagnostic {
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

fn check_embedded_script(
    db: &dyn Db,
    file: SourceFile,
    script: &ScriptDescriptor,
    base_offset: u32,
    is_allowed_global: impl Fn(&str) -> bool,
    suppress_unresolved: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let unit = JsUnit::Embedded {
        host: file,
        script: ScriptId(script.index),
    };
    for diag in unit_syntax_diagnostics(db, unit).iter() {
        diagnostics.push(Diagnostic::from_syntax(
            "js-syntax",
            diag.offset_by(base_offset),
        ));
    }

    let hir = unit_hir(db, unit);
    let unit_sm = unit_source_map(db, unit);
    check_unit_hir(
        &hir,
        &unit_sm,
        base_offset,
        false,
        is_allowed_global,
        suppress_unresolved,
        diagnostics,
    );
}

pub(crate) fn check_html_file(db: &dyn Db, file: SourceFile, diagnostics: &mut Vec<Diagnostic>) {
    for diag in html_syntax_diagnostics(db, file).iter() {
        diagnostics.push(Diagnostic::from_syntax("html-syntax", diag.clone()));
    }

    let structure = html_structure(db, file);
    let source_map = html_source_map(db, file);

    if let Some(base_href) = &structure.base_href {
        let out_of_order = structure.scripts.iter().any(|s| {
            !s.in_template
                && s.kind == ScriptKind::ImportMap
                && base_href.before_script_index > s.index
        });
        if out_of_order {
            diagnostics.push(Diagnostic {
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
                let script_spans = source_map.scripts.get(script.index as usize);
                if !script.is_inline {
                    let span = script_spans
                        .and_then(|s| s.src_value_span.or(Some(s.tag_span)))
                        .unwrap_or_else(|| TextSpan::new(0, 0));
                    diagnostics.push(Diagnostic {
                        code: "importmap-invalid",
                        severity: Severity::Error,
                        message: "External `<script type=\"importmap\" src=\"...\">` is not supported; inline the import map JSON".to_string(),
                        span,
                        help: None,
                        labels: Vec::new(),
                    });
                } else {
                    let base_offset = script_base_offset(script_spans);
                    for diag in html_importmap_diagnostics(db, file, ScriptId(script.index)).iter()
                    {
                        diagnostics.push(importmap_diagnostic(diag, base_offset));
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

    let mut env = ClassicGlobalEnv::new();

    for script in phase1_blocking {
        if !script.is_inline {
            env.has_external_classic = true;
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        check_embedded_script(
            db,
            file,
            script,
            base_offset,
            |name| env.is_allowed_global(name),
            env.has_external_classic,
            diagnostics,
        );
        env.fold_script(db, file, script, base_offset, diagnostics);
    }

    for script in phase2_defer {
        if !script.is_inline {
            env.has_external_classic = true;
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        check_embedded_script(
            db,
            file,
            script,
            base_offset,
            |name| env.is_allowed_global(name),
            env.has_external_classic,
            diagnostics,
        );
        env.fold_script(db, file, script, base_offset, diagnostics);
    }

    for script in phase3_modules {
        if !script.is_inline {
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        check_embedded_script(
            db,
            file,
            script,
            base_offset,
            |name| env.is_allowed_global(name),
            env.has_external_classic,
            diagnostics,
        );
    }

    for script in independent {
        if !script.is_inline {
            continue;
        }
        let base_offset = script_base_offset(source_map.scripts.get(script.index as usize));
        check_embedded_script(
            db,
            file,
            script,
            base_offset,
            |name| is_es_global(name) || is_browser_global(name),
            false,
            diagnostics,
        );
    }
}
