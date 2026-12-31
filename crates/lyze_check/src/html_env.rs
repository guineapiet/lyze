use std::collections::HashMap;

use lyze_db::{Db, JsUnit, ScriptId, SourceFile};
use lyze_hir::{
    BindingKind, DiagnosticLabel, ImportMapDiagnostic, ImportMapDiagnosticSeverity,
    ScriptDescriptor, ScriptSpans, TextSpan, unit_hir, unit_source_map,
};
use lyze_types::{EnvKind, ExportedTy, UnitInferenceResult};

use crate::builtins::{is_builtin_global, is_restricted_global};
use crate::modules::ClassicScriptSummary;
use crate::{Diagnostic, Severity};

pub(super) struct ClassicGlobalEnv {
    pub(super) decls: HashMap<Box<str>, (BindingKind, TextSpan)>,
    pub(super) top_level_types: Vec<(Box<str>, ExportedTy)>,
    pub(super) window_globals: Vec<(Box<str>, ExportedTy)>,
    pub(super) has_external_classic: bool,
}

impl ClassicGlobalEnv {
    pub(super) fn new() -> Self {
        Self {
            decls: HashMap::new(),
            top_level_types: Vec::new(),
            window_globals: Vec::new(),
            has_external_classic: false,
        }
    }

    pub(super) fn is_allowed_global(&self, name: &str) -> bool {
        is_builtin_global(name, EnvKind::Browser) || self.decls.contains_key(name)
    }

    pub(super) fn fold_script(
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
            upsert_global(&mut self.top_level_types, name, ty);
            let is_non_lexical = hir
                .top_level_decls
                .iter()
                .any(|d| &d.name == name && !d.kind.is_lexical());
            if is_non_lexical {
                upsert_global(&mut self.window_globals, name, ty);
            }
        }

        for (name, ty) in &inference.window_globals {
            upsert_global(&mut self.window_globals, name, ty);
        }
    }

    pub(super) fn fold_external_classic(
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

            upsert_global(&mut self.top_level_types, name, ty);
            if !kind.is_lexical() {
                upsert_global(&mut self.window_globals, name, ty);
            }
        }
        for (name, ty) in &summary.window_globals {
            upsert_global(&mut self.window_globals, name, ty);
        }
    }
}

fn upsert_global(vec: &mut Vec<(Box<str>, ExportedTy)>, name: &str, ty: &ExportedTy) {
    if let Some(slot) = vec.iter_mut().find(|(n, _)| n.as_ref() == name) {
        slot.1 = ty.clone();
    } else {
        vec.push((name.into(), ty.clone()));
    }
}

pub(super) fn binding_kind_keyword(kind: BindingKind) -> &'static str {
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

pub(super) fn importmap_diagnostic(diag: &ImportMapDiagnostic, base_offset: u32) -> Diagnostic {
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

pub(super) fn script_base_offset(script_spans: Option<&ScriptSpans>) -> u32 {
    script_spans
        .and_then(|spans| spans.body_span)
        .map_or(0, |span| span.start)
}

pub(super) fn is_valid_html_global_id(name: &str) -> bool {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_' || first == '$') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}
