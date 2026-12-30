use std::collections::HashSet;

use lyze_hir::{BindingId, BindingKind, DiagnosticLabel, HirSourceMap, HirUnit, ScopeId, TextSpan};
use lyze_types::TypeDiagnostic;

use crate::{Diagnostic, Severity};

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
    strict: bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for diag in type_diags {
        let span = source_map
            .expr_spans
            .get(diag.expr.0 as usize)
            .copied()
            .unwrap_or_else(|| TextSpan::new(0, 0))
            .offset_by(base_offset);
        let severity = if diag.code == lyze_types::TypeDiagCode::JsDocPrivateAccess && strict {
            Severity::Error
        } else if diag.code.is_warning() {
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
