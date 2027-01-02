use std::collections::{HashMap, HashSet};

use lyze_hir::{
    BinaryOp, BindingId, BindingKind, DiagnosticLabel, Expr, ExprId, HirSourceMap, HirUnit,
    LogicalOp, ScopeId, Stmt, TextSpan, UnaryOp,
};
use lyze_types::TypeDiagnostic;

use crate::{Diagnostic, Severity};

fn typeof_ident_name(hir: &HirUnit, expr_id: ExprId) -> Option<Box<str>> {
    if let Expr::Unary {
        op: UnaryOp::Typeof,
        arg,
    } = hir.exprs.get(expr_id.0 as usize)?
        && let Expr::Ident { ref_id } = hir.exprs.get(arg.0 as usize)?
    {
        let r = hir.references.get(ref_id.0 as usize)?;
        if r.resolved.is_none() {
            return Some(r.name.clone());
        }
    }
    None
}

fn string_lit_value(hir: &HirUnit, expr_id: ExprId) -> Option<&str> {
    if let Expr::Str(s) = hir.exprs.get(expr_id.0 as usize)? {
        Some(s.as_ref())
    } else {
        None
    }
}

fn window_member_guard_name(hir: &HirUnit, expr_id: ExprId) -> Option<Box<str>> {
    if let Expr::Member {
        object,
        prop,
        optional: _,
    } = hir.exprs.get(expr_id.0 as usize)?
        && let Expr::Ident { ref_id } = hir.exprs.get(object.0 as usize)?
    {
        let r = hir.references.get(ref_id.0 as usize)?;
        if r.resolved.is_none() && matches!(r.name.as_ref(), "window" | "globalThis") {
            return Some(prop.clone());
        }
    }
    None
}

fn extract_typeof_guards(hir: &HirUnit, expr_id: ExprId, out: &mut Vec<Box<str>>) {
    if let Some(name) = window_member_guard_name(hir, expr_id) {
        out.push(name);
        return;
    }
    match hir.exprs.get(expr_id.0 as usize) {
        Some(Expr::Binary { op, left, right }) => {
            if matches!(op, BinaryOp::StrictNeq | BinaryOp::Neq) {
                if let Some(name) = typeof_ident_name(hir, *left)
                    && string_lit_value(hir, *right) == Some("undefined")
                {
                    out.push(name);
                } else if let Some(name) = typeof_ident_name(hir, *right)
                    && string_lit_value(hir, *left) == Some("undefined")
                {
                    out.push(name);
                } else if let Some(name) = window_member_guard_name(hir, *left)
                    && matches!(
                        hir.exprs.get(right.0 as usize),
                        Some(Expr::Undefined | Expr::Null)
                    )
                {
                    out.push(name);
                } else if let Some(name) = window_member_guard_name(hir, *right)
                    && matches!(
                        hir.exprs.get(left.0 as usize),
                        Some(Expr::Undefined | Expr::Null)
                    )
                {
                    out.push(name);
                }
            } else if matches!(op, BinaryOp::StrictEq | BinaryOp::Eq) {
                let is_defined = |s: &str| {
                    matches!(
                        s,
                        "object"
                            | "function"
                            | "string"
                            | "number"
                            | "boolean"
                            | "symbol"
                            | "bigint"
                    )
                };
                if let Some(name) = typeof_ident_name(hir, *left)
                    && string_lit_value(hir, *right).is_some_and(is_defined)
                {
                    out.push(name);
                } else if let Some(name) = typeof_ident_name(hir, *right)
                    && string_lit_value(hir, *left).is_some_and(is_defined)
                {
                    out.push(name);
                }
            }
        }
        Some(Expr::Logical {
            op: LogicalOp::And,
            left,
            right,
        }) => {
            extract_typeof_guards(hir, *left, out);
            extract_typeof_guards(hir, *right, out);
        }
        _ => {}
    }
}

fn collect_typeof_guarded_spans(
    hir: &HirUnit,
    source_map: &HirSourceMap,
) -> HashMap<Box<str>, Vec<TextSpan>> {
    let mut map: HashMap<Box<str>, Vec<TextSpan>> = HashMap::new();
    let mut buf = Vec::new();
    for stmt in &hir.stmts {
        if let Stmt::If {
            test, consequent, ..
        } = stmt
        {
            buf.clear();
            extract_typeof_guards(hir, *test, &mut buf);
            if !buf.is_empty()
                && let Some(&span) = source_map.stmt_spans.get(consequent.0 as usize)
            {
                for name in buf.drain(..) {
                    map.entry(name).or_default().push(span);
                }
            }
        }
    }
    for expr in &hir.exprs {
        match expr {
            Expr::Logical {
                op: LogicalOp::And,
                left,
                right,
            } => {
                buf.clear();
                extract_typeof_guards(hir, *left, &mut buf);
                if !buf.is_empty()
                    && let Some(&span) = source_map.expr_spans.get(right.0 as usize)
                {
                    for name in buf.drain(..) {
                        map.entry(name).or_default().push(span);
                    }
                }
            }
            Expr::Conditional {
                test, consequent, ..
            } => {
                buf.clear();
                extract_typeof_guards(hir, *test, &mut buf);
                if !buf.is_empty()
                    && let Some(&span) = source_map.expr_spans.get(consequent.0 as usize)
                {
                    for name in buf.drain(..) {
                        map.entry(name).or_default().push(span);
                    }
                }
            }
            _ => {}
        }
    }
    map
}

fn is_guarded_by_typeof(
    guards: &HashMap<Box<str>, Vec<TextSpan>>,
    name: &str,
    span: TextSpan,
) -> bool {
    guards.get(name).is_some_and(|spans| {
        spans
            .iter()
            .any(|s| span.start >= s.start && span.end <= s.end)
    })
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

    let typeof_guards = if !is_dts && !hir.has_syntax_errors && !suppress_unresolved {
        collect_typeof_guarded_spans(hir, source_map)
    } else {
        HashMap::new()
    };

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
            && !is_guarded_by_typeof(&typeof_guards, &ref_data.name, *span)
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
        let span = diag
            .binding
            .and_then(|b| source_map.binding_spans.get(b.0 as usize).copied())
            .or_else(|| source_map.expr_spans.get(diag.expr.0 as usize).copied())
            .unwrap_or_else(|| TextSpan::new(0, 0))
            .offset_by(base_offset);
        let severity = if matches!(
            diag.code,
            lyze_types::TypeDiagCode::JsDocPrivateAccess
                | lyze_types::TypeDiagCode::CannotInferType
        ) && strict
        {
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
