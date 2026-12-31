use std::collections::HashSet;

use lyze_db::{Db, SourceFile};
use lyze_hir::TextSpan;

use crate::{CheckOptions, Diagnostic, InferredUnit, Severity};

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ProofCheckStats {
    pub(crate) units: u64,
    pub(crate) obligations: u64,
    pub(crate) violations: u64,
}

fn push_invariant(out: &mut Vec<Diagnostic>, code: &'static str, span: TextSpan, message: String) {
    out.push(Diagnostic {
        code,
        severity: Severity::Error,
        message,
        span,
        help: None,
        labels: Vec::new(),
    });
}

fn violation_span(unit: &InferredUnit, v: &lyze_proof::ProofViolation) -> TextSpan {
    if let Some(eid) = v.expr
        && let Some(&sp) = unit.source_map.expr_spans.get(eid.0 as usize)
    {
        return sp.offset_by(unit.base_offset);
    }
    if let Some(sid) = v.stmt
        && let Some(&sp) = unit.source_map.stmt_spans.get(sid.0 as usize)
    {
        return sp.offset_by(unit.base_offset);
    }
    if let Some(bid) = v.binding
        && let Some(&sp) = unit.source_map.binding_spans.get(bid.0 as usize)
    {
        return sp.offset_by(unit.base_offset);
    }
    TextSpan::new(0, 0)
}

pub(crate) fn verify_file_invariants(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
    diagnostics: &[Diagnostic],
    units: &[InferredUnit],
    out: &mut Vec<Diagnostic>,
) -> ProofCheckStats {
    let text_len = file.text(db).len() as u32;
    let path = file.path(db);
    let mut seen: HashSet<(Severity, TextSpan, &str, &str)> = HashSet::new();
    let mut stats = ProofCheckStats::default();

    for diag in diagnostics {
        let clamped_span = if diag.span.start <= diag.span.end && diag.span.end <= text_len {
            diag.span
        } else {
            TextSpan::new(0, 0)
        };
        if !seen.insert((diag.severity, diag.span, diag.code, diag.message.as_str())) {
            push_invariant(
                out,
                "internal-invariant",
                clamped_span,
                format!(
                    "invariant violation in {}: duplicate diagnostic {:?}[{}] at {:?}: {}",
                    path.display(),
                    diag.severity,
                    diag.code,
                    diag.span,
                    diag.message
                ),
            );
        }
        if !(diag.span.start <= diag.span.end && diag.span.end <= text_len) {
            push_invariant(
                out,
                "internal-invariant",
                TextSpan::new(0, 0),
                format!(
                    "invariant violation in {}: diagnostic span {:?} out of bounds (len {text_len}) for [{}] {}",
                    path.display(),
                    diag.span,
                    diag.code,
                    diag.message
                ),
            );
        }
        for label in &diag.labels {
            if !(label.span.start <= label.span.end && label.span.end <= text_len) {
                push_invariant(
                    out,
                    "internal-invariant",
                    clamped_span,
                    format!(
                        "invariant violation in {}: label span {:?} out of bounds (len {text_len}) for [{}] {}",
                        path.display(),
                        label.span,
                        diag.code,
                        diag.message
                    ),
                );
            }
        }
        if matches!(diag.code, "nullable-access" | "not-callable")
            && diag.message.contains("`unknown`")
        {
            push_invariant(
                out,
                "internal-invariant",
                clamped_span,
                format!(
                    "invariant violation in {}: diagnostic [{}] reports `unknown` type: {}",
                    path.display(),
                    diag.code,
                    diag.message
                ),
            );
        }
    }

    let proof_mode = if options.certified {
        lyze_proof::ProofMode::Certified
    } else if options.strict {
        lyze_proof::ProofMode::Strict
    } else {
        lyze_proof::ProofMode::Standard
    };

    for unit in units {
        if unit.inference.dynamic_expr_count > unit.inference.total_expr_count {
            push_invariant(
                out,
                "internal-invariant",
                TextSpan::new(0, 0),
                format!(
                    "invariant violation in {}: dynamic_expr_count ({}) > total_expr_count ({})",
                    path.display(),
                    unit.inference.dynamic_expr_count,
                    unit.inference.total_expr_count
                ),
            );
        }
        if unit.inference.expr_types.len() != unit.hir.exprs.len() {
            push_invariant(
                out,
                "internal-invariant",
                TextSpan::new(0, 0),
                format!(
                    "invariant violation in {}: expr_types.len() ({}) != hir.exprs.len() ({})",
                    path.display(),
                    unit.inference.expr_types.len(),
                    unit.hir.exprs.len()
                ),
            );
        }
        if unit.inference.binding_types.len() != unit.hir.bindings.len() {
            push_invariant(
                out,
                "internal-invariant",
                TextSpan::new(0, 0),
                format!(
                    "invariant violation in {}: binding_types.len() ({}) != hir.bindings.len() ({})",
                    path.display(),
                    unit.inference.binding_types.len(),
                    unit.hir.bindings.len()
                ),
            );
        }
        for ev in &unit.inference.flow_events {
            if let Some(b) = ev.binding
                && matches!(ev.kind, lyze_types::FlowEventKind::Narrow { .. })
                && ev.ty.as_ref() == "unknown"
            {
                let is_prop_narrow = matches!(
                    &ev.kind,
                    lyze_types::FlowEventKind::Narrow { condition }
                        if condition.contains(" (.") || condition.starts_with("assign .")
                );
                if is_prop_narrow {
                    continue;
                }
                let base_ty = unit.inference.binding_types[b.0 as usize];
                let base_is_unknown_or_gradual = matches!(
                    unit.inference.store.get(base_ty),
                    lyze_types::Ty::Unknown
                        | lyze_types::Ty::Any
                        | lyze_types::Ty::Dynamic(_)
                        | lyze_types::Ty::Error
                );
                if !base_is_unknown_or_gradual {
                    let base_disp = unit.inference.store.display(base_ty);
                    push_invariant(
                        out,
                        "internal-invariant",
                        TextSpan::new(0, 0),
                        format!(
                            "invariant violation in {}: narrow event for binding {:?} collapsed `{base_disp}` to `unknown`",
                            path.display(),
                            ev.binding_name.as_deref().unwrap_or("?"),
                        ),
                    );
                }
            }
        }
        stats.units += 1;
        let cert_obligations = unit.inference.proof_cert.as_ref().map_or(0, |cert| {
            cert.loop_certificates.len()
                + cert.capture_certificates.len()
                + cert.try_catch_certificates.len()
                + cert.summary_certificates.len()
        });
        stats.obligations += (cert_obligations + unit.hir.exprs.len()) as u64;
        let violations = lyze_proof::verify_unit_proof(&unit.hir, &unit.inference, proof_mode);
        stats.violations += violations.len() as u64;
        for v in violations {
            let sp = violation_span(unit, &v);
            let clamped = if sp.start <= sp.end && sp.end <= text_len {
                sp
            } else {
                TextSpan::new(0, 0)
            };
            push_invariant(
                out,
                "proof-violation",
                clamped,
                format!("proof violation ({:?}): {}", v.kind, v.message),
            );
        }
    }

    stats
}
