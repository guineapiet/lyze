use std::collections::HashSet;

use lyze_db::{Db, SourceFile};
use lyze_hir::TextSpan;

use crate::{CheckOptions, Diagnostic, InferredUnit, Severity};

pub(crate) fn verify_file_invariants(
    db: &dyn Db,
    file: SourceFile,
    options: CheckOptions,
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
                    panic!(
                        "invariant violation in {}: narrow event for binding {:?} collapsed `{base_disp}` to `unknown`",
                        path.display(),
                        ev.binding_name.as_deref().unwrap_or("?"),
                    );
                }
            }
        }
        let proof_mode = if options.certified {
            lyze_proof::ProofMode::Certified
        } else if options.strict {
            lyze_proof::ProofMode::Strict
        } else {
            lyze_proof::ProofMode::Standard
        };
        let violations = lyze_proof::verify_unit_proof(&unit.hir, &unit.inference, proof_mode);
        assert!(
            violations.is_empty(),
            "proof violation in {} ({}): {:?}",
            path.display(),
            violations[0].kind as u8,
            violations
        );
    }
}
