use std::collections::HashSet;

use lyze_db::{Db, SourceFile};
use lyze_hir::TextSpan;

use crate::{Diagnostic, InferredUnit, Severity};

pub(crate) fn verify_file_invariants(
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
