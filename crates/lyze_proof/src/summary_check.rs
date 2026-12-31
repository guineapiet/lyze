use lyze_types::{Ty, TypeId, TypeStore, UnitInferenceResult, UnitProofCertificate};

use crate::{ProofViolation, ProofViolationKind, type_id_valid};

fn is_gradual(res: &UnitInferenceResult, ty: TypeId) -> bool {
    matches!(res.store.get(ty), Ty::Any | Ty::Dynamic(_) | Ty::Error)
}

pub(crate) fn check_summaries(
    res: &UnitInferenceResult,
    cert: &UnitProofCertificate,
    violations: &mut Vec<ProofViolation>,
) {
    for sum in &cert.summary_certificates {
        if !type_id_valid(res, sum.declared_or_inferred_ret)
            || !type_id_valid(res, sum.summary_ret_union)
        {
            violations.push(ProofViolation::new(
                ProofViolationKind::InvalidTypeId,
                format!("summary `{}` contains out-of-bounds TypeId", sum.fn_name),
            ));
            continue;
        }
        if !sum.guarded_throws_have_valid_bdd {
            violations.push(ProofViolation::new(
                ProofViolationKind::ContradictorySummary,
                format!(
                    "summary `{}` has guarded throw referencing invalid BDD node",
                    sum.fn_name
                ),
            ));
        }
        let decl_ret = sum.declared_or_inferred_ret;
        let sum_ret = sum.summary_ret_union;
        if decl_ret != TypeStore::NEVER
            && sum_ret != TypeStore::NEVER
            && decl_ret != TypeStore::UNKNOWN
            && sum_ret != TypeStore::UNKNOWN
            && !is_gradual(res, decl_ret)
            && !is_gradual(res, sum_ret)
            && res.store.is_disjoint(decl_ret, sum_ret)
        {
            violations.push(ProofViolation::new(
                ProofViolationKind::ContradictorySummary,
                format!(
                    "summary `{}` return `{}` is disjoint from declared/inferred return `{}`",
                    sum.fn_name,
                    res.store.display(sum_ret),
                    res.store.display(decl_ret)
                ),
            ));
        }
    }
}

pub(crate) fn check_certified_escape_hatches(
    res: &UnitInferenceResult,
    cert: &UnitProofCertificate,
    violations: &mut Vec<ProofViolation>,
) {
    for hatch in &cert.escape_hatches {
        let diag_covers = match hatch.expr {
            Some(expr_id) => res.diagnostics.iter().any(|d| {
                d.expr == expr_id
                    && matches!(
                        d.code,
                        lyze_types::TypeDiagCode::CertifiedDynamicEscape
                            | lyze_types::TypeDiagCode::CertifiedGradualDowncast
                            | lyze_types::TypeDiagCode::CertifiedImpureCoercion
                            | lyze_types::TypeDiagCode::CertifiedVarianceViolation
                            | lyze_types::TypeDiagCode::CertifiedOobAccess
                            | lyze_types::TypeDiagCode::CertifiedClassInvariant
                    )
            }),
            None => res.diagnostics.iter().any(|d| {
                matches!(
                    d.code,
                    lyze_types::TypeDiagCode::CertifiedDynamicEscape
                        | lyze_types::TypeDiagCode::CertifiedClassInvariant
                )
            }),
        };
        if !diag_covers {
            let mut v = ProofViolation::new(
                ProofViolationKind::UncertifiedEscapeHatch,
                format!(
                    "certified mode recorded undiagnosed escape hatch {:?}: {}",
                    hatch.kind, hatch.detail
                ),
            );
            if let Some(expr) = hatch.expr {
                v = v.with_expr(expr);
            }
            if let Some(stmt) = hatch.stmt {
                v = v.with_stmt(stmt);
            }
            violations.push(v);
        }
    }
}
