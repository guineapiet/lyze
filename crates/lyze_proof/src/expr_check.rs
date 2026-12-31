use lyze_hir::{AssignOp, AssignTarget, BinaryOp, Expr, ExprId, HirUnit, UnaryOp};
use lyze_types::{CallThrowInfo, Ty, TypeDiagCode, TypeId, TypeStore, UnitInferenceResult};

use crate::{ProofMode, ProofViolation, ProofViolationKind};

fn is_gradual_or_unknown(res: &UnitInferenceResult, ty: TypeId) -> bool {
    matches!(
        res.store.get(ty),
        Ty::Error | Ty::Never | Ty::Any | Ty::Dynamic(_) | Ty::Unknown
    )
}

fn is_boolean_like(res: &UnitInferenceResult, ty: TypeId) -> bool {
    if is_gradual_or_unknown(res, ty) {
        return true;
    }
    res.store.is_assignable(ty, TypeStore::BOOLEAN)
}

fn is_string_like(res: &UnitInferenceResult, ty: TypeId) -> bool {
    if is_gradual_or_unknown(res, ty) {
        return true;
    }
    res.store.is_assignable(ty, TypeStore::STRING)
}

fn is_number_like(res: &UnitInferenceResult, ty: TypeId) -> bool {
    if is_gradual_or_unknown(res, ty) {
        return true;
    }
    res.store.is_assignable(ty, TypeStore::NUMBER)
}

fn is_void_like(res: &UnitInferenceResult, ty: TypeId) -> bool {
    if is_gradual_or_unknown(res, ty) {
        return true;
    }
    matches!(res.store.get(ty), Ty::Undefined | Ty::Void)
}

pub(crate) fn check_expressions(
    hir: &HirUnit,
    res: &UnitInferenceResult,
    mode: ProofMode,
    violations: &mut Vec<ProofViolation>,
) {
    for (idx, expr) in hir.exprs.iter().enumerate() {
        let eid = ExprId(idx as u32);
        let ty = res.expr_types[idx];
        if ty == TypeStore::UNKNOWN {
            continue;
        }
        match expr {
            Expr::Number(_) if !is_number_like(res, ty) => {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::InvalidExprJudgment,
                        format!(
                            "number literal has non-number type `{}`",
                            res.store.display(ty)
                        ),
                    )
                    .with_expr(eid),
                );
            }
            Expr::Str(_) if !is_string_like(res, ty) => {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::InvalidExprJudgment,
                        format!(
                            "string literal has non-string type `{}`",
                            res.store.display(ty)
                        ),
                    )
                    .with_expr(eid),
                );
            }
            Expr::Bool(_) if !is_boolean_like(res, ty) => {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::InvalidExprJudgment,
                        format!(
                            "boolean literal has non-boolean type `{}`",
                            res.store.display(ty)
                        ),
                    )
                    .with_expr(eid),
                );
            }
            Expr::Null
                if !is_gradual_or_unknown(res, ty) && !matches!(res.store.get(ty), Ty::Null) =>
            {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::InvalidExprJudgment,
                        format!("null literal has type `{}`", res.store.display(ty)),
                    )
                    .with_expr(eid),
                );
            }
            Expr::Undefined if !is_void_like(res, ty) => {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::InvalidExprJudgment,
                        format!("undefined literal has type `{}`", res.store.display(ty)),
                    )
                    .with_expr(eid),
                );
            }
            Expr::Unary { op, .. } => match op {
                UnaryOp::Not if !is_boolean_like(res, ty) => {
                    violations.push(
                        ProofViolation::new(
                            ProofViolationKind::InvalidExprJudgment,
                            format!("`!` expression has type `{}`", res.store.display(ty)),
                        )
                        .with_expr(eid),
                    );
                }
                UnaryOp::Typeof if !is_string_like(res, ty) => {
                    violations.push(
                        ProofViolation::new(
                            ProofViolationKind::InvalidExprJudgment,
                            format!("`typeof` expression has type `{}`", res.store.display(ty)),
                        )
                        .with_expr(eid),
                    );
                }
                UnaryOp::Void if !is_void_like(res, ty) => {
                    violations.push(
                        ProofViolation::new(
                            ProofViolationKind::InvalidExprJudgment,
                            format!("`void` expression has type `{}`", res.store.display(ty)),
                        )
                        .with_expr(eid),
                    );
                }
                _ => {}
            },
            Expr::Binary { op, .. }
                if matches!(
                    op,
                    BinaryOp::Lt
                        | BinaryOp::Lte
                        | BinaryOp::Gt
                        | BinaryOp::Gte
                        | BinaryOp::Eq
                        | BinaryOp::Neq
                        | BinaryOp::StrictEq
                        | BinaryOp::StrictNeq
                        | BinaryOp::In
                        | BinaryOp::Instanceof
                ) && !is_boolean_like(res, ty) =>
            {
                violations.push(
                    ProofViolation::new(
                        ProofViolationKind::InvalidExprJudgment,
                        format!(
                            "comparison/relational op has non-boolean type `{}`",
                            res.store.display(ty)
                        ),
                    )
                    .with_expr(eid),
                );
            }
            Expr::Assign {
                target:
                    AssignTarget::Binding {
                        binding: Some(b), ..
                    },
                op: AssignOp::Assign,
                value,
            } => {
                let bi = b.0 as usize;
                let vi = value.0 as usize;
                if bi < res.binding_types.len() && vi < res.expr_types.len() {
                    let rhs_ty = res.expr_types[vi];
                    let full_ty = res.binding_types[bi];
                    let has_diag = res.diagnostics.iter().any(|d| {
                        (d.expr == eid || d.expr == *value)
                            && matches!(
                                d.code,
                                TypeDiagCode::TypeMismatch
                                    | TypeDiagCode::ReadonlyAssign
                                    | TypeDiagCode::ConstReassign
                                    | TypeDiagCode::CertifiedGradualDowncast
                                    | TypeDiagCode::CertifiedVarianceViolation
                            )
                    });
                    if !has_diag
                        && !is_gradual_or_unknown(res, rhs_ty)
                        && !is_gradual_or_unknown(res, full_ty)
                        && !res.store.is_assignable(rhs_ty, full_ty)
                    {
                        let is_annotated = hir.binding_jsdoc.iter().any(|(jb, _)| jb == b);
                        let prim_family = |t: TypeId| match res.store.get(t) {
                            Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => Some(0u8),
                            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => Some(1u8),
                            Ty::Boolean | Ty::BoolLiteral(_) => Some(2u8),
                            _ => None,
                        };
                        let is_prim_mismatch = matches!(
                            (prim_family(rhs_ty), prim_family(full_ty)),
                            (Some(a), Some(b)) if a != b
                        );
                        let should_report =
                            mode != ProofMode::Standard || is_annotated || is_prim_mismatch;
                        let std_lenient = mode == ProofMode::Standard
                            && !is_annotated
                            && (matches!(res.store.get(rhs_ty), Ty::Null | Ty::Undefined)
                                || matches!(res.store.get(full_ty), Ty::Undefined));
                        if should_report && !std_lenient {
                            violations.push(
                                ProofViolation::new(
                                    ProofViolationKind::UnsoundDirectWrite,
                                    format!(
                                        "direct write to binding #{} assigns `{}` which is not assignable to `{}`",
                                        b.0,
                                        res.store.display(rhs_ty),
                                        res.store.display(full_ty)
                                    ),
                                )
                                .with_expr(eid)
                                .with_binding(*b),
                            );
                        }
                    }
                }
            }
            Expr::Call { args, .. } => {
                if matches!(res.call_throws.get(&eid), Some(CallThrowInfo::Never)) {
                    for arg in args {
                        if matches!(
                            res.call_throws.get(&arg.expr_id()),
                            Some(CallThrowInfo::Always(_))
                        ) {
                            violations.push(
                                ProofViolation::new(
                                    ProofViolationKind::InvalidExprJudgment,
                                    "call claims CallThrowInfo::Never while an argument has CallThrowInfo::Always",
                                )
                                .with_expr(eid),
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
