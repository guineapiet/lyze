#![forbid(unsafe_code)]
#![deny(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable
)]

mod env_check;
mod expr_check;
mod summary_check;

use lyze_hir::{BindingId, ExprId, HirUnit, StmtId};
use lyze_types::{TypeId, UnitInferenceResult};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ProofMode {
    Standard,
    Strict,
    Certified,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum ProofViolationKind {
    MissingCertificate,
    ArenaLengthMismatch,
    InvalidTypeId,
    BindingMonotonicity,
    UnsoundDirectWrite,
    NonInductiveLoopInvariant,
    UnsoundClosureCapture,
    UnsoundCatchEntry,
    InvalidExprJudgment,
    ContradictorySummary,
    UncertifiedEscapeHatch,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofViolation {
    pub kind: ProofViolationKind,
    pub expr: Option<ExprId>,
    pub stmt: Option<StmtId>,
    pub binding: Option<BindingId>,
    pub message: String,
}

impl ProofViolation {
    pub(crate) fn new(kind: ProofViolationKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            expr: None,
            stmt: None,
            binding: None,
            message: message.into(),
        }
    }

    pub(crate) fn with_expr(mut self, expr: ExprId) -> Self {
        self.expr = Some(expr);
        self
    }

    pub(crate) fn with_stmt(mut self, stmt: StmtId) -> Self {
        self.stmt = Some(stmt);
        self
    }

    pub(crate) fn with_binding(mut self, binding: BindingId) -> Self {
        self.binding = Some(binding);
        self
    }
}

pub(crate) fn type_id_valid(res: &UnitInferenceResult, ty: TypeId) -> bool {
    (ty.0 as usize) < res.store.len()
}

pub fn verify_unit_proof(
    hir: &HirUnit,
    res: &UnitInferenceResult,
    mode: ProofMode,
) -> Vec<ProofViolation> {
    let mut violations = Vec::new();

    if res.expr_types.len() != hir.exprs.len() {
        violations.push(ProofViolation::new(
            ProofViolationKind::ArenaLengthMismatch,
            format!(
                "expr_types length {} != hir.exprs length {}",
                res.expr_types.len(),
                hir.exprs.len()
            ),
        ));
    }
    if res.binding_types.len() != hir.bindings.len() {
        violations.push(ProofViolation::new(
            ProofViolationKind::ArenaLengthMismatch,
            format!(
                "binding_types length {} != hir.bindings length {}",
                res.binding_types.len(),
                hir.bindings.len()
            ),
        ));
    }
    if res.binding_init_types.len() != hir.bindings.len() {
        violations.push(ProofViolation::new(
            ProofViolationKind::ArenaLengthMismatch,
            format!(
                "binding_init_types length {} != hir.bindings length {}",
                res.binding_init_types.len(),
                hir.bindings.len()
            ),
        ));
    }

    for (idx, &ty) in res.expr_types.iter().enumerate() {
        if !type_id_valid(res, ty) {
            violations.push(
                ProofViolation::new(
                    ProofViolationKind::InvalidTypeId,
                    format!("expr_types[{idx}] has out-of-bounds TypeId {}", ty.0),
                )
                .with_expr(ExprId(idx as u32)),
            );
        }
    }
    for (idx, &ty) in res.binding_types.iter().enumerate() {
        if !type_id_valid(res, ty) {
            violations.push(
                ProofViolation::new(
                    ProofViolationKind::InvalidTypeId,
                    format!("binding_types[{idx}] has out-of-bounds TypeId {}", ty.0),
                )
                .with_binding(BindingId(idx as u32)),
            );
        }
    }
    for (idx, &ty) in res.binding_init_types.iter().enumerate() {
        if !type_id_valid(res, ty) {
            violations.push(
                ProofViolation::new(
                    ProofViolationKind::InvalidTypeId,
                    format!(
                        "binding_init_types[{idx}] has out-of-bounds TypeId {}",
                        ty.0
                    ),
                )
                .with_binding(BindingId(idx as u32)),
            );
        }
    }

    let Some(cert) = res.proof_cert.as_ref() else {
        violations.push(ProofViolation::new(
            ProofViolationKind::MissingCertificate,
            "unit inference result is missing proof_cert",
        ));
        return violations;
    };

    if !violations.is_empty() {
        return violations;
    }

    env_check::check_bindings(hir, res, cert, &mut violations);
    env_check::check_loops(res, cert, &mut violations);
    env_check::check_captures(res, cert, &mut violations);
    env_check::check_try_catch(res, cert, &mut violations);
    expr_check::check_expressions(hir, res, mode, &mut violations);
    summary_check::check_summaries(res, cert, &mut violations);

    if mode == ProofMode::Certified {
        summary_check::check_certified_escape_hatches(res, cert, &mut violations);
    }

    violations
}
