use std::collections::BTreeMap;

use lyze_hir::{BindingId, ExprId};
use serde::Serialize;

use crate::infer::UnitInferenceResult;
use crate::ty::{DynamicReason, Ty};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FlowEventKind {
    Declare { kind: &'static str },
    Assign,
    SetupPromote { from_fn: Box<str> },
    Narrow { condition: Box<str> },
    Invalidate { reason: Box<str> },
    CallSummary { summary: Box<str> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowEvent {
    pub binding: Option<BindingId>,
    pub binding_name: Option<Box<str>>,
    pub expr: Option<ExprId>,
    pub kind: FlowEventKind,
    pub ty: Box<str>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize)]
pub struct EpistemicStats {
    pub total_exprs: u64,
    pub concrete: u64,
    pub tainted: u64,
    pub unknown: u64,
    pub any: u64,
    pub error: u64,
    pub never: u64,
    pub dynamic_total: u64,
    pub dynamic_by_reason: Vec<(Box<str>, u64)>,
    pub proof_units: u64,
    pub proof_obligations: u64,
    pub proof_violations: u64,
}

pub fn dynamic_reason_name(reason: DynamicReason) -> &'static str {
    match reason {
        DynamicReason::UnannotatedParam => "UnannotatedParam",
        DynamicReason::UnsupportedDts => "UnsupportedDts",
        DynamicReason::ExternalUrl => "ExternalUrl",
        DynamicReason::OpenProperty => "OpenProperty",
        DynamicReason::Unresolved => "Unresolved",
    }
}

impl EpistemicStats {
    pub fn compute(result: &UnitInferenceResult) -> Self {
        let mut stats = Self::default();
        let mut by_reason: BTreeMap<&'static str, u64> = BTreeMap::new();

        for &ty_id in &result.expr_types {
            stats.total_exprs += 1;
            match result.store.get(ty_id) {
                Ty::Unknown => stats.unknown += 1,
                Ty::Any => stats.any += 1,
                Ty::Error => stats.error += 1,
                Ty::Never => stats.never += 1,
                Ty::Dynamic(reason) => {
                    stats.dynamic_total += 1;
                    *by_reason.entry(dynamic_reason_name(*reason)).or_insert(0) += 1;
                }
                _ => {
                    if result.store.contains_epistemic_taint(ty_id) {
                        stats.tainted += 1;
                    } else {
                        stats.concrete += 1;
                    }
                }
            }
        }

        stats.dynamic_by_reason = by_reason
            .into_iter()
            .map(|(k, v)| (Box::from(k), v))
            .collect();
        stats
    }

    pub fn merge(&mut self, other: &EpistemicStats) {
        self.total_exprs += other.total_exprs;
        self.concrete += other.concrete;
        self.tainted += other.tainted;
        self.unknown += other.unknown;
        self.any += other.any;
        self.error += other.error;
        self.never += other.never;
        self.dynamic_total += other.dynamic_total;
        self.proof_units += other.proof_units;
        self.proof_obligations += other.proof_obligations;
        self.proof_violations += other.proof_violations;

        if !other.dynamic_by_reason.is_empty() {
            let mut by_reason: BTreeMap<Box<str>, u64> =
                self.dynamic_by_reason.iter().cloned().collect();
            for (k, v) in &other.dynamic_by_reason {
                *by_reason.entry(k.clone()).or_insert(0) += v;
            }
            self.dynamic_by_reason = by_reason.into_iter().collect();
        }
    }
}
