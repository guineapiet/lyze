use lyze_hir::{BinaryOp, BindingId, Expr, ExprId, LogicalOp, UnaryOp};

use crate::summary::{ExportedFnSummary, GuardAtom, SymNode};
use crate::ty::{TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn allowed_early_return_param(&self) -> Option<Option<BindingId>> {
        if self.suppress_diagnostics || self.cond_eval_depth != 0 || self.in_try_catch_depth != 0 {
            return None;
        }
        let ret_len = self.return_stack.last()?.len();
        if ret_len == 0 {
            return Some(None);
        }
        let (param_b, _, expected_len) = self.param_demand_stack.last()?.nullish_early_return?;
        (ret_len == expected_len).then_some(Some(param_b))
    }

    pub(in crate::infer) fn note_if_nullish_early_return(
        &mut self,
        test: ExprId,
        pre_ret_len: usize,
        env: &FlowEnv,
    ) {
        let cur_ret_len = self.return_stack.last().map_or(0, Vec::len);
        if cur_ret_len <= pre_ret_len {
            return;
        }
        let extracted = self.extract_nullish_guard_param(test);
        let Some(frame) = self.param_demand_stack.last_mut() else {
            return;
        };
        let Some((param_b, nullish_ty)) = extracted else {
            frame.nullish_early_return = None;
            return;
        };
        let valid_entry = frame
            .entries
            .iter()
            .any(|e| e.binding == param_b && !e.is_rest && env.get_rev(param_b) == e.initial_rev);
        if !valid_entry {
            frame.nullish_early_return = None;
            return;
        }
        if pre_ret_len == 0 {
            frame.nullish_early_return = Some((param_b, nullish_ty, cur_ret_len));
        } else if let Some((prev_b, prev_ty, expected_len)) = frame.nullish_early_return
            && prev_b == param_b
            && expected_len == pre_ret_len
        {
            let combined = self.store.union([prev_ty, nullish_ty]);
            if let Some(frame_mut) = self.param_demand_stack.last_mut() {
                frame_mut.nullish_early_return = Some((param_b, combined, cur_ret_len));
            }
        } else {
            frame.nullish_early_return = None;
        }
    }

    fn extract_nullish_guard_param(&mut self, expr_id: ExprId) -> Option<(BindingId, TypeId)> {
        match self.hir.exprs[expr_id.0 as usize].clone() {
            Expr::Binary { op, left, right } => {
                if let Some((b, ty)) = self.match_nullish_bin(op, left, right) {
                    return Some((b, ty));
                }
                self.match_nullish_bin(op, right, left)
            }
            Expr::Logical {
                op: LogicalOp::Or,
                left,
                right,
            } => {
                let (lb, lty) = self.extract_nullish_guard_param(left)?;
                let (rb, rty) = self.extract_nullish_guard_param(right)?;
                (lb == rb).then(|| (lb, self.store.union([lty, rty])))
            }
            _ => None,
        }
    }

    fn match_nullish_bin(
        &mut self,
        op: BinaryOp,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Option<(BindingId, TypeId)> {
        match (
            op,
            &self.hir.exprs[lhs.0 as usize],
            &self.hir.exprs[rhs.0 as usize],
        ) {
            (BinaryOp::StrictEq, Expr::Ident { ref_id }, Expr::Undefined) => {
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                Some((b, TypeStore::UNDEFINED))
            }
            (BinaryOp::StrictEq, Expr::Ident { ref_id }, Expr::Null) => {
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                Some((b, TypeStore::NULL))
            }
            (BinaryOp::Eq, Expr::Ident { ref_id }, Expr::Null | Expr::Undefined) => {
                let b = self.hir.references[ref_id.0 as usize].resolved?;
                let both = self.store.union([TypeStore::NULL, TypeStore::UNDEFINED]);
                Some((b, both))
            }
            (
                BinaryOp::StrictEq | BinaryOp::Eq,
                Expr::Unary {
                    op: UnaryOp::Typeof,
                    arg,
                },
                Expr::Str(s),
            ) if s.as_ref() == "undefined" => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[arg.0 as usize] {
                    let b = self.hir.references[ref_id.0 as usize].resolved?;
                    Some((b, TypeStore::UNDEFINED))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(in crate::infer) fn extract_guard_base_param_ty(
        &mut self,
        summary: &ExportedFnSummary,
        param_idx: usize,
    ) -> Option<TypeId> {
        if summary.post_guard.0 < 2 {
            return None;
        }
        let mut result: Option<TypeId> = None;
        for (atom, negated) in summary.bdd.extract_signed_conjuncts(summary.post_guard) {
            let Some(SymNode::Param(pidx)) = summary.nodes.get(atom.primary_sym().0 as usize)
            else {
                continue;
            };
            if *pidx as usize != param_idx {
                continue;
            }
            let ty = match atom {
                GuardAtom::TypeOf { tag, .. } if !negated => match tag.as_ref() {
                    "string" => Some(TypeStore::STRING),
                    "number" => Some(TypeStore::NUMBER),
                    "boolean" => Some(TypeStore::BOOLEAN),
                    "bigint" => Some(TypeStore::BIGINT),
                    "symbol" => Some(TypeStore::SYMBOL),
                    "undefined" => Some(TypeStore::UNDEFINED),
                    "function" => Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                        &mut self.store,
                        "Function",
                    )),
                    _ => None,
                },
                GuardAtom::InNumDomain { .. } if !negated => Some(TypeStore::NUMBER),
                GuardAtom::InStrDomain { .. } | GuardAtom::InStringSet { .. } if !negated => {
                    Some(TypeStore::STRING)
                }
                GuardAtom::InBigIntDomain { .. } if !negated => Some(TypeStore::BIGINT),
                GuardAtom::InstanceOf { nominal_name, .. } if !negated => {
                    if nominal_name.as_ref() == "Array" {
                        Some(self.store.array(TypeStore::DYNAMIC_UNRESOLVED))
                    } else {
                        self.store
                            .module_nominal_instance_by_name(&nominal_name)
                            .or_else(|| {
                                self.store
                                    .stdlib_nominal_by_name(&nominal_name)
                                    .and_then(|n| self.store.nominal_instance_ty(n))
                            })
                    }
                }
                _ => None,
            };
            if let Some(t) = ty {
                result = Some(match result {
                    None => t,
                    Some(prev) => {
                        let m = self.store.meet(prev, t);
                        if m == TypeStore::NEVER { prev } else { m }
                    }
                });
            }
        }
        result
    }
}
