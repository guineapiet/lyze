use lyze_hir::{BinaryOp, BindingId, Expr, ExprId};

use crate::heap::{ArrayFact, HeapFact, ReduceThrow, TupleCorrelation};
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::summary::CallThrowInfo;
use crate::ty::{Ty, TypeId};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn is_array_index_proven_in_bounds(
        &self,
        obj_expr: ExprId,
        idx_expr: ExprId,
        idx_ty: TypeId,
        pre_update: Option<(BindingId, u32)>,
        env: &FlowEnv,
    ) -> bool {
        let idx_nd = self.store.as_num_domain(idx_ty);
        let non_neg_int = idx_nd.as_ref().is_some_and(|nd| {
            nd.is_int
                && nd.nan == crate::domain::NanState::Absent
                && nd.min_bound().is_some_and(|b| match b.val {
                    crate::domain::BoundVal::Finite(bits) => f64::from_bits(bits) >= 0.0,
                    _ => false,
                })
        });
        let idx_var_and_rev = pre_update.or_else(|| {
            if let Expr::Ident { ref_id } = self.hir.exprs[idx_expr.0 as usize]
                && let Some(idx_b) = self.hir.references[ref_id.0 as usize].resolved
            {
                Some((idx_b, env.get_rev(idx_b)))
            } else {
                None
            }
        });

        let obj_alloc = self.expr_alloc_id(obj_expr, env);
        if let Some(alloc) = obj_alloc
            && let Some(HeapFact::Array(arr_fact)) = env.heap.get(alloc)
        {
            if let Some(nd) = &idx_nd
                && arr_fact.is_index_in_bounds(nd)
            {
                return true;
            }
            if arr_fact.dense
                && non_neg_int
                && let Some((idx_b, check_rev)) = idx_var_and_rev
                && env.heap.has_valid_upper_bound(idx_b, check_rev, alloc)
            {
                return true;
            }
        }

        if let Some(obj_path) = self.extract_access_path(obj_expr) {
            if non_neg_int
                && let Some(nd) = &idx_nd
                && let Some(crate::domain::BoundVal::Finite(max_bits)) =
                    nd.max_bound().map(|b| b.val)
                && let Some(len_path) = obj_path.extend("length".into())
                && let Some(len_ty) = env.get_path(&len_path)
                && let Some(len_nd) = self.store.as_num_domain(len_ty)
                && len_nd.nan == crate::domain::NanState::Absent
                && let Some(crate::domain::BoundVal::Finite(min_len_bits)) =
                    len_nd.min_bound().map(|b| b.val)
            {
                let min_len = f64::from_bits(min_len_bits);
                let max_idx = f64::from_bits(max_bits);
                if min_len >= 1.0 && max_idx < min_len {
                    return true;
                }
            }
            let allow_path_bound = match obj_alloc.and_then(|a| env.heap.get(a)) {
                None => true,
                Some(HeapFact::Array(af)) => {
                    !self.options.certified
                        && !af.dense
                        && af.min_len().unwrap_or(0.0) == 0.0
                        && af.max_len().is_none()
                }
                Some(_) => !self.options.certified,
            };
            if allow_path_bound
                && non_neg_int
                && let Some((idx_b, check_rev)) = idx_var_and_rev
                && (env.has_valid_path_upper_bound(idx_b, check_rev, &obj_path)
                    || env.len_equiv.iter().any(|(a, b)| {
                        (a == &obj_path && env.has_valid_path_upper_bound(idx_b, check_rev, b))
                            || (b == &obj_path
                                && env.has_valid_path_upper_bound(idx_b, check_rev, a))
                    }))
            {
                return true;
            }
        }
        false
    }

    pub(in crate::infer) fn record_upper_bound_from_condition(
        &self,
        expr_id: ExprId,
        truthy: bool,
        env: &mut FlowEnv,
    ) {
        let Expr::Binary { op, left, right } = self.hir.exprs[expr_id.0 as usize] else {
            return;
        };
        let is_lt_len = (op == BinaryOp::Lt && truthy) || (op == BinaryOp::Gte && !truthy);
        if !is_lt_len {
            return;
        }
        let Expr::Ident { ref_id: idx_ref } = self.hir.exprs[left.0 as usize] else {
            return;
        };
        let Some(idx_b) = self.hir.references[idx_ref.0 as usize].resolved else {
            return;
        };
        let Expr::Member { object, prop, .. } = &self.hir.exprs[right.0 as usize] else {
            return;
        };
        if &**prop != "length" {
            return;
        }
        if let Some(arr_alloc) = self.expr_alloc_id(*object, env) {
            let rev = env.get_rev(idx_b);
            env.heap_mut().record_upper_bound(idx_b, rev, arr_alloc);
        }
        if let Some(arr_path) = self.extract_access_path(*object) {
            env.record_path_upper_bound(idx_b, arr_path);
        }
    }

    pub(in crate::infer) fn extract_const_len_eq(
        &self,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Option<(crate::infer::flow::AccessPath, f64)> {
        let Expr::Member { object, prop, .. } = &self.hir.exprs[lhs.0 as usize] else {
            return None;
        };
        if prop.as_ref() != "length" {
            return None;
        }
        let Expr::Number(bits) = self.hir.exprs[rhs.0 as usize] else {
            return None;
        };
        let n = f64::from_bits(bits);
        if !(n.is_finite() && n >= 0.0 && n.fract() == 0.0 && n <= 64.0) {
            return None;
        }
        let arr_path = self.extract_access_path(*object)?;
        let len_path = arr_path.extend("length".into())?;
        Some((len_path, n))
    }

    pub(in crate::infer) fn apply_tuple_correlation_narrowing(
        &mut self,
        narrowed_b: BindingId,
        narrowed_ty: TypeId,
        env: &mut FlowEnv,
    ) {
        let bind_rev_snap = env.bind_rev.clone();
        let mut updates: Vec<(BindingId, TypeId)> = Vec::new();
        for corr in &mut env.heap_mut().tuple_corrs {
            let Some(col) = corr.bindings.iter().position(|&b| b == narrowed_b) else {
                continue;
            };
            let stamps_fresh = corr
                .bindings
                .iter()
                .zip(corr.rev_stamps.iter())
                .all(|(&b, &rev)| bind_rev_snap.get(b.0 as usize).copied().unwrap_or(0) == rev);
            if !stamps_fresh {
                continue;
            }
            corr.rows.retain(|row| {
                row.get(col)
                    .is_some_and(|&cell| !self.store.is_disjoint(cell, narrowed_ty))
            });
            if corr.rows.is_empty() {
                continue;
            }
            for (i, &b) in corr.bindings.iter().enumerate() {
                if b == narrowed_b {
                    continue;
                }
                let col_tys: Vec<TypeId> =
                    corr.rows.iter().filter_map(|r| r.get(i).copied()).collect();
                if !col_tys.is_empty() {
                    updates.push((b, self.store.union(col_tys)));
                }
            }
        }
        for (b, ty) in updates {
            env.narrow_binding(b, ty);
        }
    }

    pub(in crate::infer) fn capture_tuple_correlation(
        &mut self,
        rhs_ty: TypeId,
        elements: &[(Option<lyze_hir::Pattern>, Option<ExprId>)],
        env: &mut FlowEnv,
    ) {
        if elements.len() > 3 || elements.is_empty() {
            return;
        }
        let Ty::Union(members) = self.store.get(rhs_ty).clone() else {
            return;
        };
        if members.len() > 4 || members.len() < 2 {
            return;
        }
        let mut rows: Vec<Vec<TypeId>> = Vec::new();
        for m in members {
            let Ty::Tuple(items) = self.store.get(m).clone() else {
                return;
            };
            rows.push(items);
        }
        let mut bindings = Vec::new();
        let mut rev_stamps = Vec::new();
        for (pat_opt, def_opt) in elements {
            if def_opt.is_some() {
                return;
            }
            let Some(lyze_hir::Pattern::Ident(b)) = pat_opt else {
                return;
            };
            bindings.push(*b);
            rev_stamps.push(env.get_rev(*b));
        }
        env.heap_mut().tuple_corrs.push(TupleCorrelation {
            bindings,
            rev_stamps,
            rows,
        });
    }
    pub(in crate::infer) fn check_reduce_no_init(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        args: &[ExprId],
        env: &FlowEnv,
    ) {
        if args.len() >= 2 {
            return;
        }
        let inline_fact = if let Some((pid, HeapFact::Array(af))) = &self.pending_expr_fact
            && *pid == receiver
        {
            Some(af.clone())
        } else if let Expr::Array(items) = &self.hir.exprs[receiver.0 as usize] {
            if items
                .iter()
                .all(|i| matches!(i, lyze_hir::ArrayItem::Expr(_)))
            {
                Some(ArrayFact::literal(items.len()))
            } else {
                None
            }
        } else {
            None
        };
        let arr_fact = if let Some(alloc) = self.expr_alloc_id(receiver, env) {
            match env.heap.get(alloc) {
                Some(HeapFact::Array(af)) => af,
                _ => return,
            }
        } else if let Some(af) = &inline_fact {
            af
        } else {
            return;
        };
        match arr_fact.reduce_no_init_throw() {
            ReduceThrow::Always(err) => {
                self.record_thrown_error_names(&[&*err]);
                self.call_throws
                    .insert(expr_id, CallThrowInfo::Always(vec![err.clone()]));
                if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                    self.emit(
                        TypeDiagCode::AlwaysThrows,
                        expr_id,
                        format!("Calling `.reduce()` without an initial value on an empty array always throws {err}"),
                        Some("Provide an initial value or guard with `arr.length > 0`".to_string()),
                    );
                }
            }
            ReduceThrow::Never => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            ReduceThrow::FnOnly => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            ReduceThrow::May(err) => {
                self.call_throws
                    .insert(expr_id, CallThrowInfo::May(vec![err.clone()]));
                if self.should_emit_may_throw() {
                    self.emit(
                        TypeDiagCode::MayThrow,
                        expr_id,
                        format!("Call may throw `{err}`"),
                        Some(
                            "Guard the arguments before calling or wrap in `try { ... } catch`"
                                .to_string(),
                        ),
                    );
                }
            }
        }
    }
}
