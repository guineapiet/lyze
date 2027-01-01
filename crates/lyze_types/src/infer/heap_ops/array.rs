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

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_infer_map_set(
        &mut self,
        callee: ExprId,
        receiver: ExprId,
        alloc: Option<crate::heap::AllocId>,
        key_ty: crate::ty::TypeId,
        val_ty: crate::ty::TypeId,
        args: &[lyze_hir::CallArg],
        env: &mut FlowEnv,
    ) -> crate::ty::TypeId {
        use crate::ty::{Ty, TypeStore};
        let key_is_ph = self.store.is_gradual(key_ty)
            || matches!(self.store.get(key_ty), Ty::Never | Ty::Unknown);
        let val_is_ph = self.store.is_gradual(val_ty)
            || matches!(self.store.get(val_ty), Ty::Never | Ty::Unknown);
        let map_binding = match self.hir.exprs[receiver.0 as usize] {
            Expr::Ident { ref_id } => {
                self.hir.references[ref_id.0 as usize]
                    .resolved
                    .filter(|&b| {
                        !self.annotated_var_types.contains_key(&b)
                            && !matches!(
                                self.hir.bindings[b.0 as usize].kind,
                                lyze_hir::BindingKind::Param
                            )
                            && !self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some())
                    })
            }
            _ => None,
        };
        let key_ctx = (map_binding.is_none() && !key_is_ph).then_some(key_ty);
        let set_key_ty = self.infer_expr(args[0].expr_id(), env, key_ctx);
        let widened_key = self.store.widen_union_literals(set_key_ty);
        let mut cur_k = key_ty;
        let mut cur_v = val_ty;
        let mut evolved_any = false;
        if let Some(b) = map_binding
            && key_is_ph
            && !self.options.strict
            && !self.store.is_gradual(widened_key)
            && !matches!(self.store.get(widened_key), Ty::Unknown | Ty::Never)
        {
            cur_k = widened_key;
            let evolved = self.store.intern(Ty::Map(cur_k, cur_v));
            self.define_binding_both(env, b, evolved);
            evolved_any = true;
        }
        if let Some(b) = map_binding
            && val_is_ph
            && let Some(a) = alloc
            && matches!(env.heap.get(a), Some(HeapFact::Collection(cf)) if cf.inferred_val.is_none())
        {
            let prev_sup = self.suppress_diagnostics;
            self.suppress_diagnostics = true;
            self.unpopulated_map_probe_allocs.insert(a);
            let mut probe_env = env.clone();
            let probe_val_ty = self.infer_expr(args[1].expr_id(), &mut probe_env, None);
            self.unpopulated_map_probe_allocs.remove(&a);
            self.suppress_diagnostics = prev_sup;
            let widened_probe = self.store.widen_union_literals(probe_val_ty);
            if !self.store.is_gradual(widened_probe)
                && !matches!(
                    self.store.get(widened_probe),
                    Ty::Unknown | Ty::Never | Ty::Undefined
                )
            {
                cur_v = widened_probe;
                if let Some(HeapFact::Collection(cf)) = env.heap_mut().get_mut(a) {
                    cf.record_val_ty(cur_v, &mut self.store);
                }
                let evolved = self.store.intern(Ty::Map(cur_k, cur_v));
                self.define_binding_both(env, b, evolved);
                evolved_any = true;
            }
        }
        let val_ctx = (map_binding.is_none() && !val_is_ph).then_some(cur_v);
        let set_val_ty = self.infer_expr(args[1].expr_id(), env, val_ctx);
        let widened_val = if !self.options.strict
            && matches!(self.store.get(set_val_ty), Ty::Array(e) if *e == TypeStore::NEVER)
        {
            self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
        } else {
            self.store.widen_union_literals(set_val_ty)
        };
        if let Some(a) = alloc {
            let kw = self.key_witness_from_expr(args[0].expr_id(), env);
            if let Some(HeapFact::Collection(cf)) = env.heap_mut().get_mut(a) {
                if let Some(kw) = kw {
                    cf.add_key(kw);
                }
                cf.record_val_ty(widened_val, &mut self.store);
            }
            env.heap_mut().bump_rev(a);
            self.heap_mut_log
                .push(super::super::lifecycle::HeapMutLogEntry { alloc: a });
        }
        if let Some(b) = map_binding {
            if (self.store.is_gradual(cur_v)
                || matches!(self.store.get(cur_v), Ty::Never | Ty::Unknown))
                && !self.store.is_gradual(widened_val)
                && !matches!(self.store.get(widened_val), Ty::Unknown | Ty::Never)
            {
                cur_v = widened_val;
                let evolved = self.store.intern(Ty::Map(cur_k, cur_v));
                self.define_binding_both(env, b, evolved);
                evolved_any = true;
            } else if !self.store.is_gradual(cur_v)
                && !matches!(self.store.get(cur_v), Ty::Never | Ty::Unknown)
                && !self.store.is_gradual(widened_val)
                && !matches!(self.store.get(widened_val), Ty::Unknown | Ty::Never)
                && !self.store.is_assignable(widened_val, cur_v)
            {
                cur_v = self.store.union([cur_v, widened_val]);
                let evolved = self.store.intern(Ty::Map(cur_k, cur_v));
                self.define_binding_both(env, b, evolved);
                evolved_any = true;
            }
            if !key_is_ph
                && !self.store.is_gradual(widened_key)
                && !matches!(self.store.get(widened_key), Ty::Unknown | Ty::Never)
                && !self.store.is_assignable(widened_key, cur_k)
            {
                cur_k = self.store.union([cur_k, widened_key]);
                let evolved = self.store.intern(Ty::Map(cur_k, cur_v));
                self.define_binding_both(env, b, evolved);
                evolved_any = true;
            }
        } else {
            if !key_is_ph && !self.store.is_assignable(set_key_ty, cur_k) {
                let actual_fmt = self.store.display_concise(set_key_ty);
                let expected_fmt = self.store.display_concise(cur_k);
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    args[0].expr_id(),
                    format!(
                        "Argument of type `{actual_fmt}` is not assignable to parameter `key` of type `{expected_fmt}`"
                    ),
                    None,
                );
            }
            if !val_is_ph && !self.store.is_assignable(set_val_ty, cur_v) {
                let actual_fmt = self.store.display_concise(set_val_ty);
                let expected_fmt = self.store.display_concise(cur_v);
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    args[1].expr_id(),
                    format!(
                        "Argument of type `{actual_fmt}` is not assignable to parameter `value` of type `{expected_fmt}`"
                    ),
                    None,
                );
            }
        }
        if evolved_any {
            let evolved = self.store.intern(Ty::Map(cur_k, cur_v));
            self.record_expr(receiver, evolved);
            if let Some(set_fn) =
                crate::builtins::lookup_member_on_type(&mut self.store, evolved, "set")
            {
                self.record_expr(callee, set_fn);
            }
            return evolved;
        }
        self.store.intern(Ty::Map(cur_k, cur_v))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_infer_map_get_or_insert_computed(
        &mut self,
        callee: ExprId,
        receiver: ExprId,
        alloc: Option<crate::heap::AllocId>,
        key_ty: TypeId,
        val_ty: TypeId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
        let k_ty = self.infer_expr(args[0], env, None);
        let ctx_sig = crate::ty::FnSig::simple(
            vec![crate::ty::ParamTy {
                name: "key".into(),
                ty: k_ty,
                optional: false,
            }],
            None,
            val_ty,
        );
        let cb_ty = if let Expr::Function(func) = self.hir.exprs[args[1].0 as usize].clone() {
            let ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
            self.record_expr(args[1], ty)
        } else {
            let ctx_cb = self.store.function(ctx_sig);
            self.infer_expr(args[1], env, Some(ctx_cb))
        };
        let cb_ret = match self.store.get(cb_ty) {
            Ty::Callable(c) => c.call_sigs.first().map(|s| s.ret).unwrap_or(val_ty),
            _ => val_ty,
        };
        let k_is_ph = self.store.is_gradual(key_ty)
            || matches!(self.store.get(key_ty), Ty::Never | Ty::Unknown);
        let v_is_ph = self.store.is_gradual(val_ty)
            || matches!(self.store.get(val_ty), Ty::Never | Ty::Unknown);
        let wk = self.store.widen_union_literals(k_ty);
        let next_k = if k_is_ph {
            wk
        } else {
            self.store.union([key_ty, wk])
        };
        let wv = self.store.widen_union_literals(cb_ret);
        let next_v = if v_is_ph {
            wv
        } else {
            self.store.union([val_ty, wv])
        };
        let evolved = self.store.intern(Ty::Map(next_k, next_v));
        if let Some(a) = alloc {
            if let Some(HeapFact::Collection(cf)) = env.heap_mut().get_mut(a) {
                cf.record_val_ty(next_v, &mut self.store);
            }
            env.heap_mut().bump_rev(a);
            self.heap_mut_log
                .push(super::super::lifecycle::HeapMutLogEntry { alloc: a });
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && !self.annotated_var_types.contains_key(&b)
            && !matches!(
                self.hir.bindings[b.0 as usize].kind,
                lyze_hir::BindingKind::Param
            )
            && !self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some())
        {
            self.define_binding_both(env, b, evolved);
            self.record_expr(receiver, evolved);
        }
        if let Some(mty) =
            crate::builtins::lookup_member_on_type(&mut self.store, evolved, "getOrInsertComputed")
        {
            self.record_expr(callee, mty);
        }
        next_v
    }
}
