use std::collections::{HashMap, HashSet};

use lyze_hir::{BindingId, FunctionData};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};
use crate::ty::TypeStore;

use super::deps::{FnDeps, collect_fn_deps, topo_sort_indices};
use super::{DeferredClosure, LifecycleFrame};

pub(crate) use super::deps::sort_class_methods;

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn drain_lifecycle_frame(&mut self, mut env: Option<&mut FlowEnv>) {
        let Some(frame) = self.lifecycle_frames.pop() else {
            return;
        };

        let unchecked: Vec<(BindingId, FunctionData)> = frame
            .fn_order
            .iter()
            .filter(|b| !frame.checked_fns.contains(b))
            .filter_map(|&b| frame.fn_decls.get(&b).cloned().map(|f| (b, f)))
            .collect();

        let saved_checked_fns = frame.checked_fns.clone();
        let mut deferred_fn_decls: Vec<BindingId> = Vec::new();
        let (mut all_checked_fns, all_fn_writes): (
            HashSet<BindingId>,
            HashMap<BindingId, HashMap<BindingId, crate::ty::TypeId>>,
        ) = if !unchecked.is_empty()
            && let Some(env_ref) = env.as_deref_mut()
        {
            let deferred_writes: HashSet<BindingId> = frame
                .deferred
                .iter()
                .flat_map(|dc| collect_fn_deps(self.hir, &dc.func).writes)
                .filter(|b| self.is_uninit_placeholder(*b))
                .collect();
            let n = unchecked.len();
            let deps: Vec<FnDeps> = unchecked
                .iter()
                .map(|(_, f)| collect_fn_deps(self.hir, f))
                .collect();
            let fn_decl_writes: HashSet<BindingId> =
                deps.iter().flat_map(|d| d.writes.iter().copied()).collect();
            let b_to_idx: HashMap<BindingId, usize> = unchecked
                .iter()
                .enumerate()
                .map(|(i, (b, _))| (*b, i))
                .collect();
            let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
            for i in 0..n {
                for &c in &deps[i].calls {
                    if let Some(&t) = b_to_idx.get(&c)
                        && t != i
                    {
                        edges[i].push(t);
                    }
                }
                for &r in &deps[i].reads {
                    let is_nullable_const_obj = !self.options.strict
                        && matches!(
                            self.hir.bindings[r.0 as usize].kind,
                            lyze_hir::BindingKind::Const
                        )
                        && (r.0 as usize) < env_ref.bindings.len()
                        && matches!(
                            self.store.get(env_ref.bindings[r.0 as usize]),
                            crate::ty::Ty::Object(o)
                                if o.nominal.is_none()
                                    && o.properties.iter().any(|p| matches!(
                                        self.store.get(p.ty),
                                        crate::ty::Ty::Null | crate::ty::Ty::Undefined
                                    ))
                        );
                    if self.is_uninit_placeholder(r) || is_nullable_const_obj {
                        for (j, dj) in deps.iter().enumerate() {
                            if j != i && dj.writes.contains(&r) {
                                edges[i].push(j);
                            }
                        }
                    }
                }
                edges[i].sort_unstable();
                edges[i].dedup();
            }
            let order = topo_sort_indices(n, &edges);

            let saved_frame = LifecycleFrame {
                fn_decls: frame.fn_decls.clone(),
                fn_order: frame.fn_order.clone(),
                checked_fns: frame.checked_fns.clone(),
                fn_writes: frame.fn_writes.clone(),
                deferred: Vec::new(),
                pending_var_fns: HashMap::new(),
                drained_deferred: HashSet::new(),
                pre_init_captured: frame.pre_init_captured.clone(),
                is_module_root: frame.is_module_root,
            };
            self.lifecycle_frames.push(saved_frame);
            for idx in order {
                let (b, _) = &unchecked[idx];
                let awaits_deferred = deps[idx]
                    .reads
                    .iter()
                    .any(|r| deferred_writes.contains(r) && !fn_decl_writes.contains(r));
                if awaits_deferred {
                    deferred_fn_decls.push(*b);
                    continue;
                }
                self.infer_frame_fn_decl(*b, env_ref, false);
                if !self.options.strict {
                    let func = &unchecked[idx].1;
                    let mut visited = HashSet::new();
                    visited.insert(*b);
                    let writes = self.compute_fn_definite_outer_writes(func, 0, &mut visited);
                    if let Some(cur_frame) = self.lifecycle_frames.last_mut() {
                        cur_frame.fn_writes.insert(*b, writes.clone());
                    }
                    self.promote_outer_placeholders_from_writes(
                        writes,
                        env_ref,
                        Some(self.hir.bindings[b.0 as usize].name.clone()),
                    );
                }
            }
            self.lifecycle_frames
                .pop()
                .map(|f| (f.checked_fns, f.fn_writes))
                .unwrap_or_default()
        } else {
            (saved_checked_fns, frame.fn_writes.clone())
        };

        if let Some(env_ref) = env.as_deref_mut() {
            for (&b2, &full_ty) in &self.inferred_fn_tys {
                if (b2.0 as usize) < env_ref.bindings.len()
                    && env_ref.bindings[b2.0 as usize] != full_ty
                {
                    env_ref.set_binding(b2, full_ty);
                }
            }
            for &b in &all_checked_fns {
                if let Some(Some(sum)) = self.fn_summaries.get(&b).cloned() {
                    let cur = env_ref.get_binding(b);
                    if let crate::ty::Ty::Callable(mut c) = self.store.get(cur).clone()
                        && let Some(sig) = c.call_sigs.first_mut()
                        && sig.summary.is_none()
                    {
                        sig.summary = Some(sum);
                        let updated = self.store.callable(c);
                        env_ref.set_binding(b, updated);
                    }
                }
            }
        }

        if frame.deferred.is_empty() && deferred_fn_decls.is_empty() {
            if let Some(env_ref) = env {
                self.specialize_closed_local_fns_on_drain(&frame, &mut all_checked_fns, env_ref);
            }
            return;
        }
        let saved_suppress = self.suppress_diagnostics;
        self.suppress_diagnostics = false;
        let drain_frame = LifecycleFrame {
            fn_decls: frame.fn_decls.clone(),
            fn_order: frame.fn_order.clone(),
            checked_fns: all_checked_fns.clone(),
            fn_writes: all_fn_writes.clone(),
            deferred: Vec::new(),
            pending_var_fns: HashMap::new(),
            drained_deferred: HashSet::new(),
            pre_init_captured: frame.pre_init_captured.clone(),
            is_module_root: frame.is_module_root,
        };
        self.lifecycle_frames.push(drain_frame);
        let deferred_order = self.order_deferred_closures(&frame.deferred, &frame.fn_decls);
        for idx in deferred_order {
            if frame.drained_deferred.contains(&idx) {
                continue;
            }
            let dc = &frame.deferred[idx];
            self.drain_one_deferred_closure(dc, &all_checked_fns);
        }
        let (mut all_checked_fns, all_fn_writes) = if let Some(f) = self.lifecycle_frames.pop() {
            (f.checked_fns, f.fn_writes)
        } else {
            (all_checked_fns, all_fn_writes)
        };
        if !deferred_fn_decls.is_empty()
            && let Some(env_ref) = env.as_deref_mut()
        {
            for &b in &self.promoted_bindings {
                if (b.0 as usize) < env_ref.bindings.len()
                    && let Some(&promoted_ty) = self.base_binding_types.get(b.0 as usize)
                    && promoted_ty != TypeStore::UNKNOWN
                    && !self.store.is_nullable(promoted_ty)
                    && self.store.is_nullable(env_ref.bindings[b.0 as usize])
                {
                    env_ref.set_binding(b, promoted_ty);
                }
            }
            let saved_frame = LifecycleFrame {
                fn_decls: frame.fn_decls.clone(),
                fn_order: frame.fn_order.clone(),
                checked_fns: all_checked_fns.clone(),
                fn_writes: all_fn_writes,
                deferred: Vec::new(),
                pending_var_fns: HashMap::new(),
                drained_deferred: HashSet::new(),
                pre_init_captured: frame.pre_init_captured.clone(),
                is_module_root: frame.is_module_root,
            };
            self.lifecycle_frames.push(saved_frame);
            for b in deferred_fn_decls {
                if all_checked_fns.contains(&b) {
                    continue;
                }
                self.infer_frame_fn_decl(b, env_ref, false);
            }
            if let Some(f) = self.lifecycle_frames.pop() {
                all_checked_fns.extend(f.checked_fns);
            }
        }
        if let Some(env_ref) = env {
            self.specialize_closed_local_fns_on_drain(&frame, &mut all_checked_fns, env_ref);
        }
        self.suppress_diagnostics = saved_suppress;
    }

    fn order_deferred_closures(
        &self,
        deferred: &[DeferredClosure],
        fn_decls: &HashMap<BindingId, FunctionData>,
    ) -> Vec<usize> {
        let n = deferred.len();
        if n <= 1 {
            return (0..n).collect();
        }
        let mut deps: Vec<FnDeps> = deferred
            .iter()
            .map(|dc| collect_fn_deps(self.hir, &dc.func))
            .collect();
        for d in &mut deps {
            let mut frontier: Vec<BindingId> = d.calls.iter().copied().collect();
            let mut seen: HashSet<BindingId> = frontier.iter().copied().collect();
            let mut depth = 0u8;
            while !frontier.is_empty() && depth < 3 {
                let mut next = Vec::new();
                for cb in frontier {
                    if let Some(f) = fn_decls.get(&cb) {
                        let fd = collect_fn_deps(self.hir, f);
                        d.writes.extend(fd.writes);
                        for nc in fd.calls {
                            if seen.insert(nc) {
                                next.push(nc);
                            }
                        }
                    }
                }
                frontier = next;
                depth += 1;
            }
        }
        let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
        for i in 0..n {
            for &r in &deps[i].reads {
                if self.is_uninit_placeholder(r) {
                    for (j, dj) in deps.iter().enumerate() {
                        if j != i && dj.writes.contains(&r) {
                            edges[i].push(j);
                        }
                    }
                }
            }
            edges[i].sort_unstable();
            edges[i].dedup();
        }
        topo_sort_indices(n, &edges)
    }

    pub(in crate::infer) fn promote_outer_placeholders_from_writes(
        &mut self,
        writes: impl IntoIterator<Item = (BindingId, crate::ty::TypeId)>,
        env: &mut FlowEnv,
        from_fn: Option<Box<str>>,
    ) {
        for (wb, written_ty) in writes {
            if matches!(
                self.binding_states.get(&wb),
                Some(super::BindingState::UninitPlaceholder(init_ty, 0))
                    if matches!(
                        self.store.get(*init_ty),
                        crate::ty::Ty::Undefined | crate::ty::Ty::Null
                    )
            ) && !self.explicit_nullish_writes.contains(&wb)
                && written_ty != TypeStore::UNKNOWN
                && !self.store.is_nullable(written_ty)
            {
                self.promote_binding_placeholder(wb, written_ty, env, from_fn.clone());
            }
        }
    }

    fn drain_one_deferred_closure(
        &mut self,
        dc: &DeferredClosure,
        checked_fns: &HashSet<BindingId>,
    ) {
        let mut fn_env = self.build_post_capture_env(dc, checked_fns);
        for (i, p) in dc.func.params.iter().enumerate() {
            if let Some(b) = p.binding {
                let bound_ty = if p.is_rest {
                    let inner = dc.rest_param_ty.unwrap_or(TypeStore::UNKNOWN);
                    self.store.array(inner)
                } else {
                    dc.param_tys
                        .get(i)
                        .copied()
                        .unwrap_or_else(|| self.unannotated_param_ty())
                };
                fn_env.set_binding(b, bound_ty);
            }
        }

        let prev_bounds = self.store.type_param_bounds_snapshot();
        if !dc.type_param_bounds.is_empty() {
            for &(idx, bound) in &dc.type_param_bounds {
                self.store.set_type_param_bound(idx, bound);
            }
        }
        if let Some(t) = dc.this_ty {
            self.this_stack.push(t);
        }
        if let Some(nom) = dc.class_nominal {
            self.current_class_nominal.push(nom);
            self.super_parent_stack.push(dc.super_parent);
        }
        let prev_entrypoint = self.in_entrypoint_callback;
        self.in_entrypoint_callback = dc.is_entrypoint;
        let prev_expected_throw = self.in_expected_throw;
        if dc.expected_throw {
            self.in_expected_throw = true;
        }
        let prev_try_depth = self.in_try_catch_depth;
        self.in_try_catch_depth = 0;
        let write_mark = self.write_log.len();
        self.return_stack.push(Vec::new());
        self.return_expected_stack.push(dc.expected_ret);
        self.throws_stack.push((Vec::new(), false));
        self.lifecycle_frames.push(LifecycleFrame::default());

        if let Some(expr_body) = dc.func.expr_body {
            let ty = self.infer_expr(expr_body, &mut fn_env, None);
            if let Some(exp) = dc.expected_ret
                && !self.store.is_assignable(ty, exp)
            {
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    expr_body,
                    format!(
                        "Type `{}` is not assignable to return type `{}`",
                        self.store.display(ty),
                        self.store.display(exp)
                    ),
                    None,
                );
            }
        } else {
            self.infer_stmt_list(&dc.func.body, &mut fn_env);
        }

        self.drain_lifecycle_frame(Some(&mut fn_env));
        let _ = self.throws_stack.pop();
        self.return_expected_stack.pop();
        let _ = self.return_stack.pop();
        self.in_try_catch_depth = prev_try_depth;
        self.in_expected_throw = prev_expected_throw;
        self.in_entrypoint_callback = prev_entrypoint;
        if dc.class_nominal.is_some() {
            self.super_parent_stack.pop();
            self.current_class_nominal.pop();
        }
        if dc.this_ty.is_some() {
            self.this_stack.pop();
        }
        if !dc.type_param_bounds.is_empty() {
            for &(idx, _) in &dc.type_param_bounds {
                self.store.remove_type_param_bound(idx);
            }
            for (idx, bound) in prev_bounds {
                self.store.set_type_param_bound(idx, bound);
            }
        }

        if !self.options.strict && !dc.is_method {
            let written: Vec<(BindingId, crate::ty::TypeId)> = self
                .write_log
                .iter()
                .skip(write_mark)
                .map(|e| (e.binding, e.ty))
                .collect();
            self.promote_outer_placeholders_from_writes(written, &mut fn_env, None);
            let d = collect_fn_deps(self.hir, &dc.func);
            let mut called_writes: Vec<(BindingId, crate::ty::TypeId)> = Vec::new();
            for cb in d.calls {
                if let Some(wmap) = self
                    .lifecycle_frames
                    .iter()
                    .rev()
                    .find_map(|f| f.fn_writes.get(&cb))
                {
                    called_writes.extend(wmap.iter().map(|(&k, &v)| (k, v)));
                }
            }
            self.promote_outer_placeholders_from_writes(called_writes, &mut fn_env, None);
        }

        let _ = dc.expr_id;
        let _ = dc.contextual_sig;
        let _ = dc.var_fn_binding;
    }
}
