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
        let all_checked_fns: HashSet<BindingId> = if !unchecked.is_empty()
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
            let order = topo_sort_indices(n, &edges);

            let saved_frame = LifecycleFrame {
                fn_decls: frame.fn_decls.clone(),
                fn_order: frame.fn_order.clone(),
                checked_fns: frame.checked_fns.clone(),
                fn_writes: frame.fn_writes.clone(),
                deferred: Vec::new(),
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
            }
            self.lifecycle_frames
                .pop()
                .map(|f| f.checked_fns)
                .unwrap_or_default()
        } else {
            saved_checked_fns
        };

        if frame.deferred.is_empty() && deferred_fn_decls.is_empty() {
            return;
        }
        let saved_suppress = self.suppress_diagnostics;
        self.suppress_diagnostics = false;
        let deferred_order = self.order_deferred_closures(&frame.deferred);
        for idx in deferred_order {
            let dc = &frame.deferred[idx];
            self.drain_one_deferred_closure(dc, &all_checked_fns);
        }
        if !deferred_fn_decls.is_empty()
            && let Some(env_ref) = env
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
                fn_decls: frame.fn_decls,
                fn_order: frame.fn_order,
                checked_fns: all_checked_fns,
                fn_writes: frame.fn_writes,
                deferred: Vec::new(),
                is_module_root: frame.is_module_root,
            };
            self.lifecycle_frames.push(saved_frame);
            for b in deferred_fn_decls {
                self.infer_frame_fn_decl(b, env_ref, false);
            }
            self.lifecycle_frames.pop();
        }
        self.suppress_diagnostics = saved_suppress;
    }

    fn order_deferred_closures(&self, deferred: &[DeferredClosure]) -> Vec<usize> {
        let n = deferred.len();
        if n <= 1 {
            return (0..n).collect();
        }
        let deps: Vec<FnDeps> = deferred
            .iter()
            .map(|dc| collect_fn_deps(self.hir, &dc.func))
            .collect();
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

        if let Some(t) = dc.this_ty {
            self.this_stack.push(t);
        }
        let prev_entrypoint = self.in_entrypoint_callback;
        self.in_entrypoint_callback = dc.is_entrypoint;
        let prev_try_depth = self.in_try_catch_depth;
        self.in_try_catch_depth = 0;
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
        self.in_entrypoint_callback = prev_entrypoint;
        if dc.this_ty.is_some() {
            self.this_stack.pop();
        }

        let _ = dc.expr_id;
        let _ = dc.contextual_sig;
    }
}
