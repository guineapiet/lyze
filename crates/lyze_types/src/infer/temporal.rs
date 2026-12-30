use std::collections::HashSet;

use lyze_hir::{BindingId, BindingKind, ExprId, FunctionData, Stmt, StmtId};

use crate::domain::NumDomain;
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

#[derive(Clone, Debug)]
pub(crate) struct WriteLogEntry {
    pub(super) binding: BindingId,
    pub(super) ty: TypeId,
    pub(super) is_for_let_update: bool,
}

#[derive(Clone, Debug)]
pub(crate) struct HeapMutLogEntry {
    pub(super) alloc: crate::heap::AllocId,
}

#[derive(Clone, Debug)]
pub(super) struct DeferredClosure {
    pub(super) expr_id: ExprId,
    pub(super) func: FunctionData,
    pub(super) def_env: FlowEnv,
    pub(super) capture_mark: usize,
    pub(super) heap_mut_mark: usize,
    pub(super) contextual_sig: Option<FnSig>,
    pub(super) param_tys: Vec<TypeId>,
    pub(super) rest_param_ty: Option<TypeId>,
    pub(super) expected_ret: Option<TypeId>,
    pub(super) loop_vars: Vec<(BindingId, bool)>,
    pub(super) this_ty: Option<TypeId>,
    pub(super) is_entrypoint: bool,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct TemporalFrame {
    pub(super) deferred: Vec<DeferredClosure>,
}

impl<'a> InferCtx<'a> {
    pub(super) fn record_write(&mut self, binding: BindingId, ty: TypeId, is_for_let_update: bool) {
        self.write_log.push(WriteLogEntry {
            binding,
            ty,
            is_for_let_update,
        });
    }

    pub(super) fn bump_heap_rev(&mut self, env: &mut FlowEnv, alloc: crate::heap::AllocId) {
        env.heap.bump_rev(alloc);
        self.heap_mut_log.push(HeapMutLogEntry { alloc });
    }

    pub(super) fn collect_for_let_bindings(&self, init: Option<StmtId>) -> Vec<BindingId> {
        let mut out = Vec::new();
        let Some(init_id) = init else {
            return out;
        };
        if let Stmt::VarDecl { kind, declarators } = &self.hir.stmts[init_id.0 as usize]
            && matches!(kind, BindingKind::Let | BindingKind::Const)
        {
            for d in declarators {
                if let lyze_hir::Pattern::Ident(b) = d.pattern {
                    out.push(b);
                }
            }
        }
        out
    }

    pub(super) fn collect_for_var_bindings(&self, init: Option<StmtId>) -> Vec<BindingId> {
        let mut out = Vec::new();
        let Some(init_id) = init else {
            return out;
        };
        if let Stmt::VarDecl { kind, declarators } = &self.hir.stmts[init_id.0 as usize]
            && matches!(kind, BindingKind::Var)
        {
            for d in declarators {
                if let lyze_hir::Pattern::Ident(b) = d.pattern {
                    out.push(b);
                }
            }
        }
        out
    }

    pub(super) fn build_post_capture_env(&mut self, dc: &DeferredClosure) -> FlowEnv {
        let mut env = dc.def_env.clone();
        env.terminated = false;
        let mut mutated_after: HashSet<BindingId> = HashSet::new();

        for entry in self.write_log.iter().skip(dc.capture_mark) {
            if entry.is_for_let_update {
                continue;
            }
            let b = entry.binding;
            if b.0 as usize >= env.bindings.len() {
                continue;
            }
            mutated_after.insert(b);
            let cur = env.bindings[b.0 as usize];
            if cur != entry.ty {
                let joined = if let (Some(na), Some(nb)) = (
                    self.store.as_num_domain(cur),
                    self.store.as_num_domain(entry.ty),
                ) {
                    self.store.refined_number(na.union(&nb))
                } else {
                    self.store.union([cur, entry.ty])
                };
                env.bindings[b.0 as usize] = joined;
                if let Some(rev) = env.bind_rev.get_mut(b.0 as usize) {
                    *rev = rev.wrapping_add(1);
                }
            }
        }

        for &(lb, is_let_header) in &dc.loop_vars {
            if is_let_header {
                continue;
            }
            if lb.0 as usize >= env.bindings.len() {
                continue;
            }
            mutated_after.insert(lb);
            let cur = env.bindings[lb.0 as usize];
            if let Some(nd) = self.store.as_num_domain(cur) {
                let widened = nd.add(&NumDomain::singleton(1.0));
                let joined = nd.union(&widened);
                env.bindings[lb.0 as usize] = self.store.refined_number(joined);
                if let Some(rev) = env.bind_rev.get_mut(lb.0 as usize) {
                    *rev = rev.wrapping_add(1);
                }
            }
            env.heap.upper_bounds.retain(|edge| edge.var != lb);
        }

        for entry in self.heap_mut_log.iter().skip(dc.heap_mut_mark) {
            if entry.alloc.0 as usize >= env.heap.facts.len() {
                continue;
            }
            env.heap.invalidate_alloc(entry.alloc, &self.store);
        }

        if !mutated_after.is_empty() {
            env.member_narrowings
                .retain(|(b, _), _| !mutated_after.contains(b));
            env.predicate_aliases
                .retain(|b, _| !mutated_after.contains(b));
            env.heap
                .upper_bounds
                .retain(|edge| !mutated_after.contains(&edge.var));
        }

        env
    }

    pub(super) fn drain_temporal_frame(&mut self) {
        let Some(frame) = self.temporal_stack.pop() else {
            return;
        };
        if frame.deferred.is_empty() {
            return;
        }
        let saved_suppress = self.suppress_diagnostics;
        self.suppress_diagnostics = false;
        for dc in frame.deferred {
            let mut fn_env = self.build_post_capture_env(&dc);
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
            self.temporal_stack.push(TemporalFrame::default());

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

            self.drain_temporal_frame();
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
        self.suppress_diagnostics = saved_suppress;
    }

    pub(super) fn queue_deferred_closure(
        &mut self,
        expr_id: ExprId,
        func: &FunctionData,
        def_env: &FlowEnv,
        contextual_sig: Option<&FnSig>,
        sig: &FnSig,
        is_entrypoint: bool,
    ) {
        if self.suppress_diagnostics {
            return;
        }
        if let Some(frame) = self.temporal_stack.last_mut() {
            frame.deferred.push(DeferredClosure {
                expr_id,
                func: func.clone(),
                def_env: def_env.clone(),
                capture_mark: self.write_log.len(),
                heap_mut_mark: self.heap_mut_log.len(),
                contextual_sig: contextual_sig.cloned(),
                param_tys: sig.params.iter().map(|p| p.ty).collect(),
                rest_param_ty: sig.rest_param,
                expected_ret: None,
                loop_vars: self.active_loop_vars.clone(),
                this_ty: self.this_stack.last().copied(),
                is_entrypoint,
            });
        }
    }
}

pub(super) fn is_entrypoint_callback_call(
    callee_prop: Option<&str>,
    callee_name: Option<&str>,
) -> bool {
    if let Some(prop) = callee_prop
        && matches!(
            prop,
            "addEventListener" | "setTimeout" | "setInterval" | "requestAnimationFrame"
        )
    {
        return true;
    }
    if let Some(name) = callee_name
        && matches!(
            name,
            "setTimeout" | "setInterval" | "queueMicrotask" | "requestAnimationFrame"
        )
    {
        return true;
    }
    false
}

pub(super) fn is_event_handler_prop(prop: &str) -> bool {
    prop.len() > 2 && prop.starts_with("on") && prop.as_bytes()[2].is_ascii_lowercase()
}

pub(super) fn is_deferred_callback_call(
    callee_prop: Option<&str>,
    callee_name: Option<&str>,
) -> bool {
    if let Some(prop) = callee_prop
        && matches!(
            prop,
            "addEventListener" | "then" | "catch" | "finally" | "setTimeout" | "setInterval"
        )
    {
        return true;
    }
    if let Some(name) = callee_name
        && matches!(
            name,
            "setTimeout" | "setInterval" | "queueMicrotask" | "requestAnimationFrame"
        )
    {
        return true;
    }
    false
}

pub(super) fn extract_fn_param_sig_hint(ty: TypeId, store: &TypeStore) -> Option<FnSig> {
    match store.get(ty) {
        Ty::Callable(c) => c.call_sigs.first().cloned(),
        _ => None,
    }
}
