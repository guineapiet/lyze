pub(super) mod deps;
pub(super) mod init_view;
mod local_ctx;
mod local_ctx_ast;
mod queue;
pub(super) mod topo;
mod writes;

pub(in crate::infer) use local_ctx_ast::LocalFnCallSite;
pub(in crate::infer) use queue::{
    extract_fn_param_sig_hint, is_entrypoint_callback_call, is_event_handler_prop,
    is_sync_callback_call,
};

use std::collections::{HashMap, HashSet};

use lyze_hir::{BindingId, BindingKind, ExprId, FunctionData, Stmt, StmtId};

use crate::ty::{ArityMode, FnCallKind, FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx};

const MAX_SETUP_CALL_DEPTH: u8 = 3;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum BindingState {
    UninitPlaceholder(TypeId, u32),
    Initialized,
}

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
    pub(super) class_nominal: Option<crate::ty::NominalId>,
    pub(super) super_parent: Option<crate::ty::NominalId>,
    pub(super) is_method: bool,
    pub(super) is_entrypoint: bool,
    pub(super) expected_throw: bool,
    pub(super) var_fn_binding: Option<BindingId>,
    pub(super) type_param_bounds: Vec<(u8, TypeId)>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct LifecycleFrame {
    pub(super) fn_decls: HashMap<BindingId, FunctionData>,
    pub(super) fn_order: Vec<BindingId>,
    pub(super) checked_fns: HashSet<BindingId>,
    pub(super) fn_writes: HashMap<BindingId, HashMap<BindingId, TypeId>>,
    pub(super) deferred: Vec<DeferredClosure>,
    pub(super) pending_var_fns: HashMap<BindingId, usize>,
    pub(super) drained_deferred: HashSet<usize>,
    pub(super) pre_init_captured: HashSet<BindingId>,
    pub(super) is_module_root: bool,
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
        env.heap_mut().bump_rev(alloc);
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

    pub(super) fn mark_uninit_placeholder(&mut self, b: BindingId, init_ty: TypeId) {
        self.binding_states.insert(
            b,
            BindingState::UninitPlaceholder(init_ty, self.branch_depth),
        );
    }

    pub(super) fn is_uninit_placeholder(&self, b: BindingId) -> bool {
        matches!(
            self.binding_states.get(&b),
            Some(BindingState::UninitPlaceholder(_, _))
        )
    }

    pub(super) fn fn_captures_unknown_lexical(&self, func: &FunctionData, env: &FlowEnv) -> bool {
        let d = deps::collect_fn_deps(self.hir, func);
        d.reads.iter().chain(d.writes.iter()).any(|&b| {
            let kind = self.hir.bindings[b.0 as usize].kind;
            matches!(
                kind,
                lyze_hir::BindingKind::Const | lyze_hir::BindingKind::Let
            ) && env.get_binding(b) == TypeStore::UNKNOWN
        })
    }

    pub(super) fn fn_captures_uninit_placeholder(&self, func: &FunctionData) -> bool {
        if self.binding_states.is_empty() {
            return false;
        }
        let d = deps::collect_fn_deps(self.hir, func);
        d.reads
            .iter()
            .chain(d.writes.iter())
            .any(|b| self.is_uninit_placeholder(*b))
    }

    pub(super) fn fn_reads_uninit_placeholder(&self, func: &FunctionData) -> bool {
        if self.binding_states.is_empty() {
            return false;
        }
        let d = deps::collect_fn_deps(self.hir, func);
        d.reads.iter().any(|b| self.is_uninit_placeholder(*b))
    }

    pub(super) fn fn_affects_uninit_placeholder(&self, func: &FunctionData) -> bool {
        if self.binding_states.is_empty() {
            return false;
        }
        let d = deps::collect_fn_deps(self.hir, func);
        if d.reads
            .iter()
            .chain(d.writes.iter())
            .any(|b| self.is_uninit_placeholder(*b))
        {
            return true;
        }
        for cb in d.calls {
            if let Some(target) = self
                .lifecycle_frames
                .iter()
                .rev()
                .find_map(|f| f.fn_decls.get(&cb))
            {
                let td = deps::collect_fn_deps(self.hir, target);
                if td.writes.iter().any(|b| self.is_uninit_placeholder(*b)) {
                    return true;
                }
            }
        }
        false
    }

    pub(super) fn promote_binding_placeholder(
        &mut self,
        b: BindingId,
        new_ty: TypeId,
        env: &mut FlowEnv,
        from_fn: Option<Box<str>>,
    ) {
        env.set_binding(b, new_ty);
        let idx = b.0 as usize;
        if let Some(slot) = self.base_binding_types.get_mut(idx) {
            *slot = new_ty;
        }
        if let Some(slot) = self.init_binding_types.get_mut(idx) {
            *slot = new_ty;
        }
        self.binding_states.insert(b, BindingState::Initialized);
        self.promoted_bindings.insert(b);
        if self.options.trace_flow {
            let from_fn = from_fn.unwrap_or_default();
            self.trace_event(
                Some(b),
                None,
                crate::trace::FlowEventKind::SetupPromote { from_fn },
                new_ty,
            );
        }
    }

    pub(super) fn promote_straight_line_if_uninit(
        &mut self,
        b: BindingId,
        result_ty: TypeId,
        env: &mut FlowEnv,
    ) -> bool {
        let Some(BindingState::UninitPlaceholder(placeholder_ty, decl_depth)) =
            self.binding_states.get(&b).copied()
        else {
            return false;
        };
        if self.branch_depth != decl_depth {
            return false;
        }
        if self.setup_call_depth > 0 {
            return false;
        }
        if self.in_fn_depth != 0 && self.hir.bindings[b.0 as usize].scope == lyze_hir::ScopeId(0) {
            return false;
        }
        if self
            .lifecycle_frames
            .iter()
            .any(|f| f.pre_init_captured.contains(&b))
        {
            return false;
        }
        let cur_ty = env.get_binding(b);
        if cur_ty != placeholder_ty || !matches!(self.store.get(cur_ty), Ty::Undefined) {
            return false;
        }
        if result_ty == TypeStore::UNKNOWN || self.store.is_nullable(result_ty) {
            return false;
        }
        self.promote_binding_placeholder(b, result_ty, env, None);
        self.record_write(b, result_ty, self.in_for_let_update);
        true
    }

    pub(super) fn promote_after_if_join(&mut self, pre_uninit: &[BindingId], env: &mut FlowEnv) {
        if env.terminated {
            return;
        }
        for &b in pre_uninit {
            let Some(BindingState::UninitPlaceholder(_, decl_depth)) =
                self.binding_states.get(&b).copied()
            else {
                continue;
            };
            if self.branch_depth != decl_depth {
                continue;
            }
            if self.in_fn_depth != 0
                && self.hir.bindings[b.0 as usize].scope == lyze_hir::ScopeId(0)
            {
                continue;
            }
            if self
                .lifecycle_frames
                .iter()
                .any(|f| f.pre_init_captured.contains(&b))
            {
                continue;
            }
            let joined_ty = env.get_binding(b);
            if joined_ty == TypeStore::UNKNOWN || self.store.is_nullable(joined_ty) {
                continue;
            }
            self.promote_binding_placeholder(b, joined_ty, env, None);
        }
    }

    pub(super) fn collect_frame_fn_decls(&mut self, stmts: &[StmtId]) {
        for &stmt_id in stmts {
            self.collect_frame_fn_decl(stmt_id);
        }
    }

    fn collect_frame_fn_decl(&mut self, stmt_id: StmtId) {
        match self.hir.stmts[stmt_id.0 as usize].clone() {
            Stmt::FunctionDecl(func) => {
                if let Some(b) = func.name
                    && let Some(frame) = self.lifecycle_frames.last_mut()
                    && !frame.fn_decls.contains_key(&b)
                {
                    frame.fn_decls.insert(b, func);
                    frame.fn_order.push(b);
                }
            }
            Stmt::ExportNamed { decl: Some(d), .. } | Stmt::ExportDefault { decl: Some(d), .. } => {
                self.collect_frame_fn_decl(d);
            }
            _ => {}
        }
    }

    pub(super) fn infer_root_stmt_list(&mut self, stmts: &[StmtId], env: &mut FlowEnv) {
        self.collect_frame_fn_decls(stmts);
        self.infer_scoped_stmt_list(stmts, env);
    }

    pub(super) fn infer_scoped_stmt_list(&mut self, stmts: &[StmtId], env: &mut FlowEnv) {
        for &stmt_id in stmts {
            if env.terminated {
                break;
            }
            let is_hoisted_named_fn = match &self.hir.stmts[stmt_id.0 as usize] {
                Stmt::FunctionDecl(func) => func.name.is_some(),
                Stmt::ExportNamed { decl: Some(d), .. }
                | Stmt::ExportDefault { decl: Some(d), .. } => {
                    matches!(&self.hir.stmts[d.0 as usize], Stmt::FunctionDecl(f) if f.name.is_some())
                }
                _ => false,
            };
            if is_hoisted_named_fn {
                continue;
            }
            self.infer_stmt(stmt_id, env);
        }
    }

    pub(super) fn is_fn_in_any_frame(&self, b: BindingId) -> bool {
        self.lifecycle_frames
            .iter()
            .rev()
            .any(|f| f.fn_decls.contains_key(&b))
    }

    pub(super) fn can_eagerly_infer_frame_fn(&self, b: BindingId) -> bool {
        let Some(func) = self
            .lifecycle_frames
            .iter()
            .rev()
            .find_map(|f| f.fn_decls.get(&b))
        else {
            return false;
        };
        if self.binding_states.is_empty() {
            return true;
        }
        !deps::collect_fn_deps(self.hir, func)
            .reads
            .iter()
            .any(|rb| self.is_uninit_placeholder(*rb))
    }

    pub(super) fn infer_frame_fn_decl(
        &mut self,
        b: BindingId,
        env: &mut FlowEnv,
        is_sync_setup: bool,
    ) {
        if self.in_setup_fn_stack.contains(&b) {
            return;
        }
        let Some(frame_idx) = self
            .lifecycle_frames
            .iter()
            .rposition(|f| f.fn_decls.contains_key(&b))
        else {
            return;
        };
        if self.lifecycle_frames[frame_idx].checked_fns.contains(&b) {
            return;
        }
        let Some(func) = self.lifecycle_frames[frame_idx].fn_decls.get(&b).cloned() else {
            return;
        };
        let jsdoc = self.jsdoc_map.get(&b).copied();
        let harvested = self.harvest_fn_this_props(&func);
        let mut es5_nom = None;
        if !harvested.is_empty() {
            let nom = self.ensure_fn_prototype_nominal(b, env);
            let mut inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            for prop in &harvested {
                inst_ty = self
                    .store
                    .merge_object_prop(inst_ty, prop, TypeStore::DYNAMIC_OPEN_PROP);
            }
            self.store.set_nominal_instance_ty(nom, inst_ty);
            self.fn_ctor_bindings.insert(b);
            self.this_stack.push(inst_ty);
            es5_nom = Some(nom);
        }

        self.in_setup_fn_stack.insert(b);
        if is_sync_setup {
            self.setup_call_depth += 1;
        }
        let fn_ty = self.infer_function(&func, env, None, jsdoc);
        if is_sync_setup {
            self.setup_call_depth -= 1;
        }
        self.in_setup_fn_stack.remove(&b);
        if es5_nom.is_some() {
            self.this_stack.pop();
        }
        if let Some(frame) = self.lifecycle_frames.get_mut(frame_idx) {
            frame.checked_fns.insert(b);
        }
        let existing_ty = env.get_binding(b);
        let merged_fn_ty = match (
            self.store.get(existing_ty).clone(),
            self.store.get(fn_ty).clone(),
        ) {
            (Ty::Callable(old_c), Ty::Callable(mut new_c)) => {
                for p in old_c.static_props {
                    if !new_c.static_props.iter().any(|np| np.name == p.name) {
                        new_c.static_props.push(p);
                    }
                }
                if new_c.prototype_ty.is_none() {
                    new_c.prototype_ty = es5_nom
                        .and_then(|nom| self.store.nominal_instance_ty(nom))
                        .or(old_c.prototype_ty);
                }
                if new_c.nominal.is_none() {
                    new_c.nominal = es5_nom.or(old_c.nominal);
                }
                self.store.callable(new_c)
            }
            (Ty::Object(obj), Ty::Callable(mut new_c)) if !obj.properties.is_empty() => {
                new_c.static_props = obj.properties;
                self.store.callable(new_c)
            }
            _ => fn_ty,
        };
        self.define_binding_both(env, b, merged_fn_ty);
        self.inferred_fn_tys.insert(b, merged_fn_ty);
        for (&b2, &full_ty) in &self.inferred_fn_tys {
            if b2 != b
                && (b2.0 as usize) < env.bindings.len()
                && env.bindings[b2.0 as usize] != full_ty
            {
                env.set_binding(b2, full_ty);
            }
        }
        if self.hir.root_stmts.iter().any(|&sid| {
            matches!(
                self.hir.stmts[sid.0 as usize],
                Stmt::ExportDefault { decl: Some(d), .. }
                    if matches!(&self.hir.stmts[d.0 as usize], Stmt::FunctionDecl(f) if f.name == Some(b))
            )
        }) {
            self.default_export_ty = Some(fn_ty);
        }

        if is_sync_setup {
            let mut visited = HashSet::new();
            visited.insert(b);
            let writes = self.compute_fn_definite_outer_writes(&func, 0, &mut visited);
            if let Some(frame) = self.lifecycle_frames.get_mut(frame_idx) {
                frame.fn_writes.insert(b, writes);
            }
        }
    }

    pub(super) fn maybe_run_sync_setup_call(
        &mut self,
        b: BindingId,
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if self.setup_call_depth >= MAX_SETUP_CALL_DEPTH {
            return None;
        }
        if let Some(frame_idx) = self
            .lifecycle_frames
            .iter()
            .rposition(|f| f.pending_var_fns.contains_key(&b))
            && !self.in_setup_fn_stack.contains(&b)
            && (frame_idx + 1 == self.lifecycle_frames.len() || self.setup_call_depth > 0)
        {
            let dc_idx = self.lifecycle_frames[frame_idx].pending_var_fns[&b];
            if !self.lifecycle_frames[frame_idx]
                .drained_deferred
                .contains(&dc_idx)
            {
                let dc = self.lifecycle_frames[frame_idx].deferred[dc_idx].clone();
                self.lifecycle_frames[frame_idx]
                    .drained_deferred
                    .insert(dc_idx);
                self.in_setup_fn_stack.insert(b);
                self.setup_call_depth += 1;
                let jsdoc = self.jsdoc_map.get(&b).copied();
                let fn_ty = self.infer_function(&dc.func, env, dc.contextual_sig.as_ref(), jsdoc);
                self.setup_call_depth -= 1;
                self.in_setup_fn_stack.remove(&b);
                self.define_binding_both(env, b, fn_ty);
                let mut visited = HashSet::new();
                visited.insert(b);
                let writes = self.compute_fn_definite_outer_writes(&dc.func, 0, &mut visited);
                for (wb, written_ty) in &writes {
                    if self.store.is_nullable(*written_ty) || *written_ty == TypeStore::UNKNOWN {
                        continue;
                    }
                    let cur = env.get_binding(*wb);
                    if self.is_uninit_placeholder(*wb)
                        && matches!(self.store.get(cur), Ty::Undefined | Ty::Null)
                    {
                        let from_fn = self.hir.bindings[b.0 as usize].name.clone();
                        self.promote_binding_placeholder(*wb, *written_ty, env, Some(from_fn));
                    } else if matches!(self.store.get(cur), Ty::Undefined | Ty::Null) {
                        env.set_binding(*wb, *written_ty);
                    }
                }
                if let Some(frame) = self.lifecycle_frames.get_mut(frame_idx) {
                    frame.fn_writes.insert(b, writes);
                }
                return Some(fn_ty);
            }
        }
        let frame_idx = self
            .lifecycle_frames
            .iter()
            .rposition(|f| f.fn_decls.contains_key(&b))?;
        if self.in_setup_fn_stack.contains(&b) {
            return None;
        }

        let is_same_frame = frame_idx + 1 == self.lifecycle_frames.len();
        let apply_writes = is_same_frame || self.setup_call_depth > 0;
        let pre_types: HashMap<BindingId, TypeId> = self
            .binding_states
            .iter()
            .filter_map(|(&wb, state)| match state {
                BindingState::UninitPlaceholder(_, _) => Some((wb, env.get_binding(wb))),
                BindingState::Initialized => None,
            })
            .collect();

        if !self.lifecycle_frames[frame_idx].checked_fns.contains(&b) {
            self.infer_frame_fn_decl(b, env, true);
        } else if !self.lifecycle_frames[frame_idx].fn_writes.contains_key(&b)
            && let Some(func) = self.lifecycle_frames[frame_idx].fn_decls.get(&b).cloned()
        {
            let mut visited = HashSet::new();
            visited.insert(b);
            let writes = self.compute_fn_definite_outer_writes(&func, 0, &mut visited);
            if let Some(frame) = self.lifecycle_frames.get_mut(frame_idx) {
                frame.fn_writes.insert(b, writes);
            }
        }

        if let Some(writes) = self
            .lifecycle_frames
            .get(frame_idx)
            .and_then(|f| f.fn_writes.get(&b).cloned())
        {
            for (wb, written_ty) in writes {
                if !self.is_uninit_placeholder(wb) {
                    continue;
                }
                let Some(&pre_ty) = pre_types.get(&wb) else {
                    continue;
                };
                if !self.store.is_nullable(pre_ty) {
                    continue;
                }
                if self.store.is_nullable(written_ty) || written_ty == TypeStore::UNKNOWN {
                    continue;
                }
                if apply_writes {
                    let from_fn = self.hir.bindings[b.0 as usize].name.clone();
                    self.promote_binding_placeholder(wb, written_ty, env, Some(from_fn));
                } else if !self.options.strict {
                    env.set_binding(wb, written_ty);
                }
            }
        }
        if !self.options.strict
            && let Some(func) = self.lifecycle_frames[frame_idx].fn_decls.get(&b)
        {
            let deps = super::lifecycle::deps::collect_fn_deps(self.hir, func);
            for wb in deps.writes {
                if matches!(
                    self.hir.bindings[wb.0 as usize].kind,
                    lyze_hir::BindingKind::Const
                ) && let Some(&base_ty) = self.base_binding_types.get(wb.0 as usize)
                    && matches!(self.store.get(base_ty), Ty::Object(o) if o.nominal.is_none())
                    && env.get_binding(wb) != base_ty
                {
                    env.set_binding(wb, base_ty);
                }
            }
        }
        self.base_binding_types
            .get(b.0 as usize)
            .copied()
            .filter(|&ty| ty != TypeStore::UNKNOWN)
    }

    pub(super) fn build_callback_header(
        &mut self,
        func: &FunctionData,
        contextual_sig: Option<&FnSig>,
        jsdoc: Option<&lyze_hir::JsDocInfo>,
    ) -> (TypeId, FnSig) {
        let mut params = Vec::new();
        let mut rest_param = None;
        for (i, p) in func.params.iter().enumerate() {
            let param_name = p
                .binding
                .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                .unwrap_or_else(|| "_".into());
            let doc_param = jsdoc.and_then(|j| {
                j.params
                    .iter()
                    .find(|dp| dp.name == param_name)
                    .or_else(|| j.params.get(i))
            });
            let doc_ty = doc_param
                .and_then(|dp| dp.ty.as_ref())
                .map(|expr| self.eval_type(expr));
            let ctx_ty = doc_ty
                .or_else(|| contextual_sig.and_then(|s| s.params.get(i).map(|cp| cp.ty)))
                .or_else(|| contextual_sig.and_then(|s| s.rest_param));
            let ty = ctx_ty.unwrap_or_else(|| self.unannotated_param_ty());
            let is_rest = p.is_rest || doc_param.is_some_and(|dp| dp.is_rest);
            let is_optional = p.default.is_some() || doc_param.is_some_and(|dp| dp.optional);
            if is_rest {
                rest_param = Some(ty);
            } else {
                params.push(ParamTy {
                    name: param_name,
                    ty,
                    optional: is_optional,
                });
            }
        }
        let ret = if let Some(exp) = jsdoc
            .and_then(|j| j.returns.as_ref())
            .map(|e| self.eval_type(e))
        {
            if func.is_async {
                let inner = self.store.awaited(exp);
                self.store.promise(inner)
            } else {
                exp
            }
        } else if let Some(expr_body) = func.expr_body
            && let Some(lit_ret) = self.syntactic_arrow_expr_ret(expr_body)
        {
            if func.is_async {
                self.store.promise(lit_ret)
            } else {
                lit_ret
            }
        } else if let Some(cs) = contextual_sig
            && !matches!(self.store.get(cs.ret), Ty::Unknown | Ty::Any)
        {
            if func.is_async && !self.store.is_promise(cs.ret) {
                let inner = self.store.awaited(cs.ret);
                self.store.promise(inner)
            } else {
                cs.ret
            }
        } else if func.is_async {
            let ph = self.placeholder_ty();
            self.store.promise(ph)
        } else {
            self.placeholder_ty()
        };
        let mut sig = FnSig::simple(params, rest_param, ret);
        sig.arity = if jsdoc.is_some_and(|j| !j.params.is_empty()) {
            ArityMode::Declared
        } else {
            ArityMode::PlainJs
        };
        sig.call_kind = if func.is_arrow || func.is_async {
            FnCallKind::NonConstructible
        } else {
            FnCallKind::Function
        };
        let ty = self.store.function(sig.clone());
        (ty, sig)
    }

    fn syntactic_arrow_expr_ret(&mut self, eid: lyze_hir::ExprId) -> Option<TypeId> {
        match &self.hir.exprs[eid.0 as usize] {
            &lyze_hir::Expr::Number(bits) => Some(self.store.number_lit(bits)),
            lyze_hir::Expr::Str(s) => Some(self.store.string_lit(s.clone())),
            &lyze_hir::Expr::Bool(b) => Some(self.store.bool_lit(b)),
            lyze_hir::Expr::Null => Some(TypeStore::NULL),
            lyze_hir::Expr::Undefined => Some(TypeStore::UNDEFINED),
            &lyze_hir::Expr::BigInt(Some(v)) => Some(
                self.store
                    .refined_bigint(crate::domain::BigIntDomain::singleton(v)),
            ),
            lyze_hir::Expr::BigInt(None) => Some(TypeStore::BIGINT),
            lyze_hir::Expr::Template { .. } => Some(TypeStore::STRING),
            _ => None,
        }
    }
}
