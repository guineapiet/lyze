use lyze_hir::{BindingId, ExprId, FunctionData};

use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use super::{DeferredClosure, FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn queue_deferred_closure(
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
        let captured: Vec<BindingId> = super::deps::collect_fn_deps(self.hir, func)
            .reads
            .into_iter()
            .filter(|b| self.is_uninit_placeholder(*b))
            .collect();
        if let Some(frame) = self.lifecycle_frames.last_mut() {
            frame.pre_init_captured.extend(captured);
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
                class_nominal: None,
                super_parent: None,
                is_method: false,
                is_entrypoint,
                expected_throw: self.in_expected_throw,
                var_fn_binding: None,
                type_param_bounds: self.store.type_param_bounds_snapshot(),
            });
        }
    }

    pub(in crate::infer) fn queue_deferred_var_fn(
        &mut self,
        binding: BindingId,
        expr_id: ExprId,
        func: &FunctionData,
        def_env: &FlowEnv,
        sig: &FnSig,
    ) {
        if self.suppress_diagnostics {
            return;
        }
        if let Some(frame) = self.lifecycle_frames.last_mut() {
            let idx = frame.deferred.len();
            frame.deferred.push(DeferredClosure {
                expr_id,
                func: func.clone(),
                def_env: def_env.clone(),
                capture_mark: self.write_log.len(),
                heap_mut_mark: self.heap_mut_log.len(),
                contextual_sig: None,
                param_tys: sig.params.iter().map(|p| p.ty).collect(),
                rest_param_ty: sig.rest_param,
                expected_ret: None,
                loop_vars: self.active_loop_vars.clone(),
                this_ty: self.this_stack.last().copied(),
                class_nominal: None,
                super_parent: None,
                is_method: false,
                is_entrypoint: false,
                expected_throw: false,
                var_fn_binding: Some(binding),
                type_param_bounds: self.store.type_param_bounds_snapshot(),
            });
            frame.pending_var_fns.insert(binding, idx);
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::infer) fn queue_deferred_class_method(
        &mut self,
        func: &FunctionData,
        def_env: &FlowEnv,
        sig: &FnSig,
        this_ty: TypeId,
        class_nominal: crate::ty::NominalId,
        super_parent: Option<crate::ty::NominalId>,
        expected_ret: Option<TypeId>,
    ) {
        if self.suppress_diagnostics {
            return;
        }
        let captured: Vec<BindingId> = super::deps::collect_fn_deps(self.hir, func)
            .reads
            .into_iter()
            .filter(|b| self.is_uninit_placeholder(*b))
            .collect();
        if let Some(frame) = self.lifecycle_frames.last_mut() {
            frame.pre_init_captured.extend(captured);
            frame.deferred.push(DeferredClosure {
                expr_id: ExprId(0),
                func: func.clone(),
                def_env: def_env.clone(),
                capture_mark: self.write_log.len(),
                heap_mut_mark: self.heap_mut_log.len(),
                contextual_sig: None,
                param_tys: sig.params.iter().map(|p| p.ty).collect(),
                rest_param_ty: sig.rest_param,
                expected_ret,
                loop_vars: Vec::new(),
                this_ty: Some(this_ty),
                class_nominal: Some(class_nominal),
                super_parent,
                is_method: true,
                is_entrypoint: false,
                expected_throw: false,
                var_fn_binding: None,
                type_param_bounds: self.store.type_param_bounds_snapshot(),
            });
        }
    }
}

pub(in crate::infer) fn is_entrypoint_callback_call(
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

pub(in crate::infer) fn is_event_handler_prop(prop: &str) -> bool {
    prop.len() > 2 && prop.starts_with("on") && prop.as_bytes()[2].is_ascii_lowercase()
}

pub(in crate::infer) fn is_sync_callback_call(callee_prop: Option<&str>) -> bool {
    let Some(prop) = callee_prop else {
        return false;
    };
    matches!(
        prop,
        "map"
            | "filter"
            | "forEach"
            | "some"
            | "every"
            | "find"
            | "findIndex"
            | "findLast"
            | "findLastIndex"
            | "flatMap"
            | "reduce"
            | "reduceRight"
            | "sort"
            | "toSorted"
            | "replace"
            | "replaceAll"
            | "from"
            | "try"
            | "groupBy"
            | "getOrInsertComputed"
    )
}

pub(in crate::infer) fn extract_fn_param_sig_hint(ty: TypeId, store: &TypeStore) -> Option<FnSig> {
    match store.get(ty) {
        Ty::Callable(c) => c.call_sigs.first().cloned(),
        Ty::Union(members) => {
            let mut sigs = members.iter().filter_map(|&m| match store.get(m) {
                Ty::Callable(c) => c.call_sigs.first(),
                _ => None,
            });
            let first = sigs.next()?;
            if sigs.next().is_none() {
                Some(first.clone())
            } else {
                None
            }
        }
        _ => None,
    }
}
