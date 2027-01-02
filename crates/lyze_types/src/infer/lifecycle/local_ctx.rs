use lyze_hir::{BindingId, Expr, ExprId, Stmt, StmtId};

use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn is_closed_local_fn(&mut self, b: BindingId) -> bool {
        if self
            .jsdoc_map
            .get(&b)
            .is_some_and(|j| !j.templates.is_empty())
        {
            return false;
        }
        let Some(func) = self
            .lifecycle_frames
            .iter()
            .rev()
            .find_map(|f| f.fn_decls.get(&b).cloned())
        else {
            return false;
        };
        if !self.harvest_fn_this_props(&func).is_empty() {
            return false;
        }
        if self.options.export_top_level {
            let is_top_level_decl = self.hir.root_stmts.iter().any(|&sid| {
                matches!(
                    &self.hir.stmts[sid.0 as usize],
                    Stmt::FunctionDecl(f) if f.name == Some(b)
                )
            });
            if is_top_level_decl
                && self
                    .options
                    .html_dom
                    .as_ref()
                    .is_none_or(|d| d.has_later_scripts)
            {
                return false;
            }
        }
        if self.is_binding_exported(b) {
            return false;
        }
        let mut ref_ids = Vec::new();
        for (i, r) in self.hir.references.iter().enumerate() {
            if r.resolved == Some(b) {
                ref_ids.push(lyze_hir::RefId(i as u32));
            }
        }
        if ref_ids.is_empty() {
            return false;
        }
        let mut ok_refs = 0usize;
        for expr in &self.hir.exprs {
            if let Expr::Call { callee, args, .. } = expr {
                if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
                    && ref_ids.contains(&ref_id)
                {
                    ok_refs += 1;
                }
                for a in args {
                    if !a.is_spread()
                        && let Expr::Ident { ref_id } = self.hir.exprs[a.expr_id().0 as usize]
                        && ref_ids.contains(&ref_id)
                    {
                        ok_refs += 1;
                    }
                }
            }
        }
        ok_refs == ref_ids.len()
    }

    pub(in crate::infer) fn filter_contextual_callback_sig(
        &mut self,
        b: BindingId,
        sig: &FnSig,
    ) -> Option<FnSig> {
        let ref_count = self
            .hir
            .references
            .iter()
            .filter(|r| r.resolved == Some(b))
            .count();
        if ref_count != 1 {
            return None;
        }
        let mut any_informative = false;
        let mut filtered = sig.clone();
        for p in &mut filtered.params {
            let non_null = self.store.remove_nullish(p.ty);
            let is_empty_obj = matches!(
                self.store.get(non_null),
                Ty::Object(o)
                    if o.nominal.is_none()
                        && o.properties.is_empty()
                        && o.string_index.is_none()
                        && o.number_index.is_none()
            );
            if matches!(self.store.get(non_null), Ty::Unknown | Ty::Dynamic(_)) || is_empty_obj {
                p.ty = TypeStore::DYNAMIC_PARAM;
            } else {
                any_informative = true;
            }
        }
        any_informative.then_some(filtered)
    }

    fn is_binding_exported(&self, b: BindingId) -> bool {
        for &sid in &self.hir.root_stmts {
            if self.stmt_exports_binding(sid, b) {
                return true;
            }
        }
        false
    }

    fn stmt_exports_binding(&self, sid: StmtId, b: BindingId) -> bool {
        match &self.hir.stmts[sid.0 as usize] {
            Stmt::ExportNamed {
                specifiers, decl, ..
            } => {
                if specifiers.iter().any(|s| s.2 == Some(b)) {
                    return true;
                }
                if let Some(ds) = decl {
                    return matches!(
                        &self.hir.stmts[ds.0 as usize],
                        Stmt::FunctionDecl(f) if f.name == Some(b)
                    );
                }
                false
            }
            Stmt::ExportDefault { expr, decl } => {
                expr.is_some_and(|e| self.expr_is_binding(e, b))
                    || decl.is_some_and(|ds| {
                        matches!(
                            &self.hir.stmts[ds.0 as usize],
                            Stmt::FunctionDecl(f) if f.name == Some(b)
                        )
                    })
            }
            Stmt::Expr(e) => {
                if let Expr::Assign { target, value, .. } = &self.hir.exprs[e.0 as usize]
                    && self.expr_is_binding(*value, b)
                {
                    return match target {
                        lyze_hir::AssignTarget::Member { object, prop } => {
                            match &self.hir.exprs[object.0 as usize] {
                                Expr::Ident { ref_id } => {
                                    let name = self.hir.references[ref_id.0 as usize].name.as_ref();
                                    matches!(name, "window" | "globalThis" | "self" | "exports")
                                        || (name == "module" && prop.as_ref() == "exports")
                                }
                                Expr::Member {
                                    object: inner,
                                    prop: ip,
                                    ..
                                } => {
                                    ip.as_ref() == "exports"
                                        && matches!(
                                            &self.hir.exprs[inner.0 as usize],
                                            Expr::Ident { ref_id }
                                                if self.hir.references[ref_id.0 as usize].name.as_ref()
                                                    == "module"
                                        )
                                }
                                _ => false,
                            }
                        }
                        _ => false,
                    };
                }
                false
            }
            _ => false,
        }
    }

    fn expr_is_binding(&self, eid: ExprId, b: BindingId) -> bool {
        matches!(
            &self.hir.exprs[eid.0 as usize],
            Expr::Ident { ref_id } if self.hir.references[ref_id.0 as usize].resolved == Some(b)
        )
    }

    pub(in crate::infer) fn infer_frame_fn_decl_with_ctx(
        &mut self,
        b: BindingId,
        env: &mut FlowEnv,
        is_sync_setup: bool,
        contextual_sig: Option<&FnSig>,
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
        let fn_ty = self.infer_function(&func, env, contextual_sig, jsdoc);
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
    }

    pub(in crate::infer) fn specialize_closed_local_fns_on_drain(
        &mut self,
        frame: &super::LifecycleFrame,
        checked_fns: &mut std::collections::HashSet<BindingId>,
        env: &mut FlowEnv,
    ) {
        if self.options.strict {
            return;
        }
        let candidates: Vec<(
            BindingId,
            lyze_hir::FunctionData,
            Vec<super::LocalFnCallSite>,
        )> = frame
            .fn_order
            .iter()
            .filter_map(|&b| {
                if !checked_fns.contains(&b) || self.specialized_local_fns.contains(&b) {
                    return None;
                }
                let call_sites = self.local_fn_call_args.get(&b)?.clone();
                if call_sites.is_empty() {
                    return None;
                }
                let func = frame.fn_decls.get(&b)?.clone();
                Some((b, func, call_sites))
            })
            .collect();
        if candidates.is_empty() {
            return;
        }
        let temp_frame = super::LifecycleFrame {
            fn_decls: frame.fn_decls.clone(),
            fn_order: frame.fn_order.clone(),
            checked_fns: checked_fns.clone(),
            fn_writes: frame.fn_writes.clone(),
            deferred: Vec::new(),
            pending_var_fns: std::collections::HashMap::new(),
            drained_deferred: std::collections::HashSet::new(),
            pre_init_captured: frame.pre_init_captured.clone(),
            is_module_root: frame.is_module_root,
        };
        self.lifecycle_frames.push(temp_frame);
        for (b, func, call_sites) in candidates {
            if !self.is_closed_local_fn(b) {
                continue;
            }
            let total_non_self_refs = self
                .hir
                .references
                .iter()
                .filter(|r| r.resolved == Some(b))
                .count();
            if call_sites.len() != total_non_self_refs {
                continue;
            }
            let cur_ty = self
                .inferred_fn_tys
                .get(&b)
                .copied()
                .unwrap_or_else(|| env.get_binding(b));
            let Ty::Callable(c) = self.store.get(cur_ty).clone() else {
                continue;
            };
            if c.call_sigs.len() != 1 {
                continue;
            }
            let orig_sig = &c.call_sigs[0];
            if orig_sig.params.is_empty() {
                continue;
            }
            let has_cond_guard_hazard = func.body.iter().any(|&sid| {
                matches!(
                    &self.hir.stmts[sid.0 as usize],
                    Stmt::Try { .. } | Stmt::Switch { .. }
                ) || matches!(
                    &self.hir.stmts[sid.0 as usize],
                    Stmt::If { test, .. }
                        if matches!(&self.hir.exprs[test.0 as usize], Expr::Ident { .. })
                ) || matches!(
                    &self.hir.stmts[sid.0 as usize],
                    Stmt::Expr(e)
                        if matches!(&self.hir.exprs[e.0 as usize], Expr::Logical { .. })
                )
            });
            let mut needs_spec = false;
            let mut ctx_params: Vec<crate::ty::ParamTy> = orig_sig
                .params
                .iter()
                .map(|p| crate::ty::ParamTy {
                    name: p.name.clone(),
                    ty: TypeStore::DYNAMIC_PARAM,
                    optional: p.optional,
                })
                .collect();
            for (i, cp) in ctx_params.iter_mut().enumerate() {
                let is_open_structural_obj = matches!(
                    self.store.get(orig_sig.params[i].ty),
                    Ty::Object(o) if o.nominal.is_none() && o.open && !o.properties.is_empty()
                );
                let is_dyn = self.store.contains_dynamic_param(orig_sig.params[i].ty);
                let param_runtime_guarded = is_dyn
                    && func
                        .params
                        .get(i)
                        .and_then(|p| p.binding)
                        .is_some_and(|pb| {
                            super::local_ctx_ast::fn_runtime_guards_param(self.hir, &func, pb)
                        });
                if !is_open_structural_obj
                    && !(is_dyn && !has_cond_guard_hazard && !param_runtime_guarded)
                {
                    continue;
                }
                let has_default = func.params.get(i).is_some_and(|p| p.default.is_some());
                let mut homogeneous_ty: Option<TypeId> = None;
                let mut all_ok = true;
                for site in &call_sites {
                    let Some(&arg_ty) = site.args.get(i) else {
                        if !has_default {
                            all_ok = false;
                            break;
                        }
                        continue;
                    };
                    let widened = self.store.widen_union_literals(arg_ty);
                    if has_default && matches!(self.store.get(widened), Ty::Undefined) {
                        continue;
                    }
                    let non_null = self.store.remove_nullish(widened);
                    let is_empty_obj = matches!(
                        self.store.get(non_null),
                        Ty::Object(o)
                            if o.nominal.is_none()
                                && o.properties.is_empty()
                                && o.string_index.is_none()
                                && o.number_index.is_none()
                    );
                    if matches!(
                        self.store.get(widened),
                        Ty::Unknown | Ty::Dynamic(_) | Ty::Never | Ty::Union(_)
                    ) || self.store.is_nullable(widened)
                        || self.store.contains_type_param(widened)
                        || matches!(
                            self.store.get(widened),
                            Ty::Object(o) if o.nominal.is_none() && o.open
                        )
                        || (is_dyn
                            && super::local_ctx_ast::store_contains_unknown_or_dynamic(
                                &self.store,
                                widened,
                                0,
                            ))
                        || is_empty_obj
                    {
                        all_ok = false;
                        break;
                    }
                    match homogeneous_ty {
                        None => homogeneous_ty = Some(widened),
                        Some(prev) if prev == widened => {}
                        Some(_) => {
                            all_ok = false;
                            break;
                        }
                    }
                }
                if all_ok && let Some(chosen_ty) = homogeneous_ty {
                    if is_open_structural_obj {
                        let orig_p_ty = orig_sig.params[i].ty;
                        let compat_ty =
                            if orig_sig.tp_count > 0 && self.store.contains_type_param(orig_p_ty) {
                                let max_tp = orig_sig.tp_base.saturating_add(orig_sig.tp_count);
                                let mut subst: Vec<Option<TypeId>> = (0..max_tp as usize)
                                    .map(|idx| Some(self.store.intern(Ty::TypeParam(idx as u8))))
                                    .collect();
                                for idx in orig_sig.tp_base..max_tp {
                                    subst[idx as usize] = Some(TypeStore::UNKNOWN);
                                }
                                self.store.substitute_type_params(orig_p_ty, &subst)
                            } else {
                                orig_p_ty
                            };
                        if !self.store.is_assignable(chosen_ty, compat_ty) {
                            continue;
                        }
                    }
                    cp.ty = chosen_ty;
                    needs_spec = true;
                }
            }
            if !needs_spec {
                continue;
            }
            let mut ctx_sig =
                crate::ty::FnSig::simple(ctx_params, orig_sig.rest_param, TypeStore::UNKNOWN);
            ctx_sig.arity = crate::ty::ArityMode::PlainJs;
            let mut fn_exprs = std::collections::HashSet::new();
            let mut fn_bindings: std::collections::HashSet<BindingId> =
                func.params.iter().filter_map(|p| p.binding).collect();
            super::local_ctx_ast::collect_fn_body_ids(
                self.hir,
                &func,
                &mut fn_exprs,
                &mut fn_bindings,
            );
            self.diagnostics.retain(|d| {
                !fn_exprs.contains(&d.expr)
                    && !d.binding.is_some_and(|db| fn_bindings.contains(&db))
            });
            self.specialized_local_fns.insert(b);
            if let Some(tf) = self.lifecycle_frames.last_mut() {
                tf.checked_fns.remove(&b);
            }
            let mut spec_env = env.clone();
            let mut has_joined_outer_read = false;
            if let Some(first_site) = call_sites.first() {
                for &(read_b, _) in &first_site.outer_reads {
                    if (read_b.0 as usize) >= spec_env.bindings.len() {
                        continue;
                    }
                    let mut site_tys = Vec::with_capacity(call_sites.len());
                    let mut all_present = true;
                    for site in &call_sites {
                        if let Some(&(_, rty)) =
                            site.outer_reads.iter().find(|&&(rb, _)| rb == read_b)
                        {
                            site_tys.push(rty);
                        } else {
                            all_present = false;
                            break;
                        }
                    }
                    if all_present && !site_tys.is_empty() {
                        let joined = self.store.union(site_tys);
                        spec_env.set_binding(read_b, joined);
                        has_joined_outer_read = true;
                    }
                }
            }
            self.infer_frame_fn_decl_with_ctx(
                b,
                &mut spec_env,
                has_joined_outer_read,
                Some(&ctx_sig),
            );
            if let Some(&fn_ty) = self.inferred_fn_tys.get(&b) {
                env.set_binding(b, fn_ty);
            }
        }
        if let Some(tf) = self.lifecycle_frames.pop() {
            checked_fns.extend(tf.checked_fns);
        }
    }
}
