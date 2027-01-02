use lyze_hir::{BindingId, Expr, ExprId, FunctionData, Pattern, Stmt};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::summary::{ExportedFnSummary, eval_fn_summary};
use crate::ty::{ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore};

use super::super::InferCtx;
use super::param_demands::ParamDemandEntry;
use super::poly_hof::{
    collect_accessed_object_props, generalize_demanded_object_fields, generalize_hof_callables,
};
use super::poly_tp_remap::{collect_tp_order, remap_tp};

impl<'a> InferCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn generalize_polymorphic_fn_sig(
        &mut self,
        func: &FunctionData,
        params: &mut [ParamTy],
        rest_param: &mut Option<TypeId>,
        ret: &mut TypeId,
        summary: &mut Option<std::sync::Arc<ExportedFnSummary>>,
        entries: &[ParamDemandEntry],
        has_body_expected_ret: bool,
        base_tp: u8,
        reserved_prov: &[(BindingId, usize, u8)],
    ) -> (u8, u8) {
        if self.options.strict || has_body_expected_ret || func.params.len() > 16 || base_tp >= 200
        {
            return (0, 0);
        }
        let mut next_tp = reserved_prov
            .iter()
            .map(|&(_, _, tp)| tp.saturating_add(1))
            .max()
            .unwrap_or(base_tp)
            .max(base_tp)
            .max(max_tp_in_ty(&self.store, *ret, 0).map_or(base_tp, |m| m.saturating_add(1)));
        let mut alloc_tp = |store: &mut TypeStore| -> Option<TypeId> {
            if next_tp >= 250 {
                return None;
            }
            let id = store.intern(Ty::TypeParam(next_tp));
            next_tp += 1;
            Some(id)
        };

        let mut any_allocated = false;
        let mut eval_args: Vec<TypeId> = params.iter().map(|p| p.ty).collect();
        let mut hof_callable_indices: Vec<usize> = Vec::new();
        let mut hof_object_candidates: Vec<(usize, BindingId, TypeId)> = Vec::new();
        let mut generalized_bindings: Vec<(BindingId, TypeId)> = Vec::new();
        let mut prov_subst: FxHashMap<u8, TypeId> = FxHashMap::default();

        for (i, p) in func.params.iter().enumerate() {
            if p.is_rest || i >= params.len() {
                continue;
            }
            let p_ty = params[i].ty;
            let is_plain_dyn = p_ty == TypeStore::DYNAMIC_PARAM;
            let is_opt_dyn = matches!(
                self.store.get(p_ty),
                Ty::Union(ms) if ms.len() == 2
                    && ms.contains(&TypeStore::DYNAMIC_PARAM)
                    && ms.contains(&TypeStore::UNDEFINED)
            );
            if is_plain_dyn || is_opt_dyn {
                if let Some(b) = p.binding
                    && let Some(entry) = entries.iter().find(|e| e.binding == b)
                    && !entry.has_unguarded_dynamic_use
                    && entry.demanded_ty.is_none()
                    && let Some(tp) = alloc_tp(&mut self.store)
                {
                    any_allocated = true;
                    eval_args[i] = tp;
                    params[i].ty = if is_opt_dyn {
                        self.store.union([tp, TypeStore::UNDEFINED])
                    } else {
                        tp
                    };
                    generalized_bindings.push((b, params[i].ty));
                    if let Some(&(_, _, prov_tp)) = reserved_prov.iter().find(|(rb, _, _)| *rb == b)
                    {
                        prov_subst.insert(prov_tp, tp);
                    }
                } else if let Some(b) = p.binding
                    && let Some(&(_, _, prov_tp)) = reserved_prov.iter().find(|(rb, _, _)| *rb == b)
                {
                    prov_subst.insert(prov_tp, params[i].ty);
                }
                continue;
            }
            if p.binding.is_none()
                && let Some(ref pat) = p.pattern
                && matches!(
                    pat,
                    Pattern::Object { .. } | Pattern::Array { rest: None, .. }
                )
            {
                let param_entries: Vec<&ParamDemandEntry> =
                    entries.iter().filter(|e| e.param_idx == i).collect();
                if !param_entries.is_empty()
                    && param_entries.iter().all(|e| !e.has_unguarded_dynamic_use)
                {
                    let mut changed = false;
                    let gen_ty = generalize_nested_pattern(
                        &mut self.store,
                        pat,
                        p_ty,
                        &param_entries,
                        &mut alloc_tp,
                        &mut generalized_bindings,
                        &mut changed,
                        0,
                    );
                    if changed {
                        any_allocated = true;
                        params[i].ty = gen_ty;
                        eval_args[i] = gen_ty;
                    }
                }
                continue;
            }
            if let Ty::Callable(c) = self.store.get(p_ty)
                && c.call_sigs.len() == 1
                && matches!(self.store.get(c.call_sigs[0].ret), Ty::Unknown)
                && let Some(b) = p.binding
                && let Some(entry) = entries.iter().find(|e| e.binding == b)
                && !entry.has_unguarded_dynamic_use
            {
                hof_callable_indices.push(i);
                continue;
            }
            let non_null_obj = {
                let stripped = self.store.remove_nullish(p_ty);
                matches!(self.store.get(stripped), Ty::Object(_))
            };
            if non_null_obj
                && let Some(b) = p.binding
                && let Some(entry) = entries.iter().find(|e| e.binding == b)
                && !entry.has_unguarded_dynamic_use
            {
                hof_object_candidates.push((i, b, p_ty));
            }
        }

        if !hof_callable_indices.is_empty() {
            for (i, b, p_ty) in hof_object_candidates {
                let extra = collect_accessed_object_props(self.hir, func, b);
                if let Some(gen_obj) =
                    generalize_demanded_object_fields(&mut self.store, p_ty, &mut alloc_tp, &extra)
                {
                    any_allocated = true;
                    params[i].ty = gen_obj;
                    eval_args[i] = gen_obj;
                    generalized_bindings.push((b, gen_obj));
                    if let Some(&(_, _, prov_tp)) = reserved_prov.iter().find(|(rb, _, _)| *rb == b)
                    {
                        prov_subst.insert(prov_tp, gen_obj);
                    }
                }
            }
            generalize_hof_callables(
                self.hir,
                func,
                &mut self.store,
                params,
                &mut eval_args,
                ret,
                &hof_callable_indices,
                summary.as_deref(),
                &mut alloc_tp,
                &mut any_allocated,
            );
        } else if !hof_object_candidates.is_empty()
            && let Some(sum) = summary.as_deref()
            && !sum.has_opaque_return
        {
            let mut trial_eval_args = eval_args.clone();
            let mut trials: Vec<(usize, BindingId, TypeId, TypeId, bool)> = Vec::new();
            for (i, b, p_ty) in hof_object_candidates {
                let had_null = self.store.is_nullable(p_ty);
                let obj_only = if had_null {
                    self.store.remove_nullish(p_ty)
                } else {
                    p_ty
                };
                if let Some(gen_obj) =
                    generalize_demanded_object_fields(&mut self.store, obj_only, &mut alloc_tp, &[])
                {
                    trial_eval_args[i] = gen_obj;
                    trials.push((i, b, obj_only, gen_obj, had_null));
                }
            }
            if !trials.is_empty() {
                let trial_res = eval_fn_summary(&mut self.store, sum, &trial_eval_args, 0);
                if self.store.contains_type_param(trial_res.ret) {
                    let mut ret_tps = FxHashSet::default();
                    collect_tp_ids(&self.store, trial_res.ret, &mut ret_tps, 0);
                    for (i, b, orig_ty, gen_ty, had_null) in trials {
                        if let Ty::Object(mut obj) = self.store.get(gen_ty).clone()
                            && let Ty::Object(orig_obj) = self.store.get(orig_ty).clone()
                        {
                            let mut kept_any = false;
                            for (p, op) in obj.properties.iter_mut().zip(orig_obj.properties.iter())
                            {
                                let mut prop_tps = FxHashSet::default();
                                collect_tp_ids(&self.store, p.ty, &mut prop_tps, 0);
                                if !prop_tps.is_empty()
                                    && prop_tps.iter().all(|idx| ret_tps.contains(idx))
                                {
                                    kept_any = true;
                                } else {
                                    p.ty = op.ty;
                                }
                            }
                            if kept_any {
                                let final_obj_only = self.store.intern(Ty::Object(obj));
                                let final_obj = if had_null {
                                    self.store.union([final_obj_only, TypeStore::NULL])
                                } else {
                                    final_obj_only
                                };
                                any_allocated = true;
                                params[i].ty = final_obj;
                                eval_args[i] = final_obj;
                                generalized_bindings.push((b, final_obj));
                                if let Some(&(_, _, prov_tp)) =
                                    reserved_prov.iter().find(|(rb, _, _)| *rb == b)
                                {
                                    prov_subst.insert(prov_tp, final_obj);
                                }
                            }
                        }
                    }
                }
            }
        }

        for &(_, p_idx, prov_tp) in reserved_prov {
            if !prov_subst.contains_key(&prov_tp)
                && let Some(p) = params.get(p_idx)
            {
                prov_subst.insert(prov_tp, p.ty);
            }
        }
        if !prov_subst.is_empty() {
            let max_idx = prov_subst.keys().copied().max().unwrap_or(0).max(next_tp) as usize + 1;
            let mut subst: Vec<Option<TypeId>> = (0..max_idx)
                .map(|i| Some(self.store.intern(Ty::TypeParam(i as u8))))
                .collect();
            for (&k, &v) in &prov_subst {
                subst[k as usize] = Some(v);
            }
            if self.store.contains_type_param(*ret)
                && !(!hof_callable_indices.is_empty()
                    && matches!(self.store.get(*ret), Ty::Callable(_)))
            {
                *ret = self.store.substitute_type_params(*ret, &subst);
            }
            if let Some(sum) = summary.as_deref()
                && let Some(updated_sum) =
                    self.store.substitute_summary_const_type_params(sum, &subst)
            {
                *summary = Some(std::sync::Arc::new(updated_sum));
            }
        }

        if !any_allocated {
            return (0, 0);
        }

        if !func.is_generator
            && let Some(sum) = summary.as_deref()
            && !sum.has_opaque_return
            && !(matches!(self.store.get(*ret), Ty::Callable(_))
                && self.store.contains_type_param(*ret))
        {
            let eval_res = eval_fn_summary(&mut self.store, sum, &eval_args, 0);
            let mut ret_parts = Vec::new();
            if !matches!(self.store.get(eval_res.ret), Ty::Unknown | Ty::Never) {
                ret_parts.push(eval_res.ret);
            }
            for (i, p) in params.iter().enumerate() {
                if p.optional && i < eval_args.len() {
                    let mut undef_args = eval_args.clone();
                    undef_args[i] = TypeStore::UNDEFINED;
                    let undef_res = eval_fn_summary(&mut self.store, sum, &undef_args, 0);
                    if !matches!(self.store.get(undef_res.ret), Ty::Unknown | Ty::Never)
                        && !ret_parts.contains(&undef_res.ret)
                    {
                        ret_parts.push(undef_res.ret);
                    }
                }
            }
            let combined_ret = if ret_parts.is_empty() {
                eval_res.ret
            } else {
                self.store.union(ret_parts)
            };
            if !matches!(self.store.get(combined_ret), Ty::Unknown | Ty::Never)
                && (self.store.contains_type_param(combined_ret)
                    || !self.store.contains_epistemic_taint(combined_ret))
            {
                *ret = if func.is_async {
                    let inner = self.store.awaited(combined_ret);
                    self.store.promise(inner)
                } else {
                    combined_ret
                };
            }
        }

        let mut remap: FxHashMap<u8, u8> = FxHashMap::default();
        let mut seen: FxHashSet<TypeId> = FxHashSet::default();
        let mut canon_next = base_tp;
        for p in params.iter() {
            collect_tp_order(
                &self.store,
                p.ty,
                base_tp,
                0,
                &mut remap,
                &mut seen,
                &mut canon_next,
                0,
            );
        }
        if let Some(rp) = *rest_param {
            collect_tp_order(
                &self.store,
                rp,
                base_tp,
                0,
                &mut remap,
                &mut seen,
                &mut canon_next,
                0,
            );
        }
        collect_tp_order(
            &self.store,
            *ret,
            base_tp,
            0,
            &mut remap,
            &mut seen,
            &mut canon_next,
            0,
        );
        let quant = (base_tp, canon_next.saturating_sub(base_tp));
        if !remap.iter().all(|(k, v)| k == v) {
            for p in params.iter_mut() {
                p.ty = remap_tp(&mut self.store, p.ty, &remap, 0, 0);
            }
            if let Some(rp) = rest_param.as_mut() {
                *rp = remap_tp(&mut self.store, *rp, &remap, 0, 0);
            }
            *ret = remap_tp(&mut self.store, *ret, &remap, 0, 0);
            for (_, ty) in &mut generalized_bindings {
                *ty = remap_tp(&mut self.store, *ty, &remap, 0, 0);
            }
        }
        if !generalized_bindings.is_empty() {
            self.update_generalized_body_types(func, &generalized_bindings, *ret);
        }
        quant
    }

    fn update_generalized_body_types(
        &mut self,
        func: &FunctionData,
        generalized_bindings: &[(BindingId, TypeId)],
        final_ret: TypeId,
    ) {
        let mut bmap: FxHashMap<BindingId, TypeId> = FxHashMap::default();
        for &(b, ty) in generalized_bindings {
            bmap.insert(b, ty);
            if let Some(slot) = self.base_binding_types.get_mut(b.0 as usize)
                && is_dyn_param_or_opt(&self.store, *slot)
            {
                *slot = ty;
            }
            if let Some(slot) = self.init_binding_types.get_mut(b.0 as usize)
                && is_dyn_param_or_opt(&self.store, *slot)
            {
                *slot = ty;
            }
        }
        let mut seen_exprs = FxHashSet::default();
        let ret_is_clean = !self.store.contains_epistemic_taint(final_ret)
            && !matches!(
                self.store.get(final_ret),
                Ty::Unknown | Ty::Void | Ty::Never
            );
        if let Some(eb) = func.expr_body {
            self.rewrite_generalized_expr(eb, &bmap, &mut seen_exprs, 0);
            if ret_is_clean
                && matches!(
                    self.hir.exprs[eb.0 as usize],
                    Expr::Object(_) | Expr::Array(_)
                )
            {
                self.expr_types[eb.0 as usize] = final_ret;
            }
        }
        self.rewrite_generalized_stmts(
            &func.body,
            &bmap,
            ret_is_clean.then_some(final_ret),
            &mut seen_exprs,
            0,
        );
    }

    fn rewrite_generalized_stmts(
        &mut self,
        stmts: &[lyze_hir::StmtId],
        bmap: &FxHashMap<BindingId, TypeId>,
        clean_ret: Option<TypeId>,
        seen: &mut FxHashSet<ExprId>,
        depth: u8,
    ) {
        if depth > 12 {
            return;
        }
        for &sid in stmts {
            match self.hir.stmts[sid.0 as usize].clone() {
                Stmt::Return(Some(e)) => {
                    self.rewrite_generalized_expr(e, bmap, seen, depth + 1);
                    if let Some(ret_ty) = clean_ret
                        && matches!(
                            self.hir.exprs[e.0 as usize],
                            Expr::Object(_) | Expr::Array(_)
                        )
                    {
                        self.expr_types[e.0 as usize] = ret_ty;
                    }
                }
                Stmt::Expr(e) | Stmt::Throw(e) => {
                    self.rewrite_generalized_expr(e, bmap, seen, depth + 1);
                }
                Stmt::VarDecl { declarators, .. } => {
                    for d in declarators {
                        if let Some(init) = d.init {
                            self.rewrite_generalized_expr(init, bmap, seen, depth + 1);
                        }
                    }
                }
                Stmt::Block(inner) => {
                    self.rewrite_generalized_stmts(&inner, bmap, clean_ret, seen, depth + 1);
                }
                Stmt::If {
                    test,
                    consequent,
                    alternate,
                } => {
                    self.rewrite_generalized_expr(test, bmap, seen, depth + 1);
                    self.rewrite_generalized_stmts(&[consequent], bmap, clean_ret, seen, depth + 1);
                    if let Some(alt) = alternate {
                        self.rewrite_generalized_stmts(&[alt], bmap, clean_ret, seen, depth + 1);
                    }
                }
                _ => {}
            }
        }
    }

    fn rewrite_generalized_expr(
        &mut self,
        eid: ExprId,
        bmap: &FxHashMap<BindingId, TypeId>,
        seen: &mut FxHashSet<ExprId>,
        depth: u8,
    ) {
        if depth > 12 || !seen.insert(eid) {
            return;
        }
        match self.hir.exprs[eid.0 as usize].clone() {
            Expr::Ident { ref_id } => {
                if let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                    && let Some(&new_ty) = bmap.get(&b)
                    && let Some(slot) = self.expr_types.get_mut(eid.0 as usize)
                    && is_dyn_param_or_opt(&self.store, *slot)
                {
                    *slot = new_ty;
                }
            }
            Expr::Object(props) => {
                for p in props {
                    match p {
                        lyze_hir::ObjectProp::Prop { value, .. }
                        | lyze_hir::ObjectProp::Spread(value) => {
                            self.rewrite_generalized_expr(value, bmap, seen, depth + 1);
                        }
                        _ => {}
                    }
                }
            }
            Expr::Array(items) => {
                for item in items {
                    let (lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e)) = item;
                    self.rewrite_generalized_expr(e, bmap, seen, depth + 1);
                }
            }
            Expr::Unary { arg, .. } | Expr::Await(arg) => {
                self.rewrite_generalized_expr(arg, bmap, seen, depth + 1);
            }
            Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
                self.rewrite_generalized_expr(left, bmap, seen, depth + 1);
                self.rewrite_generalized_expr(right, bmap, seen, depth + 1);
            }
            Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                self.rewrite_generalized_expr(test, bmap, seen, depth + 1);
                self.rewrite_generalized_expr(consequent, bmap, seen, depth + 1);
                self.rewrite_generalized_expr(alternate, bmap, seen, depth + 1);
            }
            Expr::Function(inner) => {
                if let Some(eb) = inner.expr_body {
                    self.rewrite_generalized_expr(eb, bmap, seen, depth + 1);
                } else {
                    self.rewrite_generalized_stmts(&inner.body, bmap, None, seen, depth + 1);
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn generalize_nested_pattern(
    store: &mut TypeStore,
    pat: &Pattern,
    cur_ty: TypeId,
    entries: &[&ParamDemandEntry],
    alloc_tp: &mut impl FnMut(&mut TypeStore) -> Option<TypeId>,
    gen_bindings: &mut Vec<(BindingId, TypeId)>,
    changed: &mut bool,
    depth: u8,
) -> TypeId {
    if depth > 4 {
        return cur_ty;
    }
    match pat {
        Pattern::Ident(b) => {
            if let Some(entry) = entries.iter().find(|e| e.binding == *b) {
                if let Some(d) = entry.demanded_ty {
                    return d;
                }
                if !entry.has_unguarded_dynamic_use
                    && let Some(tp) = alloc_tp(store)
                {
                    *changed = true;
                    gen_bindings.push((*b, tp));
                    return tp;
                }
            }
            cur_ty
        }
        Pattern::Object { props, .. } => {
            let mut obj = match store.get(cur_ty).clone() {
                Ty::Object(o) if o.nominal.is_none() => o,
                _ => crate::ty::ObjectTy {
                    properties: Vec::new(),
                    string_index: None,
                    number_index: None,
                    nominal: None,
                    init_fields: Vec::new(),
                    open: false,
                    frozen: false,
                    null_proto: false,
                },
            };
            for (key, sub_pat, def) in props {
                let existing = obj.properties.iter().find(|p| &p.name == key).map(|p| p.ty);
                let sub_ty = generalize_nested_pattern(
                    store,
                    sub_pat,
                    existing.unwrap_or(TypeStore::UNKNOWN),
                    entries,
                    alloc_tp,
                    gen_bindings,
                    changed,
                    depth + 1,
                );
                if let Some(slot) = obj.properties.iter_mut().find(|p| &p.name == key) {
                    slot.ty = sub_ty;
                } else {
                    obj.properties.push(PropTy {
                        name: key.clone(),
                        ty: sub_ty,
                        optional: def.is_some(),
                        readonly: false,
                        visibility: PropVisibility::Public,
                    });
                }
            }
            obj.properties.sort_by(|a, b| a.name.cmp(&b.name));
            store.intern(Ty::Object(obj))
        }
        Pattern::Array {
            elements,
            rest: None,
        } if !elements.is_empty() => {
            let existing_slots: Vec<TypeId> = match store.get(cur_ty) {
                Ty::Tuple(ts) => ts.clone(),
                _ => Vec::new(),
            };
            let mut out = Vec::with_capacity(elements.len());
            for (idx, (elem_opt, _)) in elements.iter().enumerate() {
                let fallback = existing_slots
                    .get(idx)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                if let Some(sub_pat) = elem_opt {
                    out.push(generalize_nested_pattern(
                        store,
                        sub_pat,
                        fallback,
                        entries,
                        alloc_tp,
                        gen_bindings,
                        changed,
                        depth + 1,
                    ));
                } else if let Some(tp) = alloc_tp(store) {
                    *changed = true;
                    out.push(tp);
                } else {
                    out.push(fallback);
                }
            }
            store.intern(Ty::Tuple(out))
        }
        _ => cur_ty,
    }
}

fn collect_tp_ids(store: &TypeStore, ty: TypeId, out: &mut FxHashSet<u8>, depth: u8) {
    if depth > 6 {
        return;
    }
    match store.get(ty) {
        Ty::TypeParam(idx) => {
            out.insert(*idx);
        }
        Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => collect_tp_ids(store, *e, out, depth + 1),
        Ty::Map(k, v) => {
            collect_tp_ids(store, *k, out, depth + 1);
            collect_tp_ids(store, *v, out, depth + 1);
        }
        Ty::Tuple(ts) | Ty::Union(ts) => {
            for &t in ts {
                collect_tp_ids(store, t, out, depth + 1);
            }
        }
        Ty::Object(o) => {
            for p in &o.properties {
                collect_tp_ids(store, p.ty, out, depth + 1);
            }
        }
        Ty::Callable(c) => {
            for s in &c.call_sigs {
                for p in &s.params {
                    collect_tp_ids(store, p.ty, out, depth + 1);
                }
                if let Some(r) = s.rest_param {
                    collect_tp_ids(store, r, out, depth + 1);
                }
                collect_tp_ids(store, s.ret, out, depth + 1);
            }
        }
        _ => {}
    }
}

fn max_tp_in_ty(store: &TypeStore, ty: TypeId, depth: u8) -> Option<u8> {
    if depth > 6 {
        return None;
    }
    match store.get(ty) {
        Ty::TypeParam(idx) => Some(*idx),
        Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => max_tp_in_ty(store, *e, depth + 1),
        Ty::Map(k, v) => match (
            max_tp_in_ty(store, *k, depth + 1),
            max_tp_in_ty(store, *v, depth + 1),
        ) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        },
        Ty::Tuple(ts) | Ty::Union(ts) => ts
            .iter()
            .filter_map(|&t| max_tp_in_ty(store, t, depth + 1))
            .max(),
        Ty::Object(o) => o
            .properties
            .iter()
            .filter_map(|p| max_tp_in_ty(store, p.ty, depth + 1))
            .max(),
        Ty::Callable(c) => c
            .call_sigs
            .iter()
            .flat_map(|s| {
                s.params
                    .iter()
                    .map(|p| p.ty)
                    .chain(s.rest_param)
                    .chain(std::iter::once(s.ret))
            })
            .filter_map(|t| max_tp_in_ty(store, t, depth + 1))
            .max(),
        _ => None,
    }
}

fn is_dyn_param_or_opt(store: &TypeStore, ty: TypeId) -> bool {
    if ty == TypeStore::DYNAMIC_PARAM {
        return true;
    }
    matches!(
        store.get(ty),
        Ty::Union(ms)
            if ms.len() == 2
                && ms.contains(&TypeStore::DYNAMIC_PARAM)
                && ms.contains(&TypeStore::UNDEFINED)
    )
}
