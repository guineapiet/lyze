use lyze_hir::{BindingId, Expr, ExprId, FunctionData, Stmt};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::summary::{ExportedFnSummary, SymNode};
use crate::ty::{PropTy, PropVisibility, Ty, TypeId, TypeStore};

pub(super) fn tp_bound_mask(base: u8, count: u8) -> u64 {
    let mut mask = 0u64;
    for offset in 0..count {
        let idx = base.saturating_add(offset);
        if idx < 64 {
            mask |= 1u64 << idx;
        }
    }
    mask
}

pub(super) fn generalize_demanded_object_fields(
    store: &mut TypeStore,
    obj_ty: TypeId,
    alloc_tp: &mut impl FnMut(&mut TypeStore) -> Option<TypeId>,
    extra_fields: &[Box<str>],
) -> Option<TypeId> {
    let Ty::Object(mut obj) = store.get(obj_ty).clone() else {
        return None;
    };
    if obj.nominal.is_some()
        || obj.string_index.is_some()
        || obj.number_index.is_some()
        || (obj.properties.is_empty() && extra_fields.is_empty())
    {
        return None;
    }
    let mut changed = false;
    for p in &mut obj.properties {
        if matches!(store.get(p.ty), Ty::Unknown | Ty::Dynamic(_))
            && let Some(tp) = alloc_tp(store)
        {
            p.ty = tp;
            changed = true;
        } else if let Ty::Callable(mut c) = store.get(p.ty).clone()
            && c.call_sigs.len() == 1
        {
            if matches!(store.get(c.call_sigs[0].ret), Ty::Unknown | Ty::Dynamic(_))
                && let Some(tp) = alloc_tp(store)
            {
                c.call_sigs[0].ret = tp;
                p.ty = store.callable(c);
                changed = true;
            } else if let Some(nested_ret) =
                generalize_demanded_object_fields(store, c.call_sigs[0].ret, alloc_tp, &[])
            {
                c.call_sigs[0].ret = nested_ret;
                p.ty = store.callable(c);
                changed = true;
            }
        }
    }
    for fname in extra_fields {
        if !obj
            .properties
            .iter()
            .any(|p| p.name.as_ref() == fname.as_ref())
            && let Some(tp) = alloc_tp(store)
        {
            obj.properties.push(PropTy {
                name: fname.clone(),
                ty: tp,
                optional: true,
                readonly: false,
                visibility: PropVisibility::Public,
            });
            changed = true;
        }
    }
    if changed {
        Some(store.intern(Ty::Object(obj)))
    } else {
        None
    }
}

pub(super) fn collect_accessed_object_props(
    hir: &lyze_hir::HirUnit,
    func: &FunctionData,
    target_binding: BindingId,
) -> Vec<Box<str>> {
    let mut props = Vec::new();
    let mut seen = FxHashSet::default();
    let mut visited = FxHashSet::default();
    for &sid in &func.body {
        walk_stmt_for_props(
            hir,
            sid,
            target_binding,
            &mut props,
            &mut seen,
            &mut visited,
        );
    }
    if let Some(eid) = func.expr_body {
        walk_expr_for_props(
            hir,
            eid,
            target_binding,
            &mut props,
            &mut seen,
            &mut visited,
        );
    }
    props
}

fn walk_stmt_for_props(
    hir: &lyze_hir::HirUnit,
    sid: lyze_hir::StmtId,
    target: BindingId,
    out: &mut Vec<Box<str>>,
    seen: &mut FxHashSet<Box<str>>,
    visited: &mut FxHashSet<ExprId>,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Throw(e) => {
            walk_expr_for_props(hir, *e, target, out, seen, visited);
        }
        Stmt::Block(ss) => {
            for &s in ss {
                walk_stmt_for_props(hir, s, target, out, seen, visited);
            }
        }
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(e) = d.init {
                    walk_expr_for_props(hir, e, target, out, seen, visited);
                }
            }
        }
        Stmt::If {
            test,
            consequent,
            alternate,
        } => {
            walk_expr_for_props(hir, *test, target, out, seen, visited);
            walk_stmt_for_props(hir, *consequent, target, out, seen, visited);
            if let Some(eb) = alternate {
                walk_stmt_for_props(hir, *eb, target, out, seen, visited);
            }
        }
        _ => {}
    }
}

fn walk_expr_for_props(
    hir: &lyze_hir::HirUnit,
    eid: ExprId,
    target: BindingId,
    out: &mut Vec<Box<str>>,
    seen: &mut FxHashSet<Box<str>>,
    visited: &mut FxHashSet<ExprId>,
) {
    if !visited.insert(eid) {
        return;
    }
    match &hir.exprs[eid.0 as usize] {
        Expr::Member { object, prop, .. } => {
            if let Expr::Ident { ref_id } = hir.exprs[object.0 as usize]
                && hir.references[ref_id.0 as usize].resolved == Some(target)
                && seen.insert(prop.clone())
            {
                out.push(prop.clone());
            }
            walk_expr_for_props(hir, *object, target, out, seen, visited);
        }
        Expr::Object(items) => {
            for item in items {
                match item {
                    lyze_hir::ObjectProp::Prop { value, .. }
                    | lyze_hir::ObjectProp::Spread(value) => {
                        walk_expr_for_props(hir, *value, target, out, seen, visited);
                    }
                    _ => {}
                }
            }
        }
        Expr::Array(items) => {
            for item in items {
                match item {
                    lyze_hir::ArrayItem::Expr(e) | lyze_hir::ArrayItem::Spread(e) => {
                        walk_expr_for_props(hir, *e, target, out, seen, visited);
                    }
                }
            }
        }
        Expr::Call { callee, args, .. } | Expr::New { callee, args } => {
            walk_expr_for_props(hir, *callee, target, out, seen, visited);
            for a in args {
                walk_expr_for_props(hir, a.expr_id(), target, out, seen, visited);
            }
        }
        Expr::Binary { left, right, .. } | Expr::Logical { left, right, .. } => {
            walk_expr_for_props(hir, *left, target, out, seen, visited);
            walk_expr_for_props(hir, *right, target, out, seen, visited);
        }
        Expr::Assign { value, .. } => {
            walk_expr_for_props(hir, *value, target, out, seen, visited);
        }
        Expr::Conditional {
            test,
            consequent,
            alternate,
        } => {
            walk_expr_for_props(hir, *test, target, out, seen, visited);
            walk_expr_for_props(hir, *consequent, target, out, seen, visited);
            walk_expr_for_props(hir, *alternate, target, out, seen, visited);
        }
        Expr::Unary { arg, .. } | Expr::Await(arg) => {
            walk_expr_for_props(hir, *arg, target, out, seen, visited);
        }
        Expr::Function(f) => {
            for &s in &f.body {
                walk_stmt_for_props(hir, s, target, out, seen, visited);
            }
            if let Some(e) = f.expr_body {
                walk_expr_for_props(hir, e, target, out, seen, visited);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn generalize_hof_callables(
    hir: &lyze_hir::HirUnit,
    func: &FunctionData,
    store: &mut TypeStore,
    params: &mut [crate::ty::ParamTy],
    eval_args: &mut [TypeId],
    ret: &mut TypeId,
    hof_callable_indices: &[usize],
    summary: Option<&ExportedFnSummary>,
    alloc_tp: &mut impl FnMut(&mut TypeStore) -> Option<TypeId>,
    any_allocated: &mut bool,
) {
    let mut hof_ret_tps: FxHashMap<usize, TypeId> = FxHashMap::default();
    if let Some(sum) = summary {
        let mut sym_tys: Vec<TypeId> = vec![TypeStore::UNKNOWN; sum.nodes.len()];
        for (nidx, node) in sum.nodes.iter().enumerate() {
            match node {
                SymNode::Param(pidx) => {
                    if let Some(&ty) = eval_args.get(*pidx as usize) {
                        sym_tys[nidx] = ty;
                    }
                }
                SymNode::Prop { base, key } => {
                    if let Some(&bty) = sym_tys.get(base.0 as usize)
                        && let Ty::Object(obj) = store.get(bty)
                        && let Some(p) = obj
                            .properties
                            .iter()
                            .find(|p| p.name.as_ref() == key.as_ref())
                    {
                        sym_tys[nidx] = p.ty;
                    }
                }
                SymNode::CallCallee {
                    callee_param: Some(cp),
                    args,
                    ..
                } if hof_callable_indices.contains(&(*cp as usize)) => {
                    let cp_idx = *cp as usize;
                    if let Ty::Callable(mut c) = store.get(params[cp_idx].ty).clone()
                        && c.call_sigs.len() == 1
                    {
                        let mut sig = c.call_sigs[0].clone();
                        let mut sig_changed = false;
                        for (ai, arg_sym) in args.iter().enumerate() {
                            let arg_ty = sym_tys
                                .get(arg_sym.0 as usize)
                                .copied()
                                .unwrap_or(TypeStore::UNKNOWN);
                            if let Some(sp) = sig.params.get_mut(ai)
                                && matches!(store.get(sp.ty), Ty::Never)
                                && !matches!(store.get(arg_ty), Ty::Unknown | Ty::Never)
                            {
                                sp.ty = arg_ty;
                                sig_changed = true;
                            }
                        }
                        let ret_tp = if let Some(&existing) = hof_ret_tps.get(&cp_idx) {
                            existing
                        } else if let Some(tp) = alloc_tp(store) {
                            *any_allocated = true;
                            hof_ret_tps.insert(cp_idx, tp);
                            sig.ret = tp;
                            sig_changed = true;
                            tp
                        } else {
                            TypeStore::UNKNOWN
                        };
                        sym_tys[nidx] = ret_tp;
                        if sig_changed {
                            c.call_sigs[0] = sig;
                            let updated = store.callable(c);
                            params[cp_idx].ty = updated;
                            eval_args[cp_idx] = updated;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut binding_to_param: FxHashMap<BindingId, usize> = FxHashMap::default();
    let mut binding_tys: FxHashMap<BindingId, TypeId> = FxHashMap::default();
    for (i, p) in func.params.iter().enumerate() {
        if let Some(b) = p.binding
            && i < eval_args.len()
        {
            binding_to_param.insert(b, i);
            binding_tys.insert(b, eval_args[i]);
        }
    }
    let mut visited = FxHashSet::default();
    let mut returned_fn_ty: Option<TypeId> = None;
    for &sid in &func.body {
        link_nested_hof_stmt(
            hir,
            sid,
            store,
            params,
            eval_args,
            hof_callable_indices,
            &binding_to_param,
            &mut binding_tys,
            &mut hof_ret_tps,
            &mut returned_fn_ty,
            alloc_tp,
            any_allocated,
            &mut visited,
        );
    }
    if let Some(eid) = func.expr_body {
        let rty = link_nested_hof_expr(
            hir,
            eid,
            store,
            params,
            eval_args,
            hof_callable_indices,
            &binding_to_param,
            &mut binding_tys,
            &mut hof_ret_tps,
            alloc_tp,
            any_allocated,
            &mut visited,
        );
        if matches!(store.get(rty), Ty::Callable(_)) && store.contains_type_param(rty) {
            returned_fn_ty = Some(rty);
        }
    }
    if let Some(rty) = returned_fn_ty
        && matches!(store.get(*ret), Ty::Callable(_))
    {
        *ret = rty;
    }

    for &cp_idx in hof_callable_indices {
        if cp_idx >= params.len() {
            continue;
        }
        if let Ty::Callable(mut c) = store.get(params[cp_idx].ty).clone()
            && c.call_sigs.len() == 1
        {
            let mut sig = c.call_sigs[0].clone();
            let mut changed = false;
            for sp in &mut sig.params {
                if matches!(store.get(sp.ty), Ty::Never)
                    && let Some(tp) = alloc_tp(store)
                {
                    *any_allocated = true;
                    sp.ty = tp;
                    changed = true;
                }
            }
            if changed {
                c.call_sigs[0] = sig;
                let updated = store.callable(c);
                params[cp_idx].ty = updated;
                eval_args[cp_idx] = updated;
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn link_nested_hof_stmt(
    hir: &lyze_hir::HirUnit,
    sid: lyze_hir::StmtId,
    store: &mut TypeStore,
    params: &mut [crate::ty::ParamTy],
    eval_args: &mut [TypeId],
    hof_indices: &[usize],
    b_to_p: &FxHashMap<BindingId, usize>,
    b_tys: &mut FxHashMap<BindingId, TypeId>,
    hof_rets: &mut FxHashMap<usize, TypeId>,
    returned_fn_ty: &mut Option<TypeId>,
    alloc_tp: &mut impl FnMut(&mut TypeStore) -> Option<TypeId>,
    any_allocated: &mut bool,
    visited: &mut FxHashSet<ExprId>,
) {
    match &hir.stmts[sid.0 as usize] {
        Stmt::Return(Some(e)) => {
            let rty = link_nested_hof_expr(
                hir,
                *e,
                store,
                params,
                eval_args,
                hof_indices,
                b_to_p,
                b_tys,
                hof_rets,
                alloc_tp,
                any_allocated,
                visited,
            );
            if matches!(store.get(rty), Ty::Callable(_)) && store.contains_type_param(rty) {
                *returned_fn_ty = Some(rty);
            }
        }
        Stmt::Expr(e) | Stmt::Throw(e) => {
            link_nested_hof_expr(
                hir,
                *e,
                store,
                params,
                eval_args,
                hof_indices,
                b_to_p,
                b_tys,
                hof_rets,
                alloc_tp,
                any_allocated,
                visited,
            );
        }
        Stmt::Block(ss) => {
            for &s in ss {
                link_nested_hof_stmt(
                    hir,
                    s,
                    store,
                    params,
                    eval_args,
                    hof_indices,
                    b_to_p,
                    b_tys,
                    hof_rets,
                    returned_fn_ty,
                    alloc_tp,
                    any_allocated,
                    visited,
                );
            }
        }
        Stmt::VarDecl { declarators, .. } => {
            for d in declarators {
                if let Some(e) = d.init {
                    link_nested_hof_expr(
                        hir,
                        e,
                        store,
                        params,
                        eval_args,
                        hof_indices,
                        b_to_p,
                        b_tys,
                        hof_rets,
                        alloc_tp,
                        any_allocated,
                        visited,
                    );
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn link_nested_hof_expr(
    hir: &lyze_hir::HirUnit,
    eid: ExprId,
    store: &mut TypeStore,
    params: &mut [crate::ty::ParamTy],
    eval_args: &mut [TypeId],
    hof_indices: &[usize],
    b_to_p: &FxHashMap<BindingId, usize>,
    b_tys: &mut FxHashMap<BindingId, TypeId>,
    hof_rets: &mut FxHashMap<usize, TypeId>,
    alloc_tp: &mut impl FnMut(&mut TypeStore) -> Option<TypeId>,
    any_allocated: &mut bool,
    visited: &mut FxHashSet<ExprId>,
) -> TypeId {
    if !visited.insert(eid) {
        return TypeStore::UNKNOWN;
    }
    match &hir.exprs[eid.0 as usize] {
        Expr::Ident { ref_id } => {
            if let Some(b) = hir.references[ref_id.0 as usize].resolved
                && let Some(&ty) = b_tys.get(&b)
            {
                return ty;
            }
            TypeStore::UNKNOWN
        }
        Expr::Member { object, prop, .. } => {
            let bty = link_nested_hof_expr(
                hir,
                *object,
                store,
                params,
                eval_args,
                hof_indices,
                b_to_p,
                b_tys,
                hof_rets,
                alloc_tp,
                any_allocated,
                visited,
            );
            if let Ty::Object(obj) = store.get(bty)
                && let Some(p) = obj
                    .properties
                    .iter()
                    .find(|p| p.name.as_ref() == prop.as_ref())
            {
                return p.ty;
            }
            TypeStore::UNKNOWN
        }
        Expr::Call { callee, args, .. } => {
            let arg_tys: Vec<TypeId> = args
                .iter()
                .map(|a| {
                    link_nested_hof_expr(
                        hir,
                        a.expr_id(),
                        store,
                        params,
                        eval_args,
                        hof_indices,
                        b_to_p,
                        b_tys,
                        hof_rets,
                        alloc_tp,
                        any_allocated,
                        visited,
                    )
                })
                .collect();
            if let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
                && let Some(b) = hir.references[ref_id.0 as usize].resolved
                && let Some(&cp_idx) = b_to_p.get(&b)
                && hof_indices.contains(&cp_idx)
                && let Ty::Callable(mut c) = store.get(params[cp_idx].ty).clone()
                && c.call_sigs.len() == 1
            {
                let mut sig = c.call_sigs[0].clone();
                let mut changed = false;
                for (ai, &at) in arg_tys.iter().enumerate() {
                    if let Some(sp) = sig.params.get_mut(ai)
                        && matches!(store.get(sp.ty), Ty::Never)
                        && !matches!(store.get(at), Ty::Unknown | Ty::Never)
                    {
                        sp.ty = at;
                        changed = true;
                    }
                }
                let ret_tp = if let Some(&existing) = hof_rets.get(&cp_idx) {
                    existing
                } else if let Some(tp) = alloc_tp(store) {
                    *any_allocated = true;
                    hof_rets.insert(cp_idx, tp);
                    sig.ret = tp;
                    changed = true;
                    tp
                } else {
                    TypeStore::UNKNOWN
                };
                if changed {
                    c.call_sigs[0] = sig;
                    let updated = store.callable(c);
                    params[cp_idx].ty = updated;
                    eval_args[cp_idx] = updated;
                }
                return ret_tp;
            }
            link_nested_hof_expr(
                hir,
                *callee,
                store,
                params,
                eval_args,
                hof_indices,
                b_to_p,
                b_tys,
                hof_rets,
                alloc_tp,
                any_allocated,
                visited,
            );
            TypeStore::UNKNOWN
        }
        Expr::Function(f) => {
            let mut fn_params = Vec::with_capacity(f.params.len());
            let mut saved = Vec::new();
            for (pi, p) in f.params.iter().enumerate() {
                let pty = if let Some(tp) = alloc_tp(store) {
                    *any_allocated = true;
                    tp
                } else {
                    TypeStore::UNKNOWN
                };
                if let Some(b) = p.binding {
                    let prev = b_tys.insert(b, pty);
                    saved.push((b, prev));
                }
                let pname = p
                    .binding
                    .map(|b| hir.bindings[b.0 as usize].name.clone())
                    .unwrap_or_else(|| format!("arg{pi}").into_boxed_str());
                fn_params.push(crate::ty::ParamTy {
                    name: pname,
                    ty: pty,
                    optional: p.default.is_some(),
                });
            }
            let mut inner_ret = TypeStore::UNKNOWN;
            let mut inner_returned_fn: Option<TypeId> = None;
            for &s in &f.body {
                if let Stmt::Return(Some(re)) = &hir.stmts[s.0 as usize] {
                    let rt = link_nested_hof_expr(
                        hir,
                        *re,
                        store,
                        params,
                        eval_args,
                        hof_indices,
                        b_to_p,
                        b_tys,
                        hof_rets,
                        alloc_tp,
                        any_allocated,
                        visited,
                    );
                    if !matches!(store.get(rt), Ty::Unknown) {
                        inner_ret = rt;
                    }
                } else {
                    link_nested_hof_stmt(
                        hir,
                        s,
                        store,
                        params,
                        eval_args,
                        hof_indices,
                        b_to_p,
                        b_tys,
                        hof_rets,
                        &mut inner_returned_fn,
                        alloc_tp,
                        any_allocated,
                        visited,
                    );
                }
            }
            if let Some(e) = f.expr_body {
                let rt = link_nested_hof_expr(
                    hir,
                    e,
                    store,
                    params,
                    eval_args,
                    hof_indices,
                    b_to_p,
                    b_tys,
                    hof_rets,
                    alloc_tp,
                    any_allocated,
                    visited,
                );
                if !matches!(store.get(rt), Ty::Unknown) {
                    inner_ret = rt;
                }
            }
            for (b, prev) in saved {
                if let Some(v) = prev {
                    b_tys.insert(b, v);
                } else {
                    b_tys.remove(&b);
                }
            }
            if !fn_params.is_empty() && !matches!(store.get(inner_ret), Ty::Unknown) {
                let sig = crate::ty::FnSig::simple(fn_params, None, inner_ret);
                store.function(sig)
            } else {
                TypeStore::UNKNOWN
            }
        }
        _ => TypeStore::UNKNOWN,
    }
}
