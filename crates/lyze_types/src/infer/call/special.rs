use lyze_hir::{Expr, ExprId};

use crate::builtins::{abort_signal_with_reason, lookup_member_on_type};
use crate::domain::{NumDomain, SymbolDomain};
use crate::heap::{HeapFact, InstanceTypestate};
use crate::summary::{CallThrowInfo, ThrowState, eval_fn_summary};
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use crate::infer::narrow::NarrowTarget;
use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

pub(super) struct MethodTarget<'a> {
    pub callee: ExprId,
    pub receiver: ExprId,
    pub recv_ty: TypeId,
    pub prop: &'a str,
}

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_special_method(
        &mut self,
        expr_id: ExprId,
        target: MethodTarget<'_>,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let MethodTarget {
            callee,
            receiver,
            recv_ty,
            prop,
        } = target;
        if matches!(prop, "push" | "unshift")
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
        {
            if self.empty_arr_bindings.contains_key(&b) {
                if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                    return Some(TypeStore::NEVER);
                }
                let mut added = Vec::new();
                for &arg in args {
                    let at = self.infer_expr(arg, env, None);
                    added.push(self.store.widen_union_literals(at));
                }
                let merged_elem = if let Some(elems) = self.empty_arr_bindings.get_mut(&b) {
                    elems.extend(added);
                    let snapshot = elems.clone();
                    self.store.union(snapshot)
                } else {
                    TypeStore::NEVER
                };
                let new_arr = self.store.array(merged_elem);
                self.define_binding_both(env, b, new_arr);
                self.record_expr(receiver, new_arr);
                if let Some(alloc) = env.heap.binding_alloc(b) {
                    if let Some(HeapFact::Array(af)) = env.heap.get_mut(alloc) {
                        af.push(args.len());
                    }
                    self.bump_heap_rev(env, alloc);
                }
                if let Some(mty) = lookup_member_on_type(&mut self.store, new_arr, prop) {
                    self.record_expr(callee, mty);
                }
                return Some(TypeStore::NUMBER);
            }
            if let Ty::Array(elem_ty) = self.store.get(recv_ty).clone() {
                if self.check_frozen_mutation(expr_id, receiver, prop, env) {
                    return Some(TypeStore::NEVER);
                }
                let has_type_ann = self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some());
                let mut widened_args = Vec::with_capacity(args.len());
                for &arg in args {
                    let at = self.infer_expr(arg, env, None);
                    if has_type_ann {
                        if !self.store.is_assignable(at, elem_ty) {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                arg,
                                format!(
                                    "Argument of type `{}` is not assignable to parameter of type `{}`",
                                    self.store.display(at),
                                    self.store.display(elem_ty)
                                ),
                                None,
                            );
                        }
                    } else {
                        widened_args.push(self.store.widen_union_literals(at));
                    }
                }
                let mut final_arr = recv_ty;
                if !has_type_ann && !widened_args.is_empty() {
                    let mut elems = Vec::with_capacity(widened_args.len() + 1);
                    elems.push(elem_ty);
                    elems.extend(widened_args);
                    let merged_elem = self.store.union(elems);
                    if merged_elem != elem_ty {
                        final_arr = self.store.array(merged_elem);
                        self.define_binding_both(env, b, final_arr);
                        self.record_expr(receiver, final_arr);
                    }
                }
                if let Some(alloc) = env.heap.binding_alloc(b) {
                    if let Some(HeapFact::Array(af)) = env.heap.get_mut(alloc) {
                        af.push(args.len());
                    }
                    self.bump_heap_rev(env, alloc);
                }
                if let Some(mty) = lookup_member_on_type(&mut self.store, final_arr, prop) {
                    self.record_expr(callee, mty);
                }
                return Some(TypeStore::NUMBER);
            }
        }
        if let Some(heap_ret) =
            self.try_infer_heap_special_call(expr_id, callee, receiver, prop, args, env)
        {
            return Some(heap_ret);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "document"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "createElement" | "querySelector")
            && let Some(&arg0) = args.first()
            && let Expr::Str(tag) = self.hir.exprs[arg0.0 as usize].clone()
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            if let Some(elem_ty) =
                crate::stdlib_bridge::tag_name_element_type(&mut self.store, &tag)
            {
                if prop == "createElement" {
                    return Some(elem_ty);
                }
                return Some(self.store.union([elem_ty, TypeStore::NULL]));
            }
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Symbol"
            && prop == "for"
            && let Some(&arg0) = args.first()
        {
            let arg_ty = self.infer_expr(arg0, env, None);
            if let Ty::StringLiteral(key) = self.store.get(arg_ty).clone() {
                return Some(self.store.refined_symbol(SymbolDomain::Registered(key)));
            }
            return Some(TypeStore::SYMBOL);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Math"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
        {
            let mut arg_tys = Vec::with_capacity(args.len());
            for &arg in args {
                arg_tys.push(self.infer_expr(arg, env, None));
            }
            for (&arg_expr, &at) in args.iter().zip(arg_tys.iter()) {
                if !self.store.is_assignable(at, TypeStore::NUMBER) {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        arg_expr,
                        format!(
                            "Argument of type `{}` is not assignable to parameter of type `number`",
                            self.store.display(at)
                        ),
                        None,
                    );
                }
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let first_nd = arg_tys.first().and_then(|&t| self.store.as_num_domain(t));
            let res_nd = match (prop, first_nd) {
                ("floor", Some(nd)) => Some(nd.math_floor()),
                ("ceil", Some(nd)) => Some(nd.math_ceil()),
                ("trunc", Some(nd)) => Some(nd.math_trunc()),
                ("round", Some(nd)) => Some(nd.math_round()),
                ("abs", Some(nd)) => Some(nd.math_abs()),
                ("sqrt", Some(nd)) => Some(nd.math_sqrt()),
                ("min", Some(first)) => {
                    let mut acc = first;
                    for &at in arg_tys.iter().skip(1) {
                        if let Some(nd) = self.store.as_num_domain(at) {
                            acc = acc.math_min(&nd);
                        } else {
                            return Some(TypeStore::NUMBER);
                        }
                    }
                    Some(acc)
                }
                ("max", Some(first)) => {
                    let mut acc = first;
                    for &at in arg_tys.iter().skip(1) {
                        if let Some(nd) = self.store.as_num_domain(at) {
                            acc = acc.math_max(&nd);
                        } else {
                            return Some(TypeStore::NUMBER);
                        }
                    }
                    Some(acc)
                }
                _ => None,
            };
            if let Some(nd) = res_nd {
                return Some(self.store.refined_number(nd));
            }
            if prop == "random" {
                return Some(self.store.refined_number(NumDomain::unit_open_hi()));
            }
            return Some(TypeStore::NUMBER);
        }

        if matches!(prop, "trim" | "trimStart" | "trimEnd")
            && let Some(sd) = self.store.as_str_domain(recv_ty)
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let trimmed = sd.trim();
            return Some(self.store.refined_string(trimmed));
        }

        if matches!(
            self.store.get(recv_ty),
            Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_)
        ) && matches!(prop, "toFixed" | "toPrecision" | "toString")
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let arg_ty = args.first().map(|&a| self.infer_expr(a, env, None));
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            let arg_nd = arg_ty.and_then(|t| self.store.as_num_domain(t));
            if let Some(check) = crate::builtins::exceptions::check_number_range_method(
                prop,
                arg_nd,
                !args.is_empty(),
            ) {
                self.record_range_check(expr_id, check);
                if matches!(
                    check,
                    crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                ) {
                    return Some(TypeStore::NEVER);
                }
            }
            return Some(TypeStore::STRING);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "AbortSignal"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "timeout" | "abort" | "any")
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let mut arg_tys = Vec::with_capacity(args.len());
            for &arg in args {
                arg_tys.push(self.infer_expr(arg, env, None));
            }
            match prop {
                "timeout" => {
                    if let Some(nom) = self.store.nominal_by_name("TimeoutError")
                        && let Some(timeout_err) = self.store.nominal_instance_ty(nom)
                    {
                        return Some(abort_signal_with_reason(&mut self.store, timeout_err));
                    }
                }
                "abort" => {
                    let reason = match arg_tys.first().copied() {
                        None => None,
                        Some(r) if matches!(self.store.get(r), Ty::Undefined | Ty::Void) => None,
                        Some(r) => Some(r),
                    };
                    if let Some(r) = reason {
                        return Some(abort_signal_with_reason(&mut self.store, r));
                    }
                    if let Some(nom) = self.store.nominal_by_name("AbortError")
                        && let Some(abort_err) = self.store.nominal_instance_ty(nom)
                    {
                        return Some(abort_signal_with_reason(&mut self.store, abort_err));
                    }
                }
                "any" => {
                    if let Some(&signals_ty) = arg_tys.first() {
                        let items = match self.store.get(signals_ty).clone() {
                            Ty::Tuple(elems) => elems,
                            Ty::Array(elem) => match self.store.get(elem).clone() {
                                Ty::Union(members) => members,
                                _ => vec![elem],
                            },
                            _ => Vec::new(),
                        };
                        let mut reasons = Vec::new();
                        for item in items {
                            if let Some(r) = self.extract_signal_reason(item) {
                                reasons.push(r);
                            }
                        }
                        if !reasons.is_empty() {
                            let union_reason = self.store.union(reasons);
                            return Some(abort_signal_with_reason(&mut self.store, union_reason));
                        }
                    }
                    if let Some(nom) = self.store.nominal_by_name("AbortSignal")
                        && let Some(base) = self.store.nominal_instance_ty(nom)
                    {
                        return Some(base);
                    }
                }
                _ => {}
            }
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "Promise"
            && prop == "resolve"
        {
            let inner = if let Some(&arg0) = args.first() {
                let at = self.infer_expr(arg0, env, None);
                let widened = self.store.widen_union_literals(at);
                self.store.awaited(widened)
            } else {
                TypeStore::VOID
            };
            let ret = self.store.promise(inner);
            let fn_sig_ty = self
                .store
                .intern(Ty::Function(FnSig::simple(vec![], None, ret)));
            self.record_expr(callee, fn_sig_ty);
            return Some(ret);
        }

        if matches!(self.store.get(recv_ty), Ty::String | Ty::StringLiteral(_))
            && prop == "replace"
            && let Some(&search_expr) = args.first()
            && let Some(&cb_expr) = args.get(1)
            && let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone()
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let _ = self.infer_expr(search_expr, env, None);
            let ctx_sig = FnSig::simple(
                vec![ParamTy {
                    name: "match".into(),
                    ty: TypeStore::STRING,
                    optional: false,
                }],
                Some(TypeStore::ANY),
                TypeStore::STRING,
            );
            let cb_ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
            self.record_expr(cb_expr, cb_ty);
            return Some(TypeStore::STRING);
        }

        if let Ty::Array(elem_ty) = self.store.get(recv_ty).clone()
            && matches!(
                prop,
                "map"
                    | "filter"
                    | "forEach"
                    | "find"
                    | "findLast"
                    | "some"
                    | "every"
                    | "flatMap"
                    | "reduce"
            )
            && let Some(&cb_expr) = args.first()
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let ret = self.infer_array_hof(
                expr_id, receiver, recv_ty, elem_ty, prop, cb_expr, args, env,
            );
            return Some(ret);
        }

        if let Ty::Promise(inner_ty) = self.store.get(recv_ty).clone()
            && matches!(prop, "then" | "catch" | "finally")
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            let recv_rejects = self.lookup_expr_rejects(receiver);
            let mut out_rejects: Vec<TypeId> = Vec::new();
            let cb_ret = if let Some(&cb_expr) = args.first() {
                let cb_param_ty = if prop == "then" {
                    inner_ty
                } else {
                    TypeStore::UNKNOWN
                };
                let ctx_cb = self.store.intern(Ty::Function(FnSig::simple(
                    vec![ParamTy {
                        name: "value".into(),
                        ty: cb_param_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::ANY,
                )));
                let cb_ty = self.infer_expr(cb_expr, env, Some(ctx_cb));
                if let Ty::Function(sig) = self.store.get(cb_ty) {
                    out_rejects.extend(sig.throws.iter().copied());
                    out_rejects.extend(sig.rejects.iter().copied());
                    sig.ret
                } else {
                    TypeStore::UNKNOWN
                }
            } else {
                inner_ty
            };
            let has_on_rejected = if prop == "then"
                && let Some(&rej_expr) = args.get(1)
            {
                let reason_ty = if recv_rejects.is_empty() {
                    TypeStore::UNKNOWN
                } else {
                    self.store.union(recv_rejects.clone())
                };
                let ctx_rej = self.store.intern(Ty::Function(FnSig::simple(
                    vec![ParamTy {
                        name: "reason".into(),
                        ty: reason_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::ANY,
                )));
                let rej_ty = self.infer_expr(rej_expr, env, Some(ctx_rej));
                if let Ty::Function(sig) = self.store.get(rej_ty) {
                    out_rejects.extend(sig.throws.iter().copied());
                    out_rejects.extend(sig.rejects.iter().copied());
                }
                true
            } else {
                false
            };
            let propagates = prop == "finally" || (prop == "then" && !has_on_rejected);
            if propagates && !recv_rejects.is_empty() {
                out_rejects.extend(recv_rejects);
            }
            if !out_rejects.is_empty() {
                let deduped = self.dedup_types_by_name(out_rejects);
                self.expr_rejects.insert(expr_id, deduped);
            }
            let awaited_ret = if prop == "finally" {
                inner_ty
            } else {
                self.store.awaited(cb_ret)
            };
            return Some(self.store.promise(awaited_ret));
        }

        None
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_array_hof(
        &mut self,
        expr_id: ExprId,
        receiver: ExprId,
        arr_ty: TypeId,
        elem_ty: TypeId,
        prop: &str,
        cb_expr: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
        if prop == "reduce" {
            self.check_reduce_no_init(expr_id, receiver, args, env);
            let init_ty = args
                .get(1)
                .map(|&e| {
                    let t = self.infer_expr(e, env, None);
                    self.store.widen_union_literals(t)
                })
                .unwrap_or(elem_ty);
            let ctx_sig = FnSig::simple(
                vec![
                    ParamTy {
                        name: "acc".into(),
                        ty: init_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "value".into(),
                        ty: elem_ty,
                        optional: false,
                    },
                    ParamTy {
                        name: "index".into(),
                        ty: TypeStore::NUMBER,
                        optional: true,
                    },
                    ParamTy {
                        name: "array".into(),
                        ty: arr_ty,
                        optional: true,
                    },
                ],
                None,
                TypeStore::ANY,
            );
            let cb_ty = if let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone() {
                let ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
                self.record_expr(cb_expr, ty)
            } else {
                let ctx_cb = self.store.intern(Ty::Function(ctx_sig));
                self.infer_expr(cb_expr, env, Some(ctx_cb))
            };
            return match self.store.get(cb_ty) {
                Ty::Function(sig) => sig.ret,
                _ => init_ty,
            };
        }

        let ctx_sig = FnSig::simple(
            vec![
                ParamTy {
                    name: "value".into(),
                    ty: elem_ty,
                    optional: false,
                },
                ParamTy {
                    name: "index".into(),
                    ty: TypeStore::NUMBER,
                    optional: true,
                },
                ParamTy {
                    name: "array".into(),
                    ty: arr_ty,
                    optional: true,
                },
            ],
            None,
            TypeStore::ANY,
        );
        let cb_ty = if let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone() {
            let ty = self.infer_sync_callback(&func, env, Some(&ctx_sig));
            self.record_expr(cb_expr, ty)
        } else {
            let ctx_cb = self.store.intern(Ty::Function(ctx_sig));
            self.infer_expr(cb_expr, env, Some(ctx_cb))
        };
        let cb_ret = match self.store.get(cb_ty) {
            Ty::Function(sig) => sig.ret,
            _ => TypeStore::UNKNOWN,
        };
        match prop {
            "map" => {
                if let Some(alloc) = self.expr_alloc_id(receiver, env)
                    && let Some(HeapFact::Array(af)) = env.heap.get(alloc)
                {
                    self.pending_expr_fact = Some((expr_id, HeapFact::Array(af.mapped())));
                }
                self.store.array(cb_ret)
            }
            "flatMap" => match self.store.get(cb_ret).clone() {
                Ty::Array(inner) => self.store.array(inner),
                _ => self.store.array(cb_ret),
            },
            "filter" => {
                if let Some(alloc) = self.expr_alloc_id(receiver, env)
                    && let Some(HeapFact::Array(af)) = env.heap.get(alloc)
                {
                    self.pending_expr_fact = Some((expr_id, HeapFact::Array(af.filtered())));
                }
                self.store.array(elem_ty)
            }
            "forEach" => TypeStore::VOID,
            "find" | "findLast" => self.store.union([elem_ty, TypeStore::UNDEFINED]),
            "some" | "every" => TypeStore::BOOLEAN,
            _ => TypeStore::UNKNOWN,
        }
    }

    pub(in crate::infer) fn infer_new(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> TypeId {
        for &a in args {
            let _ = self.infer_expr(a, env, None);
        }
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize] {
            let (resolved, name) = {
                let r = &self.hir.references[ref_id.0 as usize];
                (r.resolved, r.name.clone())
            };
            if let Some(b) = resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
                let init_fields = self.class_init_fields.get(&b).cloned().unwrap_or_default();
                let _ = self.infer_expr(callee, env, None);
                self.pending_expr_fact = Some((
                    expr_id,
                    HeapFact::Instance(InstanceTypestate::new(name, init_fields)),
                ));
                return inst;
            }
            if resolved.is_none()
                && let Some(&inst) = self.builtins.ctor_instances.get(&name)
            {
                let _ = self.infer_expr(callee, env, None);
                if &*name == "Array" {
                    let arg_tys: Vec<TypeId> = args
                        .iter()
                        .map(|&a| self.expr_types[a.0 as usize])
                        .collect();
                    if let Some(check) =
                        crate::builtins::exceptions::check_new_array_len(&arg_tys, &self.store)
                    {
                        self.record_range_check(expr_id, check);
                        if matches!(
                            check,
                            crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                        ) {
                            return TypeStore::NEVER;
                        }
                    }
                }
                if let Some(&gty) = self.globals.get(&name) {
                    let throws = match self.store.get(gty) {
                        Ty::Function(sig) => Some(sig.throws.clone()),
                        Ty::Object(obj) => obj.ctor_sig.as_ref().map(|sig| sig.throws.clone()),
                        _ => None,
                    };
                    if let Some(throws) = throws
                        && !throws.is_empty()
                    {
                        self.record_declared_sync_throws(expr_id, &throws);
                    }
                }
                if let Some(fact) = self.alloc_new_collection(&name, args, env) {
                    self.pending_expr_fact = Some((expr_id, fact));
                }
                return inst;
            }
            if resolved.is_none()
                && let Some((gty, Some(inst))) = crate::stdlib_bridge::materialize_stdlib_global(
                    &mut self.store,
                    &name,
                    self.options.env,
                )
            {
                let throws = match self.store.get(gty) {
                    Ty::Function(sig) => Some(sig.throws.clone()),
                    Ty::Object(obj) => obj.ctor_sig.as_ref().map(|sig| sig.throws.clone()),
                    _ => None,
                };
                if let Some(throws) = throws
                    && !throws.is_empty()
                {
                    self.record_declared_sync_throws(expr_id, &throws);
                }
                self.globals.insert(name.clone(), gty);
                self.builtins.ctor_instances.insert(name, inst);
                self.record_expr(callee, gty);
                return inst;
            }
        }
        let callee_ty = self.infer_expr(callee, env, None);
        if self.store.is_gradual(callee_ty) {
            return callee_ty;
        }
        let ret = match self.store.get(callee_ty).clone() {
            Ty::Function(sig) => sig.ret,
            Ty::Object(obj) if obj.ctor_sig.is_some() => obj
                .ctor_sig
                .as_ref()
                .map_or(TypeStore::UNKNOWN, |sig| sig.ret),
            Ty::Unknown => TypeStore::UNKNOWN,
            _ => {
                self.emit(
                    TypeDiagCode::NotCallable,
                    expr_id,
                    format!(
                        "Type `{}` is not constructable",
                        self.store.display(callee_ty)
                    ),
                    None,
                );
                TypeStore::UNKNOWN
            }
        };
        if let Ty::Object(obj) = self.store.get(ret)
            && !obj.init_fields.is_empty()
        {
            let nom_name = obj
                .nominal
                .map(|n| Box::from(self.store.nominal_name(n)))
                .unwrap_or_else(|| Box::from("AnonymousClass"));
            let init_fields = obj.init_fields.iter().cloned().collect();
            self.pending_expr_fact = Some((
                expr_id,
                HeapFact::Instance(InstanceTypestate::new(nom_name, init_fields)),
            ));
        }
        ret
    }

    pub(in crate::infer) fn record_range_check(
        &mut self,
        expr_id: ExprId,
        check: crate::builtins::exceptions::RangeCheckResult,
    ) {
        use crate::builtins::exceptions::RangeCheckResult;
        match check {
            RangeCheckResult::NeverThrows => {
                self.call_throws.insert(expr_id, CallThrowInfo::Never);
            }
            RangeCheckResult::MayThrow(err_name) => {
                if let Some((frame, _)) = self.throws_stack.last_mut()
                    && let Some(nom) = self.store.nominal_by_name(err_name)
                    && let Some(inst) = self.store.nominal_instance_ty(nom)
                {
                    frame.push(inst);
                }
                self.call_throws
                    .insert(expr_id, CallThrowInfo::May(vec![Box::from(err_name)]));
                if self.should_emit_may_throw() {
                    self.emit(
                        TypeDiagCode::MayThrow,
                        expr_id,
                        format!("Call may throw `{err_name}`"),
                        Some(
                            "Guard the arguments before calling or wrap in `try { ... } catch`"
                                .to_string(),
                        ),
                    );
                }
            }
            RangeCheckResult::AlwaysThrows { err_name, msg } => {
                self.call_throws
                    .insert(expr_id, CallThrowInfo::Always(vec![Box::from(err_name)]));
                if !self.in_expected_throw {
                    self.emit(
                        TypeDiagCode::AlwaysThrows,
                        expr_id,
                        format!("Call always throws {err_name} (\"{msg}\")"),
                        None,
                    );
                }
            }
        }
    }

    pub(in crate::infer) fn should_emit_may_throw(&self) -> bool {
        self.in_try_catch_depth == 0
            && !self.in_expected_throw
            && (self.return_stack.is_empty() || self.in_entrypoint_callback)
    }

    pub(in crate::infer) fn emit_may_throw(
        &mut self,
        expr_id: ExprId,
        errs: &[crate::summary::ErrShape],
    ) {
        if !self.should_emit_may_throw() || errs.is_empty() {
            return;
        }
        let mut names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
        names.sort();
        names.dedup();
        self.emit(
            TypeDiagCode::MayThrow,
            expr_id,
            format!("Call may throw `{}`", names.join(" | ")),
            Some("Guard the arguments before calling or wrap in `try { ... } catch`".to_string()),
        );
    }

    pub(super) fn eval_fn_summary_call(
        &mut self,
        expr_id: ExprId,
        sig: &FnSig,
        args: &[ExprId],
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let summary = sig.summary.as_ref()?;
        let eval_res = eval_fn_summary(&mut self.store, summary, arg_tys, 0);
        let info = CallThrowInfo::from_state(&eval_res.throw_state);
        self.call_throws.insert(expr_id, info);
        match &eval_res.throw_state {
            ThrowState::Always(errs) => {
                let err_names: Vec<&str> = errs.iter().map(|e| e.display_name()).collect();
                let msg_hint = self.lookup_throw_message(expr_id, err_names.first().copied());
                if !self.in_expected_throw {
                    let label = if let Some(m) = msg_hint {
                        format!("Call always throws {} (\"{}\")", err_names.join(" | "), m)
                    } else {
                        format!("Call always throws {}", err_names.join(" | "))
                    };
                    self.emit(TypeDiagCode::AlwaysThrows, expr_id, label, None);
                }
                return Some(TypeStore::NEVER);
            }
            ThrowState::May(errs) => {
                if let Some((frame, _)) = self.throws_stack.last_mut() {
                    for e in errs {
                        if let Some(nom) = self.store.nominal_by_name(e.display_name())
                            && let Some(inst) = self.store.nominal_instance_ty(nom)
                        {
                            frame.push(inst);
                        }
                    }
                }
                self.emit_may_throw(expr_id, &eval_res.domain_throws);
            }
            ThrowState::Never => {}
        }
        for (pidx, atom) in eval_res.post_narrowings {
            if let Some(&arg_expr) = args.get(pidx)
                && let Some(target) = self.extract_binding_or_member(arg_expr)
            {
                let target: NarrowTarget = target;
                self.apply_guard_atom_narrowing(&target, &atom, env);
            }
        }
        if !matches!(self.store.get(eval_res.ret), Ty::Unknown)
            && (!matches!(self.store.get(eval_res.ret), Ty::Void)
                || matches!(self.store.get(sig.ret), Ty::Void | Ty::Unknown))
        {
            return Some(eval_res.ret);
        }
        None
    }
}
