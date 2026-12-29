use lyze_hir::{Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::domain::{NumDomain, SymbolDomain};
use crate::summary::{CallThrowInfo, ThrowState, eval_fn_summary};
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::narrow::NarrowTarget;
use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_member(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let Some(NarrowTarget::Binding(b)) = self.extract_binding_or_member(object)
            && let Some(narrowed) = env.get_member(b, prop)
        {
            let _ = self.infer_expr(object, env, None);
            return narrowed;
        }

        let obj_ty = self.infer_expr(object, env, None);
        if self.store.is_gradual(obj_ty) {
            return obj_ty;
        }
        if matches!(self.store.get(obj_ty), Ty::Unknown) && !self.options.strict {
            return TypeStore::UNKNOWN;
        }

        if optional {
            if self.store.is_nullable(obj_ty) {
                let non_null = self.store.remove_nullish(obj_ty);
                if matches!(self.store.get(non_null), Ty::Never) {
                    return TypeStore::UNDEFINED;
                }
                let inner = self.lookup_member_union(expr_id, non_null, prop, true);
                return self.store.union([inner, TypeStore::UNDEFINED]);
            }
            return self.lookup_member_union(expr_id, obj_ty, prop, true);
        }

        if self.is_strict_nullish_deref(obj_ty) {
            self.emit(
                TypeDiagCode::NullableAccess,
                object,
                format!("Object is possibly `{}`", self.store.display(obj_ty)),
                Some("Narrow with a null check or use optional chaining `?.`".to_string()),
            );
            let non_null = self.store.remove_nullish(obj_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::ERROR;
            }
            return self.lookup_member_union(expr_id, non_null, prop, false);
        }

        self.lookup_member_union(expr_id, obj_ty, prop, false)
    }

    pub(super) fn is_strict_nullish_deref(&self, ty: TypeId) -> bool {
        if !self.store.is_nullable(ty) {
            return false;
        }
        match self.store.get(ty) {
            Ty::Null | Ty::Undefined => true,
            Ty::Union(members) => members
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Null | Ty::Undefined)),
            _ => false,
        }
    }

    fn lookup_member_union(
        &mut self,
        expr_id: ExprId,
        ty: TypeId,
        prop: &str,
        suppress_missing: bool,
    ) -> TypeId {
        if let Ty::Union(members) = self.store.get(ty).clone() {
            let mut results = Vec::new();
            let mut any_missing = false;
            for m in members {
                if let Some(pt) = lookup_member_on_type(&mut self.store, m, prop) {
                    results.push(pt);
                } else {
                    any_missing = true;
                }
            }
            if !results.is_empty() {
                if any_missing && !suppress_missing && self.options.strict {
                    self.emit(
                        TypeDiagCode::PropertyNotFound,
                        expr_id,
                        format!(
                            "Property `{prop}` does not exist on all members of `{}`",
                            self.store.display(ty)
                        ),
                        None,
                    );
                }
                return self.store.union(results);
            }
        }

        if let Some(pt) = lookup_member_on_type(&mut self.store, ty, prop) {
            pt
        } else {
            if !suppress_missing && !matches!(self.store.get(ty), Ty::Never | Ty::Error) {
                self.emit(
                    TypeDiagCode::PropertyNotFound,
                    expr_id,
                    format!(
                        "Property `{prop}` does not exist on type `{}`",
                        self.store.display(ty)
                    ),
                    None,
                );
            }
            TypeStore::UNKNOWN
        }
    }

    pub(super) fn infer_index_access(
        &mut self,
        obj_ty: TypeId,
        idx_ty: TypeId,
        idx_expr: ExprId,
    ) -> TypeId {
        match self.store.get(obj_ty).clone() {
            Ty::Array(elem) => {
                if self.options.strict {
                    self.store.union([elem, TypeStore::UNDEFINED])
                } else {
                    elem
                }
            }
            Ty::Tuple(items) => {
                if let Expr::Number(bits) = self.hir.exprs[idx_expr.0 as usize] {
                    let i = f64::from_bits(bits);
                    if i >= 0.0 && i.fract() == 0.0 && (i as usize) < items.len() {
                        return items[i as usize];
                    }
                }
                self.store.union(items)
            }
            Ty::String | Ty::StringLiteral(_) => TypeStore::STRING,
            Ty::Object(obj) => {
                if let Ty::StringLiteral(key) = self.store.get(idx_ty)
                    && let Some(p) = obj.properties.iter().find(|p| p.name == *key)
                {
                    return p.ty;
                }
                obj.index_signature.unwrap_or(TypeStore::UNKNOWN)
            }
            Ty::Any | Ty::Dynamic(_) | Ty::Error => obj_ty,
            _ => TypeStore::UNKNOWN,
        }
    }

    pub(super) fn infer_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[ExprId],
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let Expr::Member {
            object: receiver,
            prop,
            optional: mem_opt,
        } = self.hir.exprs[callee.0 as usize].clone()
            && let Some(special_ret) =
                self.try_infer_special_method(expr_id, callee, receiver, &prop, args, env)
        {
            return if mem_opt && self.store.is_nullable(self.expr_types[receiver.0 as usize]) {
                self.store.union([special_ret, TypeStore::UNDEFINED])
            } else {
                special_ret
            };
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
        {
            let name = self.hir.references[ref_id.0 as usize].name.clone();
            if &*name == "Symbol" {
                let id = self.next_symbol_id;
                self.next_symbol_id = self.next_symbol_id.wrapping_add(1);
                for &arg in args {
                    let _ = self.infer_expr(arg, env, None);
                }
                return self.store.refined_symbol(SymbolDomain::Unique(id));
            }
            if matches!(&*name, "Number" | "parseInt") {
                if let Some(&arg0) = args.first() {
                    let arg_ty = self.infer_expr(arg0, env, None);
                    for &extra in args.iter().skip(1) {
                        let _ = self.infer_expr(extra, env, None);
                    }
                    if let Some(sd) = self.store.as_str_domain(arg_ty) {
                        return self.store.refined_number(sd.to_number_domain());
                    }
                    if let Some(nd) = self.store.as_num_domain(arg_ty) {
                        return self.store.refined_number(nd);
                    }
                    return self.store.refined_number(NumDomain::top_explicit_nan());
                }
                return self.store.number_lit(0.0f64.to_bits());
            }
        }

        let allow_fewer_args = !self.options.strict && self.is_unannotated_user_callee(callee);
        let callee_ty = if let Expr::Function(func) = self.hir.exprs[callee.0 as usize].clone() {
            let ty = self.infer_sync_callback(&func, env, None);
            self.record_expr(callee, ty)
        } else {
            self.infer_expr(callee, env, None)
        };
        let (callee_prop, callee_name) = match &self.hir.exprs[callee.0 as usize] {
            Expr::Member { prop, .. } => (Some(prop.as_ref()), None),
            Expr::Ident { ref_id } => (
                None,
                Some(self.hir.references[ref_id.0 as usize].name.as_ref()),
            ),
            _ => (None, None),
        };
        let is_deferred_call = super::temporal::is_deferred_callback_call(callee_prop, callee_name);
        if optional && self.store.is_nullable(callee_ty) {
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            let inner = self.check_and_call(
                expr_id,
                callee,
                non_null,
                args,
                allow_fewer_args,
                is_deferred_call,
                env,
            );
            return self.store.union([inner, TypeStore::UNDEFINED]);
        }
        if !optional && self.is_strict_nullish_deref(callee_ty) {
            self.emit(
                TypeDiagCode::NullableAccess,
                callee,
                format!("Value is possibly `{}`", self.store.display(callee_ty)),
                Some("Check for null/undefined before calling or use `?.()`".to_string()),
            );
            let non_null = self.store.remove_nullish(callee_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return TypeStore::UNDEFINED;
            }
            return self.check_and_call(
                expr_id,
                callee,
                non_null,
                args,
                allow_fewer_args,
                is_deferred_call,
                env,
            );
        }
        self.check_and_call(
            expr_id,
            callee,
            callee_ty,
            args,
            allow_fewer_args,
            is_deferred_call,
            env,
        )
    }

    fn is_unannotated_user_callee(&self, callee: ExprId) -> bool {
        if let Expr::Ident { ref_id } = self.hir.exprs[callee.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
        {
            return self.unannotated_fn_bindings.contains(&b);
        }
        false
    }

    fn try_infer_special_method(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        receiver: ExprId,
        prop: &str,
        args: &[ExprId],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let recv_ty = self.infer_expr(receiver, env, None);
        if matches!(prop, "push" | "unshift")
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && self.empty_arr_bindings.contains_key(&b)
        {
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
                if let Some(crate::heap::HeapFact::Array(af)) = env.heap.get_mut(alloc) {
                    af.push(args.len());
                }
                env.heap.bump_rev(alloc);
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, new_arr, prop) {
                self.record_expr(callee, mty);
            }
            return Some(TypeStore::NUMBER);
        }
        if let Some(heap_ret) =
            self.try_infer_heap_special_call(expr_id, callee, receiver, prop, args, env)
        {
            return Some(heap_ret);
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
            && matches!(prop, "then" | "catch")
            && let Some(&cb_expr) = args.first()
        {
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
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
            let cb_ret = match self.store.get(cb_ty) {
                Ty::Function(sig) => sig.ret,
                _ => TypeStore::UNKNOWN,
            };
            let awaited_ret = self.store.awaited(cb_ret);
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
                    && let Some(crate::heap::HeapFact::Array(af)) = env.heap.get(alloc)
                {
                    self.pending_expr_fact =
                        Some((expr_id, crate::heap::HeapFact::Array(af.mapped())));
                }
                self.store.array(cb_ret)
            }
            "flatMap" => match self.store.get(cb_ret).clone() {
                Ty::Array(inner) => self.store.array(inner),
                _ => self.store.array(cb_ret),
            },
            "filter" => {
                if let Some(alloc) = self.expr_alloc_id(receiver, env)
                    && let Some(crate::heap::HeapFact::Array(af)) = env.heap.get(alloc)
                {
                    self.pending_expr_fact =
                        Some((expr_id, crate::heap::HeapFact::Array(af.filtered())));
                }
                self.store.array(elem_ty)
            }
            "forEach" => TypeStore::VOID,
            "find" | "findLast" => self.store.union([elem_ty, TypeStore::UNDEFINED]),
            "some" | "every" => TypeStore::BOOLEAN,
            _ => TypeStore::UNKNOWN,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_and_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        callee_ty: TypeId,
        args: &[ExprId],
        allow_fewer_args: bool,
        is_deferred_call: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if self.store.is_gradual(callee_ty) {
            for &a in args {
                if is_deferred_call
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ty = self.infer_deferred_callback(a, &func, env, None);
                    self.record_expr(a, ty);
                } else {
                    let _ = self.infer_expr(a, env, None);
                }
            }
            self.apply_reentrancy_widening_on_call(callee, args, None, env);
            return callee_ty;
        }
        if matches!(self.store.get(callee_ty), Ty::Unknown) {
            for &a in args {
                if is_deferred_call
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ty = self.infer_deferred_callback(a, &func, env, None);
                    self.record_expr(a, ty);
                } else {
                    let _ = self.infer_expr(a, env, None);
                }
            }
            self.apply_reentrancy_widening_on_call(callee, args, None, env);
            return TypeStore::UNKNOWN;
        }

        match self.store.get(callee_ty).clone() {
            Ty::Function(sig) => {
                let is_expected_throw = self.is_expected_throw_call(expr_id);
                let prev_exp = self.in_expected_throw;
                if is_expected_throw {
                    self.in_expected_throw = true;
                }
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| {
                        let ctx = sig.params.get(i).map(|p| p.ty).or(sig.rest_param);
                        if is_deferred_call
                            && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                        {
                            let ctx_sig = ctx.and_then(|c| {
                                super::temporal::extract_fn_param_sig_hint(c, &self.store)
                            });
                            let ty = self.infer_deferred_callback(a, &func, env, ctx_sig.as_ref());
                            return self.record_expr(a, ty);
                        }
                        self.infer_expr(a, env, ctx)
                    })
                    .collect();
                self.in_expected_throw = prev_exp;
                self.check_call_sig(expr_id, &sig, args, &arg_tys, allow_fewer_args);
                self.apply_reentrancy_widening_on_call(callee, args, Some(&sig), env);
                if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
                    && let Some(ret) =
                        self.apply_method_call_with_typestate(expr_id, recv, &sig, &arg_tys, env)
                {
                    return ret;
                }
                if let Some(summary) = &sig.summary {
                    let eval_res = eval_fn_summary(&mut self.store, summary, &arg_tys, 0);
                    let info = CallThrowInfo::from_state(&eval_res.throw_state);
                    self.call_throws.insert(expr_id, info);
                    match &eval_res.throw_state {
                        ThrowState::Always(errs) => {
                            let err_names: Vec<&str> =
                                errs.iter().map(|e| e.display_name()).collect();
                            let msg_hint =
                                self.lookup_throw_message(expr_id, err_names.first().copied());
                            if !self.in_expected_throw {
                                let label = if let Some(m) = msg_hint {
                                    format!(
                                        "Call always throws {} (\"{}\")",
                                        err_names.join(" | "),
                                        m
                                    )
                                } else {
                                    format!("Call always throws {}", err_names.join(" | "))
                                };
                                self.emit(TypeDiagCode::AlwaysThrows, expr_id, label, None);
                            }
                            return TypeStore::NEVER;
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
                        }
                        ThrowState::Never => {}
                    }
                    for (pidx, atom) in eval_res.post_narrowings {
                        if let Some(&arg_expr) = args.get(pidx)
                            && let Some(target) = self.extract_binding_or_member(arg_expr)
                        {
                            self.apply_guard_atom_narrowing(&target, &atom, env);
                        }
                    }
                    if !matches!(self.store.get(eval_res.ret), Ty::Unknown)
                        && (!matches!(self.store.get(eval_res.ret), Ty::Void)
                            || matches!(self.store.get(sig.ret), Ty::Void | Ty::Unknown))
                    {
                        return eval_res.ret;
                    }
                }
                sig.ret
            }
            Ty::Overloaded(sigs) => {
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .map(|&a| {
                        if is_deferred_call
                            && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                        {
                            let ty = self.infer_deferred_callback(a, &func, env, None);
                            return self.record_expr(a, ty);
                        }
                        self.infer_expr(a, env, None)
                    })
                    .collect();
                self.apply_reentrancy_widening_on_call(callee, args, None, env);
                for sig in &sigs {
                    if self.sig_matches_args(sig, &arg_tys) {
                        return sig.ret;
                    }
                }
                if let Some(last) = sigs.last() {
                    last.ret
                } else {
                    TypeStore::UNKNOWN
                }
            }
            Ty::Union(members) => {
                let active: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.store.get(m), Ty::Never))
                    .collect();
                if active.is_empty() {
                    return TypeStore::NEVER;
                }
                let all_callable = active.iter().all(|&m| {
                    matches!(
                        self.store.get(m),
                        Ty::Function(_) | Ty::Overloaded(_) | Ty::Any | Ty::Dynamic(_) | Ty::Error
                    ) || (!self.options.strict && matches!(self.store.get(m), Ty::Unknown))
                });
                if !all_callable {
                    for &a in args {
                        let _ = self.infer_expr(a, env, None);
                    }
                    self.emit(
                        TypeDiagCode::NotCallable,
                        expr_id,
                        format!("Type `{}` is not callable", self.store.display(callee_ty)),
                        None,
                    );
                    return TypeStore::UNKNOWN;
                }
                let fn_sigs: Vec<FnSig> = active
                    .iter()
                    .filter_map(|&m| match self.store.get(m) {
                        Ty::Function(sig) => Some(sig.clone()),
                        _ => None,
                    })
                    .collect();
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| {
                        let ctx_parts: Vec<TypeId> = fn_sigs
                            .iter()
                            .filter_map(|sig| sig.params.get(i).map(|p| p.ty).or(sig.rest_param))
                            .collect();
                        let ctx = if ctx_parts.is_empty() {
                            None
                        } else {
                            Some(self.store.union(ctx_parts))
                        };
                        self.infer_expr(a, env, ctx)
                    })
                    .collect();
                let mut return_types = Vec::with_capacity(active.len());
                let single_fn = fn_sigs.len() == 1;
                for m in active {
                    match self.store.get(m).clone() {
                        Ty::Function(sig) => {
                            if single_fn {
                                self.check_call_sig(
                                    expr_id,
                                    &sig,
                                    args,
                                    &arg_tys,
                                    allow_fewer_args,
                                );
                            }
                            return_types.push(sig.ret);
                        }
                        Ty::Overloaded(sigs) => {
                            let matched = sigs
                                .iter()
                                .find(|sig| self.sig_matches_args(sig, &arg_tys))
                                .or_else(|| sigs.last());
                            return_types.push(matched.map_or(TypeStore::UNKNOWN, |s| s.ret));
                        }
                        Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown => {
                            return_types.push(m);
                        }
                        _ => {}
                    }
                }
                self.store.union(return_types)
            }
            _ => {
                for &a in args {
                    let _ = self.infer_expr(a, env, None);
                }
                self.emit(
                    TypeDiagCode::NotCallable,
                    expr_id,
                    format!("Type `{}` is not callable", self.store.display(callee_ty)),
                    None,
                );
                TypeStore::UNKNOWN
            }
        }
    }

    fn sig_matches_args(&self, sig: &FnSig, arg_tys: &[TypeId]) -> bool {
        let required = sig.params.iter().take_while(|p| !p.optional).count();
        if arg_tys.len() < required {
            return false;
        }
        if sig.rest_param.is_none() && arg_tys.len() > sig.params.len() {
            return false;
        }
        for (i, &at) in arg_tys.iter().enumerate() {
            let (expected, is_optional) = match sig.params.get(i) {
                Some(p) => (Some(p.ty), p.optional),
                None => (sig.rest_param, false),
            };
            if let Some(exp) = expected
                && !self.store.is_assignable(at, exp)
                && !(is_optional && self.store.is_assignable(at, TypeStore::UNDEFINED))
            {
                return false;
            }
        }
        true
    }

    fn check_call_sig(
        &mut self,
        call_expr: ExprId,
        sig: &FnSig,
        args: &[ExprId],
        arg_tys: &[TypeId],
        allow_fewer_args: bool,
    ) {
        let required = if allow_fewer_args {
            0
        } else {
            sig.params.iter().take_while(|p| !p.optional).count()
        };
        let max = if sig.rest_param.is_some() {
            usize::MAX
        } else {
            sig.params.len()
        };
        if arg_tys.len() < required || arg_tys.len() > max {
            let expected_msg = if max == usize::MAX {
                format!("at least {required}")
            } else if required == max {
                format!("{required}")
            } else {
                format!("{required}-{max}")
            };
            self.emit(
                TypeDiagCode::WrongArity,
                call_expr,
                format!("Expected {expected_msg} argument(s), got {}", arg_tys.len()),
                None,
            );
            return;
        }
        for (i, (&arg_expr, &at)) in args.iter().zip(arg_tys.iter()).enumerate() {
            let (expected, is_optional) = match sig.params.get(i) {
                Some(p) => (Some(p.ty), p.optional),
                None => (sig.rest_param, false),
            };
            if let Some(exp) = expected
                && !self.store.is_assignable(at, exp)
                && !(is_optional && self.store.is_assignable(at, TypeStore::UNDEFINED))
            {
                let display_exp = if is_optional {
                    self.store.union([exp, TypeStore::UNDEFINED])
                } else {
                    exp
                };
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    arg_expr,
                    format!(
                        "Argument of type `{}` is not assignable to parameter of type `{}`",
                        self.store.display(at),
                        self.store.display(display_exp)
                    ),
                    None,
                );
            }
        }
    }

    pub(super) fn infer_new(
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
            let r = &self.hir.references[ref_id.0 as usize];
            if let Some(b) = r.resolved
                && let Some(&inst) = self.class_instances.get(&b)
            {
                let nom_name = r.name.clone();
                let init_fields = self.class_init_fields.get(&b).cloned().unwrap_or_default();
                self.pending_expr_fact = Some((
                    expr_id,
                    crate::heap::HeapFact::Instance(crate::heap::InstanceTypestate::new(
                        nom_name,
                        init_fields,
                    )),
                ));
                return inst;
            }
            if r.resolved.is_none()
                && let Some(&inst) = self.builtins.ctor_instances.get(&r.name)
            {
                if let Some(fact) = self.alloc_new_collection(&r.name, args, env) {
                    self.pending_expr_fact = Some((expr_id, fact));
                }
                return inst;
            }
        }
        let callee_ty = self.infer_expr(callee, env, None);
        if self.store.is_gradual(callee_ty) {
            return callee_ty;
        }
        match self.store.get(callee_ty).clone() {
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
        }
    }

    fn is_expected_throw_call(&self, call_expr: ExprId) -> bool {
        if let Expr::Call { callee, .. } = &self.hir.exprs[call_expr.0 as usize] {
            if let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize]
                && &**prop == "throws"
                && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                && &*self.hir.references[ref_id.0 as usize].name == "assert"
            {
                return true;
            }
            if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize]
                && &*self.hir.references[ref_id.0 as usize].name == "expect"
            {
                return true;
            }
        }
        false
    }

    fn lookup_throw_message(&self, call_expr: ExprId, err_name: Option<&str>) -> Option<&str> {
        let err = err_name?;
        if let Expr::Call { callee, .. } = &self.hir.exprs[call_expr.0 as usize]
            && let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize]
        {
            let fn_name = &self.hir.references[ref_id.0 as usize].name;
            let key = format!("{fn_name}::{err}");
            if let Some(msg) = self.throw_messages.get(key.as_str()) {
                return Some(msg.as_ref());
            }
        }
        self.throw_messages.get(err).map(|s| s.as_ref())
    }
}
