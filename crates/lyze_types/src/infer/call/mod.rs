mod special;

use lyze_hir::{Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::domain::{NumDomain, SymbolDomain};
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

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
        self.infer_member_with_obj(expr_id, object, obj_ty, prop, optional, env)
    }

    pub(super) fn infer_member_with_obj(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        obj_ty: TypeId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if self.store.is_gradual(obj_ty) {
            return self.record_expr(expr_id, obj_ty);
        }
        if matches!(self.store.get(obj_ty), Ty::Unknown) && !self.options.strict {
            return self.record_expr(expr_id, TypeStore::UNKNOWN);
        }

        if optional {
            if self.store.is_nullable(obj_ty) {
                let non_null = self.store.remove_nullish(obj_ty);
                if matches!(self.store.get(non_null), Ty::Never) {
                    return self.record_expr(expr_id, TypeStore::UNDEFINED);
                }
                let inner = self.lookup_member_union(expr_id, non_null, prop, true);
                let ty = self.store.union([inner, TypeStore::UNDEFINED]);
                return self.record_expr(expr_id, ty);
            }
            let ty = self.lookup_member_union(expr_id, obj_ty, prop, true);
            return self.record_expr(expr_id, ty);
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
                return self.record_expr(expr_id, TypeStore::ERROR);
            }
            let ty = self.lookup_member_union(expr_id, non_null, prop, false);
            return self.record_expr(expr_id, ty);
        }

        let _ = env;
        let ty = self.lookup_member_union(expr_id, obj_ty, prop, false);
        self.record_expr(expr_id, ty)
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
        let pre_member = if let Expr::Member {
            object: receiver,
            prop,
            optional: mem_opt,
        } = self.hir.exprs[callee.0 as usize].clone()
        {
            let recv_ty = self.infer_expr(receiver, env, None);
            if let Some(special_ret) = self.try_infer_special_method(
                expr_id,
                special::MethodTarget {
                    callee,
                    receiver,
                    recv_ty,
                    prop: &prop,
                },
                args,
                env,
            ) {
                if matches!(
                    self.store.get(self.expr_types[callee.0 as usize]),
                    Ty::Unknown
                ) {
                    let recv_ty = self.expr_types[receiver.0 as usize];
                    if let Some(m_ty) =
                        crate::builtins::lookup_member_on_type(&mut self.store, recv_ty, &prop)
                    {
                        self.record_expr(callee, m_ty);
                    }
                }
                return if mem_opt && self.store.is_nullable(self.expr_types[receiver.0 as usize]) {
                    self.store.union([special_ret, TypeStore::UNDEFINED])
                } else {
                    special_ret
                };
            }
            Some((receiver, recv_ty, prop, mem_opt))
        } else {
            None
        };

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
                if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                    self.record_expr(callee, g_ty);
                }
                return self.store.refined_symbol(SymbolDomain::Unique(id));
            }
            if &*name == "BigInt" {
                let mut arg_tys = Vec::with_capacity(args.len());
                for &arg in args {
                    arg_tys.push(self.infer_expr(arg, env, None));
                }
                if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                    self.record_expr(callee, g_ty);
                }
                if let Some(&arg0) = arg_tys.first()
                    && let Some(check) =
                        crate::builtins::exceptions::check_bigint_arg(arg0, &self.store)
                {
                    self.record_range_check(expr_id, check);
                    if matches!(
                        check,
                        crate::builtins::exceptions::RangeCheckResult::AlwaysThrows { .. }
                    ) {
                        return TypeStore::NEVER;
                    }
                }
                return TypeStore::BIGINT;
            }
            if matches!(&*name, "Number" | "parseInt") {
                if let Some(&g_ty) = self.builtins.globals.get(&*name) {
                    self.record_expr(callee, g_ty);
                }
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
        let callee_ty = if let Some((receiver, recv_ty, prop, mem_opt)) = pre_member {
            if let Some(NarrowTarget::Binding(b)) = self.extract_binding_or_member(receiver)
                && let Some(narrowed) = env.get_member(b, &prop)
            {
                self.record_expr(callee, narrowed)
            } else {
                self.infer_member_with_obj(callee, receiver, recv_ty, &prop, mem_opt, env)
            }
        } else if let Expr::Function(func) = self.hir.exprs[callee.0 as usize].clone() {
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
        let is_entrypoint_call =
            super::temporal::is_entrypoint_callback_call(callee_prop, callee_name);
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
                is_entrypoint_call,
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
                is_entrypoint_call,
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
            is_entrypoint_call,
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

    #[allow(clippy::too_many_arguments)]
    fn check_and_call(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        callee_ty: TypeId,
        args: &[ExprId],
        allow_fewer_args: bool,
        is_deferred_call: bool,
        is_entrypoint_call: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if self.store.is_gradual(callee_ty) {
            for &a in args {
                if is_deferred_call
                    && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                {
                    let ty = self.infer_deferred_callback(a, &func, env, None, is_entrypoint_call);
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
                    let ty = self.infer_deferred_callback(a, &func, env, None, is_entrypoint_call);
                    self.record_expr(a, ty);
                } else {
                    let _ = self.infer_expr(a, env, None);
                }
            }
            self.apply_reentrancy_widening_on_call(callee, args, None, env);
            return TypeStore::UNKNOWN;
        }

        match self.store.get(callee_ty).clone() {
            Ty::Function(sig) => self.call_fn_sig(
                expr_id,
                callee,
                &sig,
                args,
                allow_fewer_args,
                is_deferred_call,
                is_entrypoint_call,
                env,
            ),
            Ty::Object(obj)
                if obj.ctor_sig.is_some()
                    && obj
                        .nominal
                        .is_some_and(|n| self.store.nominal_name(n).ends_with("Constructor")) =>
            {
                let sig = *obj.ctor_sig.expect("checked is_some");
                self.call_fn_sig(
                    expr_id,
                    callee,
                    &sig,
                    args,
                    allow_fewer_args,
                    is_deferred_call,
                    is_entrypoint_call,
                    env,
                )
            }
            Ty::Overloaded(sigs) => {
                let arg_tys: Vec<TypeId> = args
                    .iter()
                    .map(|&a| {
                        if is_deferred_call
                            && let Expr::Function(func) = self.hir.exprs[a.0 as usize].clone()
                        {
                            let ty = self.infer_deferred_callback(
                                a,
                                &func,
                                env,
                                None,
                                is_entrypoint_call,
                            );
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

    #[allow(clippy::too_many_arguments)]
    fn call_fn_sig(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        sig: &FnSig,
        args: &[ExprId],
        allow_fewer_args: bool,
        is_deferred_call: bool,
        is_entrypoint_call: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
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
                    let ctx_sig = ctx
                        .and_then(|c| super::temporal::extract_fn_param_sig_hint(c, &self.store));
                    let ty = self.infer_deferred_callback(
                        a,
                        &func,
                        env,
                        ctx_sig.as_ref(),
                        is_entrypoint_call,
                    );
                    return self.record_expr(a, ty);
                }
                self.infer_expr(a, env, ctx)
            })
            .collect();
        self.in_expected_throw = prev_exp;
        self.check_call_sig(expr_id, sig, args, &arg_tys, allow_fewer_args);
        self.apply_reentrancy_widening_on_call(callee, args, Some(sig), env);
        if !sig.rejects.is_empty() {
            if let Some(refined) = self.refine_fetch_rejects(callee, &arg_tys) {
                let names: Vec<Box<str>> = self
                    .type_display_names(&refined)
                    .into_iter()
                    .map(|s| Box::from(s.as_str()))
                    .collect();
                self.expr_rejects.insert(expr_id, refined);
                self.call_rejects.insert(expr_id, names);
            } else {
                self.expr_rejects.insert(expr_id, sig.rejects.clone());
            }
        } else if !sig.throws.is_empty() && sig.summary.is_none() {
            self.record_declared_sync_throws(expr_id, &sig.throws);
        }
        if let Expr::Member { object: recv, .. } = self.hir.exprs[callee.0 as usize]
            && let Some(ret) =
                self.apply_method_call_with_typestate(expr_id, recv, sig, &arg_tys, env)
        {
            return ret;
        }
        if sig.rejects.is_empty()
            && let Some(ret) = self.eval_fn_summary_call(expr_id, sig, args, &arg_tys, env)
        {
            return ret;
        }
        sig.ret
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

    pub(super) fn record_declared_sync_throws(&mut self, expr_id: ExprId, throws: &[TypeId]) {
        if throws.is_empty() {
            return;
        }
        if let Some((frame, _)) = self.throws_stack.last_mut() {
            frame.extend(throws.iter().copied());
        }
        let names = self.type_display_names(throws);
        let err_boxes: Vec<Box<str>> = names.iter().map(|s| Box::from(s.as_str())).collect();
        self.call_throws
            .insert(expr_id, crate::summary::CallThrowInfo::May(err_boxes));
        if self.should_emit_may_throw() {
            self.emit(
                TypeDiagCode::MayThrow,
                expr_id,
                format!("Call may throw `{}`", names.join(" | ")),
                Some(
                    "Guard the arguments before calling or wrap in `try { ... } catch`".to_string(),
                ),
            );
        }
    }

    fn is_fetch_callee(&self, callee: ExprId) -> bool {
        match &self.hir.exprs[callee.0 as usize] {
            Expr::Ident { ref_id } => {
                let r = &self.hir.references[ref_id.0 as usize];
                r.resolved.is_none() && r.name.as_ref() == "fetch"
            }
            Expr::Member { object, prop, .. } if prop.as_ref() == "fetch" => {
                if let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize] {
                    let r = &self.hir.references[ref_id.0 as usize];
                    r.resolved.is_none()
                        && matches!(r.name.as_ref(), "window" | "globalThis" | "self")
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    pub(super) fn extract_signal_reason(&mut self, signal_ty: TypeId) -> Option<TypeId> {
        let non_null_sig = self.store.remove_nullish(signal_ty);
        let members = match self.store.get(non_null_sig).clone() {
            Ty::Union(ms) => ms,
            _ => vec![non_null_sig],
        };
        let mut reasons = Vec::new();
        for m in members {
            if let Some(raw_reason) = lookup_member_on_type(&mut self.store, m, "reason") {
                let r = self.store.remove_nullish(raw_reason);
                if !matches!(self.store.get(r), Ty::Never) {
                    reasons.push(r);
                }
            }
        }
        if reasons.is_empty() {
            None
        } else {
            Some(self.store.union(reasons))
        }
    }

    fn refine_fetch_rejects(&mut self, callee: ExprId, arg_tys: &[TypeId]) -> Option<Vec<TypeId>> {
        if !self.is_fetch_callee(callee) {
            return None;
        }
        let init_ty = *arg_tys.get(1)?;
        let non_null_init = self.store.remove_nullish(init_ty);
        let signal_ty = lookup_member_on_type(&mut self.store, non_null_init, "signal")?;
        let reason = self.extract_signal_reason(signal_ty)?;
        let reason_members = match self.store.get(reason).clone() {
            Ty::Union(ms) => ms,
            _ => vec![reason],
        };
        if reason_members.is_empty()
            || reason_members.iter().any(|&m| {
                matches!(
                    self.store.get(m),
                    Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never | Ty::Error
                )
            })
        {
            return None;
        }
        let mut rejects = Vec::with_capacity(reason_members.len() + 2);
        for base_name in ["NotAllowedError", "TypeError"] {
            if let Some(nom) = self.store.nominal_by_name(base_name)
                && let Some(inst) = self.store.nominal_instance_ty(nom)
            {
                rejects.push(inst);
            }
        }
        rejects.extend(reason_members);
        Some(self.dedup_types_by_name(rejects))
    }

    pub(super) fn lookup_throw_message(
        &self,
        call_expr: ExprId,
        err_name: Option<&str>,
    ) -> Option<&str> {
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
