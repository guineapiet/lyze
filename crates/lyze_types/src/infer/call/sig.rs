use lyze_hir::{CallArg, Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::ty::{ArityMode, FnSig, Ty, TypeId, TypeStore};

use crate::infer::{InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    fn is_provably_empty_object_arg(&self, arg_expr: ExprId, env: &crate::infer::FlowEnv) -> bool {
        match &self.hir.exprs[arg_expr.0 as usize] {
            Expr::Object(props) => props.is_empty(),
            Expr::Ident { ref_id } => {
                let Some(b) = self.hir.references[ref_id.0 as usize].resolved else {
                    return false;
                };
                let ty = env.get_binding(b);
                let base_empty = matches!(
                    self.store.get(ty),
                    Ty::Object(o)
                        if o.nominal.is_none()
                            && o.properties.is_empty()
                            && o.string_index.is_none()
                            && o.number_index.is_none()
                ) && !self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some());
                if !base_empty {
                    return false;
                }
                if let Some(alloc) = self.expr_alloc_id(arg_expr, env)
                    && let Some(crate::heap::HeapFact::Shape(sf)) = env.heap.get(alloc)
                {
                    return sf.added_props.is_empty();
                }
                true
            }
            _ => false,
        }
    }

    pub(super) fn infer_call_arg_expr(
        &mut self,
        callee: ExprId,
        args: &[CallArg],
        arg_idx: usize,
        arg_expr: ExprId,
        env: &mut crate::infer::FlowEnv,
        ctx: Option<TypeId>,
    ) -> TypeId {
        if self.is_assert_eq_nullish_probe(callee, args, arg_idx) {
            self.infer_optional_chain_base(arg_expr, env)
        } else {
            if let Expr::Ident { ref_id } = self.hir.exprs[arg_expr.0 as usize]
                && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                && self.can_eagerly_infer_frame_fn(b)
            {
                let ctx_sig = if self.is_closed_local_fn(b) {
                    ctx.and_then(|c| {
                        super::super::lifecycle::extract_fn_param_sig_hint(c, &self.store)
                    })
                    .and_then(|cs| self.filter_contextual_callback_sig(b, &cs))
                } else {
                    None
                };
                if let Some(ref cs) = ctx_sig {
                    self.infer_frame_fn_decl_with_ctx(b, env, false, Some(cs));
                } else {
                    self.infer_frame_fn_decl(b, env, false);
                }
            }
            self.infer_expr(arg_expr, env, ctx)
        }
    }

    pub(super) fn is_assert_eq_nullish_probe(
        &self,
        callee: ExprId,
        args: &[CallArg],
        arg_idx: usize,
    ) -> bool {
        if args.len() < 2 || arg_idx > 1 {
            return false;
        }
        let other = args[1 - arg_idx].expr_id();
        if !matches!(
            self.hir.exprs[other.0 as usize],
            Expr::Undefined | Expr::Null
        ) {
            return false;
        }
        matches!(
            &self.hir.exprs[callee.0 as usize],
            Expr::Member { prop, .. }
                if matches!(
                    prop.as_ref(),
                    "equal"
                        | "strictEqual"
                        | "deepEqual"
                        | "deepStrictEqual"
                        | "notEqual"
                        | "notStrictEqual"
                )
        )
    }

    pub(super) fn instantiate_sig_ret(&mut self, sig: &FnSig, arg_tys: &[TypeId]) -> TypeId {
        if !self.store.contains_type_param(sig.ret) {
            return sig.ret;
        }
        let mut subst: Vec<Option<TypeId>> = Vec::new();
        for (i, &at) in arg_tys.iter().enumerate() {
            let pat = sig.params.get(i).map(|p| p.ty).or(sig.rest_param);
            if let Some(p_ty) = pat {
                self.store.unify_type_param(p_ty, at, &mut subst);
            }
        }
        self.store.substitute_type_params(sig.ret, &subst)
    }

    pub(super) fn sig_matches_args(&self, sig: &FnSig, arg_tys: &[TypeId]) -> bool {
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
            if let Some(exp) = expected {
                let ok = if is_optional {
                    self.store.is_assignable_to_optional(at, exp)
                } else {
                    self.store.is_assignable(at, exp)
                };
                if !ok {
                    return false;
                }
            }
        }
        true
    }

    fn spread_element_ty(&mut self, ty: TypeId) -> TypeId {
        match self.store.get(ty).clone() {
            Ty::Array(elem) | Ty::Set(elem) => elem,
            Ty::Tuple(items) => {
                if items.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.store.union(items)
                }
            }
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => TypeStore::STRING,
            Ty::Dynamic(_) | Ty::Any => TypeStore::DYNAMIC_UNRESOLVED,
            _ => TypeStore::DYNAMIC_UNRESOLVED,
        }
    }

    pub(super) fn check_call_sig(
        &mut self,
        call_expr: ExprId,
        sig: &FnSig,
        args: &[CallArg],
        arg_tys: &[TypeId],
        env: &mut super::FlowEnv,
    ) {
        let mut expanded: Vec<(ExprId, TypeId)> = Vec::with_capacity(args.len());
        let mut dynamic_spread: Option<(ExprId, TypeId)> = None;
        for (&arg, &at) in args.iter().zip(arg_tys.iter()) {
            if arg.is_spread() {
                match self.store.get(at).clone() {
                    Ty::Tuple(items) => {
                        for item in items {
                            expanded.push((arg.expr_id(), item));
                        }
                    }
                    _ => {
                        let elem = self.spread_element_ty(at);
                        if dynamic_spread.is_none() {
                            dynamic_spread = Some((arg.expr_id(), elem));
                        }
                    }
                }
            } else {
                expanded.push((arg.expr_id(), at));
            }
        }

        let skip_arity =
            dynamic_spread.is_some() || (!self.options.strict && sig.arity == ArityMode::PlainJs);
        if !skip_arity {
            let required = sig.params.iter().take_while(|p| !p.optional).count();
            let max = if sig.rest_param.is_some() {
                usize::MAX
            } else {
                sig.params.len()
            };
            if expanded.len() < required || expanded.len() > max {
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
                    format!(
                        "Expected {expected_msg} argument(s), got {}",
                        expanded.len()
                    ),
                    None,
                );
                return;
            }
        }
        for (i, &(arg_expr, at)) in expanded.iter().enumerate() {
            let (expected, is_optional) = match sig.params.get(i) {
                Some(p) => (Some(p.ty), p.optional),
                None => (sig.rest_param, false),
            };
            if let Some(exp) = expected {
                if let (Ty::Callable(ac), Ty::Callable(pc)) =
                    (self.store.get(at), self.store.get(exp))
                    && let (Some(arg_sig), Some(param_sig)) =
                        (ac.call_sigs.first(), pc.call_sigs.first())
                    && arg_sig.this_ty.is_some()
                    && param_sig.this_ty.is_none()
                {
                    self.emit(
                        TypeDiagCode::UnboundMethod,
                        arg_expr,
                        "Passing method requiring `this` to callback that drops `this`".to_string(),
                        Some("Bind with `.bind(obj)` or wrap in an arrow function".to_string()),
                    );
                }
                if let Expr::Ident { ref_id } = self.hir.exprs[arg_expr.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                    && self.empty_arr_bindings.contains_key(&b)
                    && matches!(
                        self.store.get(at),
                        Ty::Array(e)
                            if *e == TypeStore::NEVER || *e == TypeStore::DYNAMIC_UNRESOLVED
                    )
                {
                    let expected_elem_opt = match self.store.get(exp).clone() {
                        Ty::Array(e) => Some(e),
                        Ty::Object(do_) if do_.nominal.is_none() && do_.open => {
                            do_.properties.iter().find_map(|p| {
                                if !matches!(p.name.as_ref(), "push" | "unshift") {
                                    return None;
                                }
                                let Ty::Callable(c) = self.store.get(p.ty) else {
                                    return None;
                                };
                                c.call_sigs
                                    .first()
                                    .and_then(|s| s.params.first().map(|pp| pp.ty))
                            })
                        }
                        _ => None,
                    };
                    if let Some(expected_elem) = expected_elem_opt
                        && !matches!(
                            self.store.get(expected_elem),
                            Ty::Never | Ty::Unknown | Ty::Dynamic(_)
                        )
                    {
                        if let Some(elems) = self.empty_arr_bindings.get_mut(&b) {
                            elems.push(expected_elem);
                        }
                        let new_arr = self.store.array(expected_elem);
                        self.define_binding_both(env, b, new_arr);
                        self.record_expr(arg_expr, new_arr);
                        continue;
                    }
                }
                if !self.is_unconditional_entry_flow()
                    && !self.store.is_gradual(exp)
                    && !matches!(
                        self.store.get(exp),
                        Ty::Unknown | Ty::Any | Ty::TypeParam(_)
                    )
                    && at == TypeStore::DYNAMIC_PARAM
                {
                    self.mark_unguarded_dynamic_param_use(arg_expr, env);
                }
                if let Some((arr_b, cur_elem)) =
                    self.widening_eligible_unannotated_array(arg_expr, env)
                    && let Some(written_elem) = self.written_elem_ty_for_param(sig, i, exp, arg_tys)
                    && !matches!(self.store.get(written_elem), Ty::Unknown | Ty::Never)
                {
                    let widened_elem = if cur_elem == TypeStore::NEVER
                        || cur_elem == TypeStore::DYNAMIC_UNRESOLVED
                    {
                        written_elem
                    } else {
                        self.store.union([cur_elem, written_elem])
                    };
                    let widened_arr = self.store.array(widened_elem);
                    self.hydrate_structural_members(widened_arr, exp);
                    if self.store.is_assignable(widened_arr, exp) {
                        self.empty_arr_bindings.remove(&arr_b);
                        if let Some(alloc) = env.heap.binding_alloc(arr_b) {
                            std::sync::Arc::make_mut(&mut env.heap)
                                .invalidate_alloc(alloc, &self.store);
                        }
                        self.define_binding_both(env, arr_b, widened_arr);
                        self.record_expr(arg_expr, widened_arr);
                        continue;
                    }
                }
                self.hydrate_structural_members(at, exp);
                self.check_certified_downcast_in_env(arg_expr, at, exp, "call argument", env);
                let empty_obj_violation = self.is_provably_empty_object_arg(arg_expr, env)
                    && matches!(
                        self.store.get(exp),
                        Ty::Object(do_)
                            if do_.nominal.is_none() && do_.properties.iter().any(|p| !p.optional)
                    );
                let (ok, disp_at) = if empty_obj_violation {
                    (false, at)
                } else if is_optional {
                    (self.store.is_assignable_to_optional(at, exp), at)
                } else {
                    match self.is_assignable_with_summary(at, exp) {
                        Ok(ok) => (ok, at),
                        Err(refined) => (false, refined),
                    }
                };
                if !ok {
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
                            self.store.display_concise(disp_at),
                            self.store.display_concise(display_exp)
                        ),
                        None,
                    );
                } else {
                    self.check_certified_container_invariance(
                        arg_expr,
                        at,
                        exp,
                        self.is_fresh_literal_expr(arg_expr),
                    );
                    if !self.is_fresh_literal_expr(arg_expr) {
                        self.check_mutable_container_invariance(arg_expr, at, exp, sig, i, arg_tys);
                    }
                }
            }
        }
        if let Some((spread_expr, elem_ty)) = dynamic_spread
            && !self.store.is_gradual(elem_ty)
            && !matches!(self.store.get(elem_ty), Ty::Unknown | Ty::Never)
        {
            for p in sig.params.iter().skip(expanded.len()) {
                let ok = if p.optional {
                    self.store.is_assignable_to_optional(elem_ty, p.ty)
                } else {
                    self.store.is_assignable(elem_ty, p.ty)
                };
                if !ok {
                    let display_exp = if p.optional {
                        self.store.union([p.ty, TypeStore::UNDEFINED])
                    } else {
                        p.ty
                    };
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        spread_expr,
                        format!(
                            "Argument of type `{}` is not assignable to parameter of type `{}`",
                            self.store.display_concise(elem_ty),
                            self.store.display_concise(display_exp)
                        ),
                        None,
                    );
                    break;
                }
            }
        }
    }

    pub(super) fn is_expected_throw_call(&self, call_expr: ExprId) -> bool {
        if let Expr::Call { callee, .. } = &self.hir.exprs[call_expr.0 as usize] {
            if let Expr::Member { object, prop, .. } = &self.hir.exprs[callee.0 as usize]
                && matches!(&**prop, "throws" | "rejects")
                && let Expr::Ident { ref_id } = &self.hir.exprs[object.0 as usize]
                && &*self.hir.references[ref_id.0 as usize].name == "assert"
            {
                return true;
            }
            if let Expr::Ident { ref_id } = &self.hir.exprs[callee.0 as usize] {
                let r = &self.hir.references[ref_id.0 as usize];
                if &*r.name == "expect" {
                    return true;
                }
                if matches!(&*r.name, "throws" | "rejects")
                    && r.resolved.is_none_or(|b| {
                        self.hir.bindings[b.0 as usize].kind == lyze_hir::BindingKind::Import
                    })
                {
                    return true;
                }
            }
        }
        false
    }

    pub(in crate::infer) fn record_thrown_error_names(&mut self, names: &[&str]) {
        if let Some((frame, _)) = self.throws_stack.last_mut() {
            for name in names {
                if let Some(nom) = self.store.stdlib_nominal_by_name(name)
                    && let Some(inst) = self.store.nominal_instance_ty(nom)
                {
                    frame.push(inst);
                }
            }
        }
    }

    pub(in crate::infer) fn record_declared_sync_throws(
        &mut self,
        expr_id: ExprId,
        throws: &[TypeId],
    ) {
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
        let filtered = self.filter_undeclared_throws(throws);
        if !filtered.is_empty() && self.should_emit_may_throw() {
            let fnames = self.type_display_names(&filtered);
            self.emit(
                TypeDiagCode::MayThrow,
                expr_id,
                format!("Call may throw `{}`", fnames.join(" | ")),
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

    pub(super) fn refine_fetch_rejects(
        &mut self,
        callee: ExprId,
        arg_tys: &[TypeId],
    ) -> Option<Vec<TypeId>> {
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
            if let Some(nom) = self.store.stdlib_nominal_by_name(base_name)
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

    pub(super) fn check_overload_fallback(
        &mut self,
        sigs: &[FnSig],
        arg_ids: &[ExprId],
        arg_tys: &[TypeId],
        call_expr: ExprId,
    ) {
        let min_req = sigs
            .iter()
            .map(|s| s.params.iter().take_while(|p| !p.optional).count())
            .min()
            .unwrap_or(0);
        let max_acc = sigs
            .iter()
            .map(|s| {
                if s.rest_param.is_some() {
                    usize::MAX
                } else {
                    s.params.len()
                }
            })
            .max()
            .unwrap_or(0);
        if arg_tys.len() < min_req || arg_tys.len() > max_acc {
            let expected_msg = if max_acc == usize::MAX {
                format!("at least {min_req}")
            } else if min_req == max_acc {
                format!("{min_req}")
            } else {
                format!("{min_req}-{max_acc}")
            };
            self.emit(
                TypeDiagCode::WrongArity,
                call_expr,
                format!("Expected {expected_msg} argument(s), got {}", arg_tys.len()),
                None,
            );
            return;
        }
        let mut active: Vec<&FnSig> = sigs.iter().collect();
        for (idx, &arg_ty) in arg_tys.iter().enumerate() {
            if matches!(self.store.get(arg_ty), Ty::Any | Ty::Dynamic(_) | Ty::Error) {
                continue;
            }
            let mut param_tys: Vec<TypeId> = Vec::new();
            let mut open_at_idx = false;
            for sig in &active {
                if let Some(p) = sig.params.get(idx) {
                    if matches!(
                        self.store.get(p.ty),
                        Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown
                    ) {
                        open_at_idx = true;
                        break;
                    }
                    param_tys.push(p.ty);
                } else if sig.rest_param.is_some() {
                    open_at_idx = true;
                    break;
                }
            }
            if !open_at_idx && !param_tys.is_empty() {
                let expected = self.store.union(param_tys);
                if !self.store.is_assignable(arg_ty, expected) {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        arg_ids[idx],
                        format!(
                            "Argument of type `{}` is not assignable to parameter of type `{}`",
                            self.store.display_concise(arg_ty),
                            self.store.display_concise(expected)
                        ),
                        None,
                    );
                    break;
                }
            }
            active.retain(|sig| {
                if let Some(p) = sig.params.get(idx) {
                    if p.optional {
                        self.store.is_assignable_to_optional(arg_ty, p.ty)
                    } else {
                        self.store.is_assignable(arg_ty, p.ty)
                    }
                } else {
                    sig.rest_param.is_some()
                }
            });
            if active.is_empty() {
                break;
            }
        }
    }
}
