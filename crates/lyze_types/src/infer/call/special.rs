use lyze_hir::{CallArg, Expr, ExprId};

use crate::builtins::{abort_signal_with_reason, lookup_member_on_type};
use crate::domain::{NumDomain, SymbolDomain};
use crate::heap::HeapFact;
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

pub(super) struct MethodTarget<'a> {
    pub callee: ExprId,
    pub receiver: ExprId,
    pub recv_ty: TypeId,
    pub prop: &'a str,
}

impl<'a> InferCtx<'a> {
    fn unpack_spread_elem(&mut self, ty: TypeId) -> TypeId {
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

    fn infer_descriptor_with_this(
        &mut self,
        desc_expr: ExprId,
        target_ty: TypeId,
        env: &mut FlowEnv,
    ) {
        if let Expr::Object(props) = self.hir.exprs[desc_expr.0 as usize].clone() {
            for p in props {
                if let lyze_hir::ObjectProp::Prop { key, value } = p {
                    if matches!(key.as_ref(), "get" | "set" | "value")
                        && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
                    {
                        self.this_stack.push(target_ty);
                        let ft = self.infer_function(&func, env, None, None);
                        self.this_stack.pop();
                        self.record_expr(value, ft);
                    } else {
                        let _ = self.infer_expr(value, env, None);
                    }
                }
            }
            self.record_expr(desc_expr, TypeStore::DYNAMIC_OPEN_PROP);
        } else {
            let _ = self.infer_expr(desc_expr, env, None);
        }
    }

    pub(super) fn try_infer_special_method(
        &mut self,
        expr_id: ExprId,
        target: MethodTarget<'_>,
        args: &[CallArg],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        let MethodTarget {
            callee,
            receiver,
            recv_ty,
            prop,
        } = target;
        let has_spread = args.iter().any(|a| a.is_spread());
        let arg_ids: Vec<ExprId> = args.iter().map(|a| a.expr_id()).collect();
        if prop == "bind"
            && let Ty::Callable(mut c) = self.store.get(recv_ty).clone()
        {
            for &arg in &arg_ids {
                let _ = self.infer_expr(arg, env, None);
            }
            for sig in &mut c.call_sigs {
                sig.this_ty = None;
            }
            return Some(self.store.callable(c));
        }
        if prop == "assign"
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && self.hir.references[ref_id.0 as usize].name.as_ref() == "Object"
            && let Some(&arg0) = arg_ids.first()
            && let Expr::Member {
                object: fn_obj,
                prop: proto_prop,
                ..
            } = self.hir.exprs[arg0.0 as usize].clone()
            && proto_prop.as_ref() == "prototype"
            && let Expr::Ident { ref_id: fn_ref } = self.hir.exprs[fn_obj.0 as usize]
            && let Some(fn_b) = self.hir.references[fn_ref.0 as usize].resolved
        {
            let nom = self.ensure_fn_prototype_nominal(fn_b, env);
            let mut inst_ty = self
                .store
                .nominal_instance_ty(nom)
                .unwrap_or_else(|| self.store.open_object(Vec::new(), None, Some(nom)));
            for &src in arg_ids.iter().skip(1) {
                let src_ty = if let Expr::Object(props) = self.hir.exprs[src.0 as usize].clone() {
                    let mut out_props = Vec::new();
                    for p in props {
                        if let lyze_hir::ObjectProp::Prop { key, value } = p {
                            let val_ty = if let Expr::Function(func) =
                                self.hir.exprs[value.0 as usize].clone()
                            {
                                self.this_stack.push(inst_ty);
                                let ft = self.infer_function(&func, env, None, None);
                                self.this_stack.pop();
                                self.record_expr(value, ft)
                            } else {
                                self.infer_expr(value, env, None)
                            };
                            let widened = self.store.widen_union_literals(val_ty);
                            out_props.push(crate::ty::PropTy {
                                name: key,
                                ty: widened,
                                optional: false,
                                readonly: false,
                                visibility: crate::ty::PropVisibility::Public,
                            });
                        }
                    }
                    self.store.object(out_props)
                } else {
                    self.infer_expr(src, env, None)
                };
                if let Ty::Object(src_obj) = self.store.get(src_ty).clone() {
                    for p in src_obj.properties {
                        inst_ty = self.store.merge_object_prop(inst_ty, &p.name, p.ty);
                    }
                }
            }
            self.store.set_nominal_instance_ty(nom, inst_ty);
            self.set_fn_prototype_ty(fn_b, inst_ty, env);
            self.record_expr(arg0, inst_ty);
            return Some(inst_ty);
        }
        if matches!(prop, "defineProperty" | "defineProperties")
            && let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && self.hir.references[ref_id.0 as usize].name.as_ref() == "Object"
            && let Some(&target_expr) = arg_ids.first()
        {
            let target_ty = self.infer_expr(target_expr, env, None);
            if prop == "defineProperty"
                && let (Some(&key_expr), Some(&desc_expr)) = (arg_ids.get(1), arg_ids.get(2))
            {
                let _ = self.infer_expr(key_expr, env, None);
                self.infer_descriptor_with_this(desc_expr, target_ty, env);
                return Some(target_ty);
            }
            if prop == "defineProperties"
                && let Some(&map_expr) = arg_ids.get(1)
            {
                if let Expr::Object(entries) = self.hir.exprs[map_expr.0 as usize].clone() {
                    for p in entries {
                        if let lyze_hir::ObjectProp::Prop { value, .. } = p {
                            self.infer_descriptor_with_this(value, target_ty, env);
                        }
                    }
                    self.record_expr(map_expr, TypeStore::DYNAMIC_OPEN_PROP);
                } else {
                    let _ = self.infer_expr(map_expr, env, None);
                }
                return Some(target_ty);
            }
        }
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
                    let raw = self.infer_expr(arg.expr_id(), env, None);
                    let at = if arg.is_spread() {
                        self.unpack_spread_elem(raw)
                    } else {
                        raw
                    };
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
                        if has_spread {
                            af.invalidate_len();
                        } else {
                            af.push(args.len());
                        }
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
                    let raw = self.infer_expr(arg.expr_id(), env, None);
                    let at = if arg.is_spread() {
                        self.unpack_spread_elem(raw)
                    } else {
                        raw
                    };
                    if has_type_ann {
                        if !self.store.is_assignable(at, elem_ty) {
                            self.emit(
                                TypeDiagCode::TypeMismatch,
                                arg.expr_id(),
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
                        if has_spread {
                            af.invalidate_len();
                        } else {
                            af.push(args.len());
                        }
                    }
                    self.bump_heap_rev(env, alloc);
                }
                if let Some(mty) = lookup_member_on_type(&mut self.store, final_arr, prop) {
                    self.record_expr(callee, mty);
                }
                return Some(TypeStore::NUMBER);
            }
        }
        let args = arg_ids.as_slice();
        if let Some(heap_ret) =
            self.try_infer_heap_special_call(expr_id, callee, receiver, prop, args, env)
        {
            return Some(heap_ret);
        }

        if let Expr::Ident { ref_id } = self.hir.exprs[receiver.0 as usize]
            && &*self.hir.references[ref_id.0 as usize].name == "document"
            && self.hir.references[ref_id.0 as usize].resolved.is_none()
            && matches!(prop, "createElement" | "querySelector" | "getElementById")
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
            if prop == "getElementById" {
                if let Some(elem_ty) = self.lookup_html_id_type(&tag) {
                    return Some(elem_ty);
                }
            } else if prop == "querySelector"
                && let Some(id) = tag.strip_prefix('#')
                && !id.is_empty()
                && !id.contains([' ', '.', '>', '+', '~', '[', ':', ','])
                && let Some(elem_ty) = self.lookup_html_id_type(id)
            {
                return Some(elem_ty);
            } else if prop != "getElementById"
                && let Some(elem_ty) =
                    crate::stdlib_bridge::tag_name_element_type(&mut self.store, &tag)
            {
                if prop == "createElement" {
                    return Some(elem_ty);
                }
                return Some(self.store.union([elem_ty, TypeStore::NULL]));
            }
        }

        if prop == "getContext"
            && self.is_canvas_type(recv_ty)
            && let Some(&arg0) = args.first()
            && let Expr::Str(kind) = self.hir.exprs[arg0.0 as usize].clone()
        {
            let _ = self.infer_expr(arg0, env, None);
            for &extra in args.iter().skip(1) {
                let _ = self.infer_expr(extra, env, None);
            }
            if let Some(mty) = lookup_member_on_type(&mut self.store, recv_ty, prop) {
                self.record_expr(callee, mty);
            }
            if let Some(ctx_ty) = self.canvas_context_type(&kind) {
                return Some(ctx_ty);
            }
        }

        if prop == "exec"
            && !args.is_empty()
            && let Some(ret) = self.try_infer_regex_exec(callee, receiver, recv_ty, prop, args, env)
        {
            return Some(ret);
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
                    if let Some(nom) = self.store.stdlib_nominal_by_name("TimeoutError")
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
                    if let Some(nom) = self.store.stdlib_nominal_by_name("AbortError")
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
                    if let Some(nom) = self.store.stdlib_nominal_by_name("AbortSignal")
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
            let fn_sig_ty = self.store.function(FnSig::simple(vec![], None, ret));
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
                let ctx_sig = FnSig::simple(
                    vec![ParamTy {
                        name: "value".into(),
                        ty: cb_param_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::ANY,
                );
                let ctx_cb = self.store.function(ctx_sig.clone());
                let cb_ty = if prop == "then"
                    && !self.options.strict
                    && !self.suppress_diagnostics
                    && let Expr::Function(func) = self.hir.exprs[cb_expr.0 as usize].clone()
                    && self.fn_affects_uninit_placeholder(&func)
                {
                    let ty =
                        self.infer_deferred_callback(cb_expr, &func, env, Some(&ctx_sig), false);
                    self.record_expr(cb_expr, ty)
                } else {
                    self.infer_expr(cb_expr, env, Some(ctx_cb))
                };
                if let Ty::Callable(c) = self.store.get(cb_ty)
                    && let Some(sig) = c.call_sigs.first()
                    && sig.this_ty.is_some()
                {
                    self.emit(
                        TypeDiagCode::UnboundMethod,
                        cb_expr,
                        format!("Passing method requiring `this` to `.{prop}()` drops `this`"),
                        Some("Bind with `.bind(obj)` or wrap in an arrow function".to_string()),
                    );
                }
                if let Ty::Callable(c) = self.store.get(cb_ty)
                    && let Some(sig) = c.call_sigs.first()
                {
                    out_rejects.extend(sig.throws.iter().copied());
                    out_rejects.extend(sig.rejects.iter().copied());
                    sig.ret
                } else {
                    self.placeholder_ty()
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
                let ctx_rej = self.store.function(FnSig::simple(
                    vec![ParamTy {
                        name: "reason".into(),
                        ty: reason_ty,
                        optional: false,
                    }],
                    None,
                    TypeStore::ANY,
                ));
                let rej_ty = self.infer_expr(rej_expr, env, Some(ctx_rej));
                if let Ty::Callable(c) = self.store.get(rej_ty)
                    && let Some(sig) = c.call_sigs.first()
                {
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
}
