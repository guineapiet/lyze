mod as_const;
mod assign;
mod object_lit;
mod ops;
mod ops_coercion;

use lyze_hir::{ArrayItem, Expr, ExprId};

use crate::domain::{BigIntDomain, NumDomain, StrDomain};
use crate::summary::eval_inline_template_throw;
use crate::ty::{FnSig, ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(super) fn infer_return_expr_with_tuple(
        &mut self,
        expr_id: ExprId,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        if contextual.is_none()
            && let Expr::Array(items) = self.hir.exprs[expr_id.0 as usize].clone()
            && (2..=4).contains(&items.len())
            && !items.iter().any(|i| matches!(i, ArrayItem::Spread(_)))
        {
            let mut elem_tys = Vec::with_capacity(items.len());
            for item in items {
                if let ArrayItem::Expr(e) = item {
                    let t = self.infer_expr(e, env, None);
                    elem_tys.push(self.store.widen_union_literals(t));
                }
            }
            let has_callable = elem_tys
                .iter()
                .any(|&t| matches!(self.store.get(t), Ty::Callable(_)));
            let all_same = elem_tys.windows(2).all(|w| w[0] == w[1]);
            if has_callable || !all_same {
                let tuple_ty = self.store.intern(Ty::Tuple(elem_tys));
                return self.record_expr(expr_id, tuple_ty);
            }
            let elem = self.store.union(elem_tys);
            let arr_ty = self.store.array(elem);
            return self.record_expr(expr_id, arr_ty);
        }
        self.infer_expr(expr_id, env, contextual)
    }

    pub(super) fn infer_expr(
        &mut self,
        expr_id: ExprId,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let is_as_const = !matches!(self.hir.exprs[expr_id.0 as usize], Expr::Assign { .. })
            && self.expr_jsdoc.get(&expr_id).is_some_and(|j| {
                matches!(
                    j.type_ann.as_ref(),
                    Some(lyze_hir::TypeExpr::Named { name, args })
                        if name.as_ref() == "const" && args.is_empty()
                )
            });
        if is_as_const {
            return self.infer_as_const(expr_id, env);
        }
        let cast_ty = if !matches!(self.hir.exprs[expr_id.0 as usize], Expr::Assign { .. }) {
            self.expr_jsdoc
                .get(&expr_id)
                .and_then(|j| j.type_ann.as_ref())
                .map(|ann| self.eval_type(ann))
        } else {
            None
        };
        if let Some(cast) = cast_ty {
            let _ = self.infer_expr_inner(expr_id, env, Some(cast));
            return self.record_expr(expr_id, cast);
        }
        self.infer_expr_inner(expr_id, env, contextual)
    }

    fn infer_expr_inner(
        &mut self,
        expr_id: ExprId,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let hir = self.hir;
        let ty = match &hir.exprs[expr_id.0 as usize] {
            Expr::Null => TypeStore::NULL,
            Expr::Undefined => TypeStore::UNDEFINED,
            &Expr::Bool(b) => self.store.bool_lit(b),
            &Expr::Number(bits) => self.store.number_lit(bits),
            Expr::Str(s) => self.store.string_lit(s.clone()),
            &Expr::BigInt(opt) => match opt {
                Some(v) => self.store.refined_bigint(BigIntDomain::singleton(v)),
                None => TypeStore::BIGINT,
            },
            Expr::RegExp { .. } => self
                .builtins
                .ctor_instances
                .get("RegExp")
                .copied()
                .unwrap_or(TypeStore::UNKNOWN),
            Expr::Template { quasis, exprs } => {
                let mut acc = StrDomain::from_literal(quasis.first().map_or("", |q| q.as_ref()));
                for (i, &p) in exprs.iter().enumerate() {
                    let pt = self.infer_expr(p, env, None);
                    self.check_certified_template_expr(p, pt);
                    if let Some(err) = eval_inline_template_throw(&self.store, pt) {
                        self.record_thrown_error_names(&[err.display_name()]);
                        if self.in_try_catch_depth == 0 && !self.in_expected_throw {
                            self.emit(
                                TypeDiagCode::AlwaysThrows,
                                p,
                                format!(
                                    "Template interpolation of `{}` always throws {}",
                                    self.store.display(pt),
                                    err.display_name()
                                ),
                                None,
                            );
                        }
                    }
                    let part_sd = self.expr_to_str_domain(pt);
                    acc = acc.concat(&part_sd);
                    if let Some(q) = quasis.get(i + 1) {
                        acc = acc.concat(&StrDomain::from_literal(q));
                    }
                }
                self.store.refined_string(acc)
            }
            &Expr::Ident { ref_id } => {
                let r = &hir.references[ref_id.0 as usize];
                if let Some(b) = r.resolved {
                    env.get_binding(b)
                } else if let Some(&gty) = self.globals.get(&r.name) {
                    gty
                } else if let Some((gty, ctor_inst)) =
                    crate::stdlib_bridge::materialize_stdlib_global(
                        &mut self.store,
                        &r.name,
                        self.options.env,
                    )
                {
                    self.globals.insert(r.name.clone(), gty);
                    if let Some(inst) = ctor_inst {
                        self.builtins.ctor_instances.insert(r.name.clone(), inst);
                    }
                    gty
                } else if r.in_typeof {
                    TypeStore::UNDEFINED
                } else {
                    TypeStore::UNKNOWN
                }
            }
            Expr::This => {
                if env.super_initialized == Some(false) {
                    self.emit(
                        TypeDiagCode::SuperBeforeThis,
                        expr_id,
                        "Must call `super()` in derived constructor before accessing `this`"
                            .to_string(),
                        Some("Call `super(...)` before referencing `this`".to_string()),
                    );
                }
                self.this_stack
                    .last()
                    .copied()
                    .unwrap_or(TypeStore::DYNAMIC_UNRESOLVED)
            }
            Expr::Super => {
                if let Some(Some(p_nom)) = self.super_parent_stack.last().copied()
                    && let Some(p_inst) = self.store.nominal_instance_ty(p_nom)
                {
                    p_inst
                } else {
                    TypeStore::DYNAMIC_UNRESOLVED
                }
            }
            Expr::Array(items) => {
                let has_spread = items.iter().any(|i| matches!(i, ArrayItem::Spread(_)));
                let count = items.len();
                let tuple_table_ty = if contextual.is_none() && !has_spread && count >= 2 {
                    self.try_infer_heterogeneous_tuple_table(items, env)
                } else {
                    None
                };
                if let Some(table_ty) = tuple_table_ty {
                    self.pending_expr_fact = Some((
                        expr_id,
                        crate::heap::HeapFact::Array(crate::heap::ArrayFact::literal(count)),
                    ));
                    table_ty
                } else {
                    let array_elem_ctx =
                        contextual.and_then(|ctx_ty| match self.store.get(ctx_ty) {
                            Ty::Array(elem) => Some(*elem),
                            Ty::Object(obj) if obj.nominal.is_none() => self
                                .store
                                .extract_iterable_target_elem(obj)
                                .filter(|(_, is_async)| !*is_async)
                                .map(|(elem, _)| elem),
                            Ty::Union(members) => {
                                let mut found = None;
                                for &m in members {
                                    let cand = match self.store.get(m) {
                                        Ty::Array(elem) => Some(*elem),
                                        Ty::Object(obj) if obj.nominal.is_none() => self
                                            .store
                                            .extract_iterable_target_elem(obj)
                                            .filter(|(_, is_async)| !*is_async)
                                            .map(|(elem, _)| elem),
                                        Ty::Null | Ty::Undefined => continue,
                                        _ => continue,
                                    };
                                    if let Some(e) = cand {
                                        if found.is_some() && found != Some(e) {
                                            return None;
                                        }
                                        found = Some(e);
                                    }
                                }
                                found
                            }
                            _ => None,
                        });
                    let tuple_candidates: Vec<Vec<TypeId>> =
                        if !has_spread && let Some(ctx_ty) = contextual {
                            match self.store.get(ctx_ty).clone() {
                                Ty::Tuple(ts) if ts.len() == count => vec![ts],
                                Ty::Union(members) => members
                                    .into_iter()
                                    .filter_map(|m| match self.store.get(m).clone() {
                                        Ty::Tuple(ts) if ts.len() == count => Some(ts),
                                        _ => None,
                                    })
                                    .collect(),
                                _ => Vec::new(),
                            }
                        } else {
                            Vec::new()
                        };
                    let unique_tuple = (tuple_candidates.len() == 1).then(|| &tuple_candidates[0]);
                    let mut elem_tys = Vec::new();
                    for (idx, item) in items.iter().enumerate() {
                        match *item {
                            ArrayItem::Expr(e) => {
                                let item_ctx = unique_tuple
                                    .and_then(|ts| ts.get(idx).copied())
                                    .or(array_elem_ctx);
                                if let Expr::Ident { ref_id } = self.hir.exprs[e.0 as usize]
                                    && let Some(aliased_b) =
                                        self.hir.references[ref_id.0 as usize].resolved
                                {
                                    self.unannotated_arr_lit_bindings.remove(&aliased_b);
                                }
                                let t = self.infer_expr(e, env, item_ctx);
                                let should_keep_lit =
                                    item_ctx.is_some_and(|c| self.has_literal_type(c));
                                if should_keep_lit {
                                    elem_tys.push(t);
                                } else {
                                    elem_tys.push(self.store.widen_union_literals(t));
                                }
                            }
                            ArrayItem::Spread(e) => {
                                let t = self.infer_expr(e, env, None);
                                match self.store.get(t).clone() {
                                    Ty::Array(et) => elem_tys.push(et),
                                    Ty::Tuple(ts) => elem_tys.extend(ts),
                                    _ => {
                                        if let Some(et) = self.store.iterable_elem_ty(t) {
                                            elem_tys.push(et);
                                        } else {
                                            elem_tys.push(TypeStore::UNKNOWN);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let fact = if has_spread {
                        crate::heap::ArrayFact::unknown()
                    } else {
                        crate::heap::ArrayFact::literal(count)
                    };
                    self.pending_expr_fact = Some((expr_id, crate::heap::HeapFact::Array(fact)));
                    if !tuple_candidates.is_empty() && elem_tys.len() == count {
                        let cand_tuple = self.store.intern(Ty::Tuple(elem_tys.clone()));
                        if let Some(ctx_ty) = contextual
                            && self.store.is_assignable(cand_tuple, ctx_ty)
                        {
                            cand_tuple
                        } else {
                            let elem = if elem_tys.is_empty() {
                                TypeStore::NEVER
                            } else {
                                self.store.union(elem_tys)
                            };
                            self.store.array(elem)
                        }
                    } else {
                        let elem = if elem_tys.is_empty() {
                            TypeStore::NEVER
                        } else {
                            self.store.union(elem_tys)
                        };
                        self.store.array(elem)
                    }
                }
            }
            Expr::Object(props) => {
                let ty = self.infer_object_literal_with_opts(props, None, env, contextual, false);
                self.pending_expr_fact = Some((
                    expr_id,
                    crate::heap::HeapFact::Shape(crate::heap::ShapeFact::default()),
                ));
                ty
            }
            Expr::Member {
                object,
                prop,
                optional,
            } => self.infer_member(expr_id, *object, prop, *optional, env),
            Expr::Index {
                object,
                index,
                optional,
            } => {
                let obj_ty = if *optional {
                    self.infer_optional_chain_base(*object, env)
                } else {
                    self.infer_expr(*object, env, None)
                };
                let pre_update = match self.hir.exprs[index.0 as usize] {
                    Expr::Update {
                        target: Some(b),
                        is_inc: true,
                        is_prefix: false,
                        ..
                    } => Some((b, env.get_rev(b))),
                    _ => None,
                };
                let idx_ty = self.infer_expr(*index, env, None);
                if !*optional && !self.is_unconditional_entry_flow() {
                    self.mark_unguarded_dynamic_param_use(*object, env);
                    self.mark_unguarded_dynamic_param_use(*index, env);
                } else if !*optional {
                    self.mark_unguarded_dynamic_param_use(*index, env);
                }
                if !*optional
                    && let Some(path) = self.extract_access_path(expr_id)
                    && let Some(narrowed) = env.get_path(&path)
                {
                    return narrowed;
                }
                let in_bounds =
                    self.is_array_index_proven_in_bounds(*object, *index, idx_ty, pre_update, env);
                let unwrap_array_elem = |store: &mut TypeStore, ty: TypeId| -> Option<TypeId> {
                    match store.get(ty).clone() {
                        Ty::Array(elem) => Some(elem),
                        _ if store.readonly_array_elem(ty).is_some() => {
                            store.readonly_array_elem(ty)
                        }
                        Ty::Union(ms) => {
                            let mut elems = Vec::with_capacity(ms.len());
                            for m in ms {
                                if let Ty::Array(e) = store.get(m) {
                                    elems.push(*e);
                                } else {
                                    elems.push(store.readonly_array_elem(m)?);
                                }
                            }
                            if elems.is_empty() {
                                None
                            } else {
                                Some(store.union(elems))
                            }
                        }
                        _ => None,
                    }
                };
                if *optional && self.store.is_nullable(obj_ty) {
                    let non_null = self.store.remove_nullish(obj_ty);
                    let res = if in_bounds
                        && let Some(elem) = unwrap_array_elem(&mut self.store, non_null)
                    {
                        elem
                    } else {
                        self.infer_index_access(non_null, idx_ty, *index)
                    };
                    self.store.union([res, TypeStore::UNDEFINED])
                } else {
                    if !*optional && self.is_strict_nullish_deref(obj_ty) {
                        self.emit(
                            TypeDiagCode::NullableAccess,
                            *object,
                            self.format_nullable_access("Object", obj_ty),
                            Some(
                                "Narrow with a null check or use optional chaining `?.`"
                                    .to_string(),
                            ),
                        );
                    }
                    let base = if self.store.is_nullable(obj_ty) {
                        self.store.remove_nullish(obj_ty)
                    } else {
                        obj_ty
                    };
                    if in_bounds && let Some(elem) = unwrap_array_elem(&mut self.store, base) {
                        elem
                    } else {
                        if !*optional {
                            self.check_certified_dynamic_use(
                                expr_id,
                                *object,
                                base,
                                env,
                                "index access",
                            );
                            if self.options.certified
                                && let Some(elem) = unwrap_array_elem(&mut self.store, base)
                                && self.store.is_gradual(elem)
                            {
                                self.emit(
                                    TypeDiagCode::CertifiedGradualDowncast,
                                    expr_id,
                                    format!(
                                        "Unchecked index into gradual array `{}` may be `undefined` in certified mode",
                                        self.store.display(base)
                                    ),
                                    Some("Check index bounds or narrow the element before using it".to_string()),
                                );
                            }
                        }
                        self.infer_index_access(base, idx_ty, *index)
                    }
                }
            }
            Expr::Call {
                callee,
                args,
                optional,
            } => {
                let ty = self.infer_call(expr_id, *callee, args, *optional, env, contextual);
                self.check_certified_call(expr_id, *callee, args);
                self.invalidate_mutable_paths_after_call(*callee, env);
                self.propagate_arg_always_throws(expr_id, *callee, args, env, ty)
            }
            Expr::New { callee, args } => {
                self.check_certified_new(expr_id, *callee);
                let ty = self.infer_new(expr_id, *callee, args, env, contextual);
                self.invalidate_mutable_paths_after_call(*callee, env);
                self.propagate_arg_always_throws(expr_id, *callee, args, env, ty)
            }
            Expr::Sequence(exprs) => {
                let mut last = TypeStore::UNDEFINED;
                for &e in exprs {
                    last = self.infer_expr(e, env, None);
                }
                last
            }
            &Expr::Unary { op, arg } => self.infer_unary(expr_id, op, arg, env),
            &Expr::Binary { op, left, right } => self.infer_binary(expr_id, op, left, right, env),
            &Expr::Logical { op, left, right } => {
                self.infer_logical(op, left, right, env, contextual)
            }
            &Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                self.probe_eval_depth += 1;
                let test_ty = self.infer_expr(test, env, None);
                self.probe_eval_depth -= 1;
                self.check_misused_promise(test, test_ty);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.apply_condition_narrowing(test, true, &mut then_env);
                self.apply_condition_narrowing(test, false, &mut else_env);
                self.cond_eval_depth += 1;
                let t_ty = self.infer_expr(consequent, &mut then_env, contextual);
                let e_ty = self.infer_expr(alternate, &mut else_env, contextual);
                self.cond_eval_depth -= 1;
                self.store.union([t_ty, e_ty])
            }
            Expr::Assign { target, op, value } => {
                self.check_certified_assign(expr_id, target);
                self.infer_assign(expr_id, target.clone(), *op, *value, env)
            }
            Expr::Update {
                target,
                member,
                is_inc,
                is_prefix,
            } => {
                let (target, member, is_inc, is_prefix) =
                    (*target, member.clone(), *is_inc, *is_prefix);
                let delta = if is_inc { 1.0 } else { -1.0 };
                let bi_delta = if is_inc { 1 } else { -1 };
                if let Some(b) = target {
                    let bdata = &hir.bindings[b.0 as usize];
                    if matches!(
                        bdata.kind,
                        lyze_hir::BindingKind::Const | lyze_hir::BindingKind::Import
                    ) {
                        let name = bdata.name.clone();
                        self.emit(
                            TypeDiagCode::ConstReassign,
                            expr_id,
                            format!("Cannot reassign constant `{name}`"),
                            None,
                        );
                    }
                    let cur = env.get_binding(b);
                    let next = if cur == TypeStore::NEVER {
                        TypeStore::NEVER
                    } else if let Some(nd) = self.store.as_num_domain(cur) {
                        self.store
                            .refined_number(nd.add(&NumDomain::singleton(delta)))
                    } else if let Some(bd) = self.store.as_bigint_domain(cur) {
                        self.store
                            .refined_bigint(bd.add(&BigIntDomain::singleton(bi_delta)))
                    } else {
                        TypeStore::NUMBER
                    };
                    let old_rev = env.get_rev(b);
                    self.assign_binding_both(env, b, next);
                    if !is_inc {
                        let new_rev = env.get_rev(b);
                        env.refresh_upper_bound_rev_for_decrement(b, old_rev, new_rev);
                    }
                    if is_prefix { next } else { cur }
                } else if let Some((object, prop)) = member {
                    let _ = self.infer_expr(object, env, None);
                    if let Some(obj_path) = self.extract_access_path(object)
                        && let Some(full_path) = obj_path.extend(prop)
                    {
                        let cur = self.resolve_path_type(&full_path, env);
                        let next = if let Some(nd) = self.store.as_num_domain(cur) {
                            self.store
                                .refined_number(nd.add(&NumDomain::singleton(delta)))
                        } else if let Some(bd) = self.store.as_bigint_domain(cur) {
                            self.store
                                .refined_bigint(bd.add(&BigIntDomain::singleton(bi_delta)))
                        } else {
                            TypeStore::NUMBER
                        };
                        if obj_path.root == crate::infer::flow::AccessRoot::This {
                            env.bump_this_rev();
                        }
                        env.invalidate_path_children(&full_path);
                        env.narrow_path(full_path, next);
                        if is_prefix { next } else { cur }
                    } else {
                        TypeStore::NUMBER
                    }
                } else {
                    TypeStore::NUMBER
                }
            }
            &Expr::Await(inner) => {
                let inner_ctx = contextual.and_then(|c| {
                    if matches!(self.hir.exprs[inner.0 as usize], Expr::Call { .. }) {
                        Some(if matches!(self.store.get(c), Ty::Promise(_)) {
                            c
                        } else {
                            self.store.promise(c)
                        })
                    } else {
                        None
                    }
                });
                let t = self.infer_expr(inner, env, inner_ctx);
                let rejects = self.lookup_expr_rejects(inner);
                if !rejects.is_empty() {
                    if let Some((frame, _)) = self.throws_stack.last_mut() {
                        frame.extend(rejects.iter().copied());
                    }
                    let names = self.type_display_names(&rejects);
                    let err_boxes: Vec<Box<str>> =
                        names.iter().map(|s| Box::from(s.as_str())).collect();
                    self.call_throws
                        .insert(expr_id, crate::summary::CallThrowInfo::May(err_boxes));
                    let filtered = self.filter_undeclared_throws(&rejects);
                    if !filtered.is_empty() && self.should_emit_may_throw() {
                        let fnames = self.type_display_names(&filtered);
                        self.emit(
                            TypeDiagCode::MayThrow,
                            expr_id,
                            format!("Await may throw `{}`", fnames.join(" | ")),
                            Some("Wrap in `try { ... } catch` or attach `.catch(...)`".to_string()),
                        );
                    }
                }
                env.path_narrowings.clear();
                self.store.awaited(t)
            }
            &Expr::Yield { arg, delegate } => {
                let expected = self.yield_expected_stack.last().copied().flatten();
                let raw_ty = if let Some(inner) = arg {
                    self.infer_expr(inner, env, if delegate { None } else { expected })
                } else {
                    TypeStore::UNDEFINED
                };
                let yielded_ty = if delegate {
                    let elem = if self.in_async_fn {
                        self.store.async_iterable_elem_ty(raw_ty)
                    } else {
                        self.store.iterable_elem_ty(raw_ty)
                    };
                    elem.unwrap_or(raw_ty)
                } else if self.in_async_fn {
                    self.store.awaited(raw_ty)
                } else {
                    raw_ty
                };
                if let (Some(exp), Some(inner)) = (expected, arg)
                    && !self.store.is_assignable(yielded_ty, exp)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        inner,
                        format!(
                            "Type `{}` is not assignable to yielded type `{}`",
                            self.store.display(yielded_ty),
                            self.store.display(exp)
                        ),
                        None,
                    );
                }
                if let Some(frame) = self.yielded_stack.last_mut() {
                    frame.push(yielded_ty);
                }
                TypeStore::DYNAMIC_UNRESOLVED
            }
            Expr::Function(func) => {
                self.record_capture_certificates(expr_id, func, env);
                let ctx_sig = contextual.and_then(|cid| {
                    let clean = self.store.remove_nullish(cid);
                    match self.store.get(clean) {
                        Ty::Callable(c) => c.call_sigs.first().cloned(),
                        _ => None,
                    }
                });
                self.infer_function(func, env, ctx_sig.as_ref(), None)
            }
            Expr::Class(class) => self.infer_class(class, env),
            Expr::JsxElement => TypeStore::UNKNOWN,
            Expr::ImportMeta => {
                let resolve_fn = self.store.function(FnSig::simple(
                    vec![ParamTy {
                        name: "specifier".into(),
                        ty: TypeStore::STRING,
                        optional: false,
                    }],
                    None,
                    TypeStore::STRING,
                ));
                self.store.object(vec![
                    PropTy {
                        name: "url".into(),
                        ty: TypeStore::STRING,
                        optional: false,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    },
                    PropTy {
                        name: "dirname".into(),
                        ty: TypeStore::STRING,
                        optional: true,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    },
                    PropTy {
                        name: "filename".into(),
                        ty: TypeStore::STRING,
                        optional: true,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    },
                    PropTy {
                        name: "resolve".into(),
                        ty: resolve_fn,
                        optional: false,
                        readonly: false,
                        visibility: PropVisibility::Public,
                    },
                ])
            }
            Expr::Other => TypeStore::DYNAMIC_UNRESOLVED,
        };
        self.record_expr(expr_id, ty)
    }

    fn propagate_arg_always_throws(
        &mut self,
        expr_id: ExprId,
        callee: ExprId,
        args: &[lyze_hir::CallArg],
        env: &FlowEnv,
        ty: TypeId,
    ) -> TypeId {
        let mut always_errs: Option<Vec<Box<str>>> = None;
        for sub in std::iter::once(callee).chain(args.iter().map(|a| a.expr_id())) {
            if let Some(crate::summary::CallThrowInfo::Always(errs)) = self.call_throws.get(&sub) {
                always_errs = Some(errs.clone());
                break;
            }
        }
        if let Some(errs) = always_errs {
            self.call_throws
                .insert(expr_id, crate::summary::CallThrowInfo::Always(errs));
            return TypeStore::NEVER;
        }
        if env.terminated
            && matches!(
                self.call_throws.get(&expr_id),
                Some(crate::summary::CallThrowInfo::Never)
            )
        {
            self.call_throws.remove(&expr_id);
        }
        ty
    }
}
