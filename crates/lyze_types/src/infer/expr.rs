use std::collections::BTreeMap;

use lyze_hir::{
    ArrayItem, AssignOp, AssignTarget, BinaryOp, Expr, ExprId, LogicalOp, ObjectProp, UnaryOp,
};

use crate::domain::{BigIntDomain, NumDomain, StrDomain};
use crate::summary::{
    SymBinOp, ThrowState, eval_inline_add_throw, eval_inline_bigint_op_throw,
    eval_inline_template_throw,
};
use crate::ty::{PropTy, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx, TypeDiagCode};

const VALID_TYPEOF_STRINGS: &[&str] = &[
    "string",
    "number",
    "boolean",
    "bigint",
    "symbol",
    "undefined",
    "object",
    "function",
];

impl<'a> InferCtx<'a> {
    pub(super) fn infer_expr(
        &mut self,
        expr_id: ExprId,
        env: &mut FlowEnv,
        contextual: Option<TypeId>,
    ) -> TypeId {
        let expr = self.hir.exprs[expr_id.0 as usize].clone();
        let ty = match expr {
            Expr::Null => TypeStore::NULL,
            Expr::Undefined => TypeStore::UNDEFINED,
            Expr::Bool(b) => self.store.bool_lit(b),
            Expr::Number(bits) => self.store.number_lit(bits),
            Expr::Str(s) => self.store.string_lit(s),
            Expr::BigInt(opt) => match opt {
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
                    if let Some(err) = eval_inline_template_throw(&self.store, pt) {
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
                    let part_sd = self.expr_to_str_domain(pt);
                    acc = acc.concat(&part_sd);
                    if let Some(q) = quasis.get(i + 1) {
                        acc = acc.concat(&StrDomain::from_literal(q));
                    }
                }
                self.store.refined_string(acc)
            }
            Expr::Ident { ref_id } => {
                let (resolved, name, in_typeof) = {
                    let r = &self.hir.references[ref_id.0 as usize];
                    (r.resolved, r.name.clone(), r.in_typeof)
                };
                if let Some(b) = resolved {
                    env.get_binding(b)
                } else if let Some(&gty) = self.globals.get(&name) {
                    gty
                } else if let Some((gty, ctor_inst)) =
                    crate::stdlib_bridge::materialize_stdlib_global(
                        &mut self.store,
                        &name,
                        self.options.env,
                    )
                {
                    self.globals.insert(name.clone(), gty);
                    if let Some(inst) = ctor_inst {
                        self.builtins.ctor_instances.insert(name, inst);
                    }
                    gty
                } else if in_typeof {
                    TypeStore::UNDEFINED
                } else {
                    TypeStore::UNKNOWN
                }
            }
            Expr::This => self
                .this_stack
                .last()
                .copied()
                .unwrap_or(TypeStore::UNKNOWN),
            Expr::Array(items) => {
                let has_spread = items.iter().any(|i| matches!(i, ArrayItem::Spread(_)));
                let count = items.len();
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
                for (idx, item) in items.into_iter().enumerate() {
                    match item {
                        ArrayItem::Expr(e) => {
                            let item_ctx = unique_tuple.and_then(|ts| ts.get(idx).copied());
                            let t = self.infer_expr(e, env, item_ctx);
                            elem_tys.push(self.store.widen_union_literals(t));
                        }
                        ArrayItem::Spread(e) => {
                            let t = self.infer_expr(e, env, None);
                            match self.store.get(t).clone() {
                                Ty::Array(et) => elem_tys.push(et),
                                Ty::Tuple(ts) => elem_tys.extend(ts),
                                _ => elem_tys.push(TypeStore::UNKNOWN),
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
            Expr::Object(props) => {
                let ty = self.infer_object_literal(props, env);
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
            } => self.infer_member(expr_id, object, &prop, optional, env),
            Expr::Index {
                object,
                index,
                optional,
            } => {
                let obj_ty = self.infer_expr(object, env, None);
                let idx_ty = self.infer_expr(index, env, None);
                let in_bounds = self.is_array_index_proven_in_bounds(object, index, idx_ty, env);
                if optional && self.store.is_nullable(obj_ty) {
                    let non_null = self.store.remove_nullish(obj_ty);
                    let res = if in_bounds && let Ty::Array(elem) = self.store.get(non_null).clone()
                    {
                        elem
                    } else {
                        self.infer_index_access(non_null, idx_ty, index)
                    };
                    self.store.union([res, TypeStore::UNDEFINED])
                } else {
                    if !optional && self.is_strict_nullish_deref(obj_ty) {
                        self.emit(
                            TypeDiagCode::NullableAccess,
                            object,
                            format!("Object is possibly `{}`", self.store.display(obj_ty)),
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
                    if in_bounds && let Ty::Array(elem) = self.store.get(base).clone() {
                        elem
                    } else {
                        self.infer_index_access(base, idx_ty, index)
                    }
                }
            }
            Expr::Call {
                callee,
                args,
                optional,
            } => self.infer_call(expr_id, callee, &args, optional, env),
            Expr::New { callee, args } => self.infer_new(expr_id, callee, &args, env),
            Expr::Unary { op, arg } => self.infer_unary(expr_id, op, arg, env),
            Expr::Binary { op, left, right } => self.infer_binary(expr_id, op, left, right, env),
            Expr::Logical { op, left, right } => self.infer_logical(op, left, right, env),
            Expr::Conditional {
                test,
                consequent,
                alternate,
            } => {
                let _ = self.infer_expr(test, env, None);
                let mut then_env = env.clone();
                let mut else_env = env.clone();
                self.apply_condition_narrowing(test, true, &mut then_env);
                self.apply_condition_narrowing(test, false, &mut else_env);
                let t_ty = self.infer_expr(consequent, &mut then_env, contextual);
                let e_ty = self.infer_expr(alternate, &mut else_env, contextual);
                self.store.union([t_ty, e_ty])
            }
            Expr::Assign { target, op, value } => {
                self.infer_assign(expr_id, target, op, value, env)
            }
            Expr::Update { target, is_inc } => {
                let delta = if is_inc { 1.0 } else { -1.0 };
                if let Some(b) = target {
                    let cur = env.get_binding(b);
                    let next = if let Some(nd) = self.store.as_num_domain(cur) {
                        self.store
                            .refined_number(nd.add(&NumDomain::singleton(delta)))
                    } else if let Some(bd) = self.store.as_bigint_domain(cur) {
                        let d = if is_inc { 1 } else { -1 };
                        self.store
                            .refined_bigint(bd.add(&BigIntDomain::singleton(d)))
                    } else {
                        TypeStore::NUMBER
                    };
                    self.assign_binding_both(env, b, next);
                    next
                } else {
                    TypeStore::NUMBER
                }
            }
            Expr::Await(inner) => {
                let t = self.infer_expr(inner, env, None);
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
                    if self.should_emit_may_throw() {
                        self.emit(
                            TypeDiagCode::MayThrow,
                            expr_id,
                            format!("Await may throw `{}`", names.join(" | ")),
                            Some("Wrap in `try { ... } catch` or attach `.catch(...)`".to_string()),
                        );
                    }
                }
                self.store.awaited(t)
            }
            Expr::Function(func) => {
                let ctx_sig = contextual.and_then(|cid| match self.store.get(cid) {
                    Ty::Function(s) => Some(s.clone()),
                    _ => None,
                });
                self.infer_function(&func, env, ctx_sig.as_ref(), None)
            }
            Expr::Class(class) => self.infer_class(&class, env),
            Expr::JsxElement => TypeStore::UNKNOWN,
            Expr::Other => TypeStore::UNKNOWN,
        };
        self.record_expr(expr_id, ty)
    }

    fn infer_object_literal(&mut self, props: Vec<ObjectProp>, env: &mut FlowEnv) -> TypeId {
        let mut map: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        let mut index_sig: Option<TypeId> = None;
        let mut deferred_methods: Vec<(Box<str>, ExprId)> = Vec::new();

        for prop in props {
            match prop {
                ObjectProp::Prop { key, value } => {
                    if matches!(self.hir.exprs[value.0 as usize], Expr::Function(_)) {
                        deferred_methods.push((key, value));
                    } else {
                        let t = self.infer_expr(value, env, None);
                        let widened = self.store.widen_union_literals(t);
                        map.insert(key, widened);
                    }
                }
                ObjectProp::Computed { key, value } => {
                    let key_ty = self.infer_expr(key, env, None);
                    let val_ty = self.infer_expr(value, env, None);
                    let widened = self.store.widen_union_literals(val_ty);
                    if let Ty::StringLiteral(name) = self.store.get(key_ty).clone() {
                        map.insert(name, widened);
                    } else {
                        index_sig = Some(match index_sig {
                            Some(prev) => self.store.union([prev, widened]),
                            None => widened,
                        });
                    }
                }
                ObjectProp::Spread(e) => {
                    let t = self.infer_expr(e, env, None);
                    if let Ty::Object(obj) = self.store.get(t).clone() {
                        for p in obj.properties {
                            map.insert(p.name, p.ty);
                        }
                        if let Some(isig) = obj.index_signature {
                            index_sig = Some(match index_sig {
                                Some(prev) => self.store.union([prev, isig]),
                                None => isig,
                            });
                        }
                    } else {
                        index_sig = Some(TypeStore::ANY);
                    }
                }
            }
        }

        if !deferred_methods.is_empty() {
            let props_vec = map
                .iter()
                .map(|(name, &ty)| PropTy {
                    name: name.clone(),
                    ty,
                    optional: false,
                    readonly: false,
                })
                .collect();
            let partial_obj = self.store.object_full(props_vec, index_sig, None);
            for (key, value) in deferred_methods {
                self.this_stack.push(partial_obj);
                let t = self.infer_expr(value, env, None);
                self.this_stack.pop();
                map.insert(key, t);
            }
        }

        let props_vec = map
            .into_iter()
            .map(|(name, ty)| PropTy {
                name,
                ty,
                optional: false,
                readonly: false,
            })
            .collect();
        self.store.object_full(props_vec, index_sig, None)
    }

    fn infer_unary(
        &mut self,
        expr_id: ExprId,
        op: UnaryOp,
        arg: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let arg_ty = self.infer_expr(arg, env, None);
        match op {
            UnaryOp::Typeof => TypeStore::STRING,
            UnaryOp::Not => TypeStore::BOOLEAN,
            UnaryOp::Delete => {
                match self.hir.exprs[arg.0 as usize].clone() {
                    Expr::Member { object, prop, .. } => {
                        if !self.check_frozen_mutation(
                            expr_id,
                            object,
                            &format!("delete property `{prop}`"),
                            env,
                        ) && let Some(alloc) = self.expr_alloc_id(object, env)
                        {
                            if let Some(crate::heap::HeapFact::Shape(sf)) = env.heap.get_mut(alloc)
                            {
                                sf.delete_prop(&prop);
                            }
                            self.bump_heap_rev(env, alloc);
                        }
                    }
                    Expr::Index { object, .. } => {
                        if !self.check_frozen_mutation(expr_id, object, "delete element", env)
                            && let Some(alloc) = self.expr_alloc_id(object, env)
                        {
                            if let Some(crate::heap::HeapFact::Array(af)) = env.heap.get_mut(alloc)
                            {
                                af.dense = false;
                            }
                            self.bump_heap_rev(env, alloc);
                        }
                    }
                    _ => {}
                }
                TypeStore::BOOLEAN
            }
            UnaryOp::Neg => {
                if let Some(nd) = self.store.as_num_domain(arg_ty) {
                    self.store.refined_number(nd.neg())
                } else if let Some(bd) = self.store.as_bigint_domain(arg_ty) {
                    self.store.refined_bigint(bd.neg())
                } else {
                    TypeStore::NUMBER
                }
            }
            UnaryOp::Plus | UnaryOp::BitNot => TypeStore::NUMBER,
            UnaryOp::Void => TypeStore::UNDEFINED,
        }
    }

    fn expr_to_str_domain(&self, ty: TypeId) -> StrDomain {
        if let Some(sd) = self.store.as_str_domain(ty) {
            return sd;
        }
        if let Some(nd) = self.store.as_num_domain(ty) {
            if let Some(bits) = nd.singleton_f64() {
                let s = crate::domain::num::format_num(f64::from_bits(bits));
                return StrDomain::from_literal(&s);
            }
            return StrDomain::non_empty();
        }
        if let Some(bd) = self.store.as_bigint_domain(ty) {
            if let Some(v) = bd.singleton_value() {
                return StrDomain::from_literal(&v.to_string());
            }
            return StrDomain::non_empty();
        }
        match self.store.get(ty) {
            Ty::BoolLiteral(true) => StrDomain::from_literal("true"),
            Ty::BoolLiteral(false) => StrDomain::from_literal("false"),
            Ty::Null => StrDomain::from_literal("null"),
            Ty::Undefined => StrDomain::from_literal("undefined"),
            _ => StrDomain::top(),
        }
    }

    fn infer_add_type(&mut self, l_ty: TypeId, r_ty: TypeId) -> TypeId {
        if self.is_string_like(l_ty) || self.is_string_like(r_ty) {
            if (self.is_string_like(l_ty) && self.is_string_like(r_ty))
                || (matches!(
                    self.store.get(l_ty),
                    Ty::StringLiteral(_) | Ty::RefinedString(_)
                ) && self.store.as_num_domain(r_ty).is_some())
                || (matches!(
                    self.store.get(r_ty),
                    Ty::StringLiteral(_) | Ty::RefinedString(_)
                ) && self.store.as_num_domain(l_ty).is_some())
            {
                let ls = self.expr_to_str_domain(l_ty);
                let rs = self.expr_to_str_domain(r_ty);
                return self.store.refined_string(ls.concat(&rs));
            }
            TypeStore::STRING
        } else if self.is_bigint_like(l_ty) && self.is_bigint_like(r_ty) {
            if let (Some(lb), Some(rb)) = (
                self.store.as_bigint_domain(l_ty),
                self.store.as_bigint_domain(r_ty),
            ) {
                self.store.refined_bigint(lb.add(&rb))
            } else {
                TypeStore::BIGINT
            }
        } else if self.is_number_or_bool_like(l_ty) && self.is_number_or_bool_like(r_ty) {
            if let (Some(ln), Some(rn)) = (
                self.store.as_num_domain(l_ty),
                self.store.as_num_domain(r_ty),
            ) {
                self.store.refined_number(ln.add(&rn))
            } else {
                TypeStore::NUMBER
            }
        } else if self.store.is_gradual(l_ty) || self.store.is_gradual(r_ty) {
            TypeStore::ANY
        } else {
            TypeStore::UNKNOWN
        }
    }

    fn infer_binary(
        &mut self,
        expr_id: ExprId,
        op: BinaryOp,
        left: ExprId,
        right: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let l_ty = self.infer_expr(left, env, None);
        let r_ty = self.infer_expr(right, env, None);
        match op {
            BinaryOp::Add => {
                if let Some(err) = eval_inline_add_throw(&self.store, l_ty, r_ty) {
                    if !self.in_expected_throw {
                        self.emit(
                            TypeDiagCode::AlwaysThrows,
                            expr_id,
                            format!(
                                "Operation `+` between `{}` and `{}` always throws {}",
                                self.store.display(l_ty),
                                self.store.display(r_ty),
                                err.display_name()
                            ),
                            None,
                        );
                    }
                    return TypeStore::NEVER;
                }
                self.infer_add_type(l_ty, r_ty)
            }
            BinaryOp::Sub => {
                if let (Some(lb), Some(rb)) = (
                    self.store.as_bigint_domain(l_ty),
                    self.store.as_bigint_domain(r_ty),
                ) {
                    self.store.refined_bigint(lb.sub(&rb))
                } else if let (Some(ln), Some(rn)) = (
                    self.store.as_num_domain(l_ty),
                    self.store.as_num_domain(r_ty),
                ) {
                    self.store.refined_number(ln.sub(&rn))
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Mul => {
                if let (Some(lb), Some(rb)) = (
                    self.store.as_bigint_domain(l_ty),
                    self.store.as_bigint_domain(r_ty),
                ) {
                    self.store.refined_bigint(lb.mul(&rb))
                } else if let (Some(ln), Some(rn)) = (
                    self.store.as_num_domain(l_ty),
                    self.store.as_num_domain(r_ty),
                ) {
                    self.store.refined_number(ln.mul(&rn))
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Div => {
                if let Some(ThrowState::Always(errs)) =
                    eval_inline_bigint_op_throw(&self.store, SymBinOp::Div, l_ty, r_ty)
                {
                    if !self.in_expected_throw {
                        self.emit(
                            TypeDiagCode::AlwaysThrows,
                            expr_id,
                            format!(
                                "BigInt division by zero always throws {}",
                                errs[0].display_name()
                            ),
                            None,
                        );
                    }
                    return TypeStore::NEVER;
                }
                if let (Some(lb), Some(rb)) = (
                    self.store.as_bigint_domain(l_ty),
                    self.store.as_bigint_domain(r_ty),
                ) {
                    self.store.refined_bigint(lb.div(&rb))
                } else if let (Some(ln), Some(rn)) = (
                    self.store.as_num_domain(l_ty),
                    self.store.as_num_domain(r_ty),
                ) {
                    self.store.refined_number(ln.div(&rn))
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Mod => {
                if let Some(ThrowState::Always(errs)) =
                    eval_inline_bigint_op_throw(&self.store, SymBinOp::Mod, l_ty, r_ty)
                {
                    if !self.in_expected_throw {
                        self.emit(
                            TypeDiagCode::AlwaysThrows,
                            expr_id,
                            format!(
                                "BigInt remainder by zero always throws {}",
                                errs[0].display_name()
                            ),
                            None,
                        );
                    }
                    return TypeStore::NEVER;
                }
                if let (Some(ln), Some(rn)) = (
                    self.store.as_num_domain(l_ty),
                    self.store.as_num_domain(r_ty),
                ) {
                    self.store.refined_number(ln.rem(&rn))
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Pow => {
                if let Some(ThrowState::Always(errs)) =
                    eval_inline_bigint_op_throw(&self.store, SymBinOp::Pow, l_ty, r_ty)
                {
                    if !self.in_expected_throw {
                        self.emit(
                            TypeDiagCode::AlwaysThrows,
                            expr_id,
                            format!(
                                "BigInt negative exponent always throws {}",
                                errs[0].display_name()
                            ),
                            None,
                        );
                    }
                    return TypeStore::NEVER;
                }
                if let (Some(ln), Some(rn)) = (
                    self.store.as_num_domain(l_ty),
                    self.store.as_num_domain(r_ty),
                ) {
                    self.store.refined_number(ln.pow(&rn))
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::BitOr => {
                if matches!(self.store.get(r_ty), Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0)
                    || matches!(self.store.get(l_ty), Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0)
                {
                    self.store.refined_number(NumDomain::int32())
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::Ushr => {
                if matches!(self.store.get(r_ty), Ty::NumberLiteral(bits) if f64::from_bits(*bits) == 0.0)
                {
                    self.store.refined_number(NumDomain::uint32())
                } else {
                    TypeStore::NUMBER
                }
            }
            BinaryOp::BitAnd | BinaryOp::BitXor | BinaryOp::Shl | BinaryOp::Shr => {
                TypeStore::NUMBER
            }
            BinaryOp::StrictEq | BinaryOp::StrictNeq => {
                self.check_typeof_typo(expr_id, left, right);
                if self.store.is_disjoint(l_ty, r_ty) {
                    self.emit(
                        TypeDiagCode::ImpossibleComparison,
                        expr_id,
                        format!(
                            "Comparison between `{}` and `{}` appears unintentional because the types have no overlap",
                            self.store.display(l_ty),
                            self.store.display(r_ty)
                        ),
                        None,
                    );
                }
                TypeStore::BOOLEAN
            }
            BinaryOp::Eq | BinaryOp::Neq => {
                self.check_typeof_typo(expr_id, left, right);
                TypeStore::BOOLEAN
            }
            BinaryOp::Lt
            | BinaryOp::Lte
            | BinaryOp::Gt
            | BinaryOp::Gte
            | BinaryOp::In
            | BinaryOp::Instanceof => TypeStore::BOOLEAN,
        }
    }

    fn check_typeof_typo(&mut self, expr_id: ExprId, left: ExprId, right: ExprId) {
        let pair = if matches!(
            self.hir.exprs[left.0 as usize],
            Expr::Unary {
                op: UnaryOp::Typeof,
                ..
            }
        ) {
            Some(right)
        } else if matches!(
            self.hir.exprs[right.0 as usize],
            Expr::Unary {
                op: UnaryOp::Typeof,
                ..
            }
        ) {
            Some(left)
        } else {
            None
        };
        if let Some(str_expr) = pair
            && let Expr::Str(s) = self.hir.exprs[str_expr.0 as usize].clone()
            && !VALID_TYPEOF_STRINGS.contains(&&*s)
        {
            self.emit(
                TypeDiagCode::ImpossibleComparison,
                expr_id,
                format!("`typeof` will never return \"{s}\""),
                Some(format!(
                    "Valid values are: {}",
                    VALID_TYPEOF_STRINGS.join(", ")
                )),
            );
        }
    }

    fn is_string_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_string_like(m))
            }
            _ => false,
        }
    }

    fn is_bigint_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::BigInt | Ty::RefinedBigInt(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_bigint_like(m))
            }
            _ => false,
        }
    }

    fn is_number_or_bool_like(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Number
            | Ty::NumberLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::Boolean
            | Ty::BoolLiteral(_) => true,
            Ty::Union(members) => {
                !members.is_empty() && members.iter().all(|&m| self.is_number_or_bool_like(m))
            }
            _ => false,
        }
    }

    fn infer_logical(
        &mut self,
        op: LogicalOp,
        left: ExprId,
        right: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let l_ty = self.infer_expr(left, env, None);
        let mut r_env = env.clone();
        match op {
            LogicalOp::And => {
                self.apply_condition_narrowing(left, true, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                let falsy_l = self.store.keep_falsy(l_ty);
                self.store.union([falsy_l, r_ty])
            }
            LogicalOp::Or => {
                self.apply_condition_narrowing(left, false, &mut r_env);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                let truthy_l = self.store.keep_truthy(l_ty);
                self.store.union([truthy_l, r_ty])
            }
            LogicalOp::NullishCoalesce => {
                let non_null_l = self.store.remove_nullish(l_ty);
                let r_ty = self.infer_expr(right, &mut r_env, None);
                self.store.union([non_null_l, r_ty])
            }
        }
    }

    fn infer_assign(
        &mut self,
        expr_id: ExprId,
        target: AssignTarget,
        op: AssignOp,
        value: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        let is_on_handler = matches!(
            &target,
            AssignTarget::Member { prop, .. } if super::temporal::is_event_handler_prop(prop)
        );
        let val_ty = if is_on_handler
            && let Expr::Function(func) = self.hir.exprs[value.0 as usize].clone()
        {
            let ty = self.infer_entrypoint_function(&func, env);
            self.record_expr(value, ty)
        } else {
            self.infer_expr(value, env, None)
        };
        let widened = self.store.widen_union_literals(val_ty);
        match target {
            AssignTarget::Binding { binding, .. } => {
                if let Some(b) = binding {
                    let result_ty = match op {
                        AssignOp::Assign => val_ty,
                        AssignOp::AddAssign => {
                            let cur = env.get_binding(b);
                            self.infer_add_type(cur, widened)
                        }
                        AssignOp::OtherAssign => TypeStore::NUMBER,
                    };
                    self.assign_binding_both(env, b, result_ty);
                    if matches!(op, AssignOp::Assign) {
                        if let Some((pid, fact)) = self.pending_expr_fact.take()
                            && pid == value
                        {
                            let alloc = env.heap.alloc(fact);
                            env.heap.set_binding_alloc(b, Some(alloc));
                        } else if let Some(src_alloc) = self.expr_alloc_id(value, env) {
                            env.heap.set_binding_alloc(b, Some(src_alloc));
                        } else {
                            env.heap.set_binding_alloc(b, None);
                        }
                        self.capture_predicate_alias(b, value, env);
                        let rejects = self.lookup_expr_rejects(value);
                        if rejects.is_empty() {
                            self.binding_rejects.remove(&b);
                        } else {
                            self.binding_rejects.insert(b, rejects);
                        }
                    }
                    return result_ty;
                }
                val_ty
            }
            AssignTarget::Member { object, prop } => {
                if self.check_frozen_mutation(
                    expr_id,
                    object,
                    &format!("assign property `{prop}`"),
                    env,
                ) {
                    return TypeStore::NEVER;
                }
                if let Expr::Ident { ref_id } = self.hir.exprs[object.0 as usize]
                    && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                {
                    if let Some(alloc) = env.heap.binding_alloc(b) {
                        if let Some(crate::heap::HeapFact::Shape(sf)) = env.heap.get_mut(alloc) {
                            sf.set_prop(prop.clone(), widened);
                        }
                        self.bump_heap_rev(env, alloc);
                    }
                    if let Some(map) = self.empty_obj_bindings.get_mut(&b) {
                        map.entry(prop.clone())
                            .and_modify(|old| {
                                *old = self.store.union([*old, widened]);
                            })
                            .or_insert(widened);
                        let new_obj = self.store.build_object_from_map(
                            map.iter().map(|(k, &v)| (k.clone(), (v, false))).collect(),
                            None,
                        );
                        self.define_binding_both(env, b, new_obj);
                        self.record_expr(object, new_obj);
                        return val_ty;
                    }
                    let obj_ty = env.get_binding(b);
                    if matches!(self.store.get(obj_ty), Ty::Object(_)) {
                        let merged = self.store.merge_object_prop(obj_ty, &prop, widened);
                        self.assign_binding_both(env, b, merged);
                    }
                    env.member_narrowings.remove(&(b, prop));
                } else {
                    let _ = self.infer_expr(object, env, None);
                }
                val_ty
            }
            AssignTarget::Index { object, index } => {
                if self.check_frozen_mutation(expr_id, object, "assign index", env) {
                    return TypeStore::NEVER;
                }
                let _ = self.infer_expr(object, env, None);
                let _ = self.infer_expr(index, env, None);
                if let Some(alloc) = self.expr_alloc_id(object, env) {
                    self.bump_heap_rev(env, alloc);
                }
                val_ty
            }
            AssignTarget::Other => val_ty,
        }
    }
}
