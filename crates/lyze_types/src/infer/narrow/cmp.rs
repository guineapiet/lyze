use lyze_hir::{Expr, ExprId, UnaryOp};

use crate::builtins::lookup_member_on_type;
use crate::domain::{CmpMask, NumDomain, SymbolDomain};
use crate::summary::GuardAtom;
use crate::ty::{FnSig, Ty, TypeId, TypeStore};

use super::NarrowTarget;
use crate::infer::flow::{AccessPath, AccessRoot};
use crate::infer::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(super) fn keep_nullish(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Error => cur,
            Ty::Null => TypeStore::NULL,
            Ty::Undefined | Ty::Void => TypeStore::UNDEFINED,
            Ty::Any | Ty::Unknown | Ty::Dynamic(_) => {
                self.store.union([TypeStore::NULL, TypeStore::UNDEFINED])
            }
            Ty::Union(members) => {
                let mut kept = Vec::new();
                for m in members {
                    if matches!(self.store.get(m), Ty::Null | Ty::Undefined | Ty::Void) {
                        kept.push(m);
                    }
                }
                if kept.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.store.union(kept)
                }
            }
            _ => TypeStore::NEVER,
        }
    }

    pub(in crate::infer) fn resolve_ctor_instance(
        &mut self,
        expr_id: ExprId,
        env: &FlowEnv,
    ) -> Option<TypeId> {
        match self.hir.exprs[expr_id.0 as usize] {
            Expr::Ident { ref_id } => {
                let (resolved, name) = {
                    let r = &self.hir.references[ref_id.0 as usize];
                    (r.resolved, r.name.clone())
                };
                if let Some(b) = resolved {
                    if let Some(&inst) = self.class_instances.get(&b) {
                        return Some(inst);
                    }
                    let binding_ty = env.get_binding(b);
                    if let Ty::Callable(c) = self.store.get(binding_ty).clone() {
                        if let Some(proto) = c.prototype_ty {
                            return Some(proto);
                        }
                        if let Some(sig) = c.ctor_sigs.first() {
                            return Some(sig.ret);
                        }
                        if let Some(nom) = c.nominal {
                            return self
                                .store
                                .hydrate_nominal(nom)
                                .or_else(|| self.store.nominal_instance_ty(nom));
                        }
                    }
                }
                if resolved.is_none() {
                    if let Some(&inst) = self.builtins.ctor_instances.get(&name) {
                        return Some(inst);
                    }
                    if let Some((gty, Some(inst))) = crate::stdlib_bridge::materialize_stdlib_global(
                        &mut self.store,
                        &name,
                        self.options.env,
                    ) {
                        self.globals.insert(name.clone(), gty);
                        self.builtins.ctor_instances.insert(name, inst);
                        return Some(inst);
                    }
                }
                None
            }
            Expr::Member { .. } => {
                let ty = self.expr_types[expr_id.0 as usize];
                if let Ty::Callable(c) = self.store.get(ty).clone() {
                    return c
                        .prototype_ty
                        .or_else(|| c.ctor_sigs.first().map(|s| s.ret))
                        .or_else(|| {
                            c.nominal.and_then(|n| {
                                self.store
                                    .hydrate_nominal(n)
                                    .or_else(|| self.store.nominal_instance_ty(n))
                            })
                        });
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn apply_typeof_narrowing(
        &mut self,
        typeof_expr: ExprId,
        str_expr: ExprId,
        eq: bool,
        env: &mut FlowEnv,
    ) -> bool {
        let Expr::Unary {
            op: UnaryOp::Typeof,
            arg,
        } = self.hir.exprs[typeof_expr.0 as usize]
        else {
            return false;
        };
        let Expr::Str(tag) = self.hir.exprs[str_expr.0 as usize].clone() else {
            return false;
        };
        let Some(target) = self.extract_binding_or_member(arg) else {
            return false;
        };
        let cur = self.get_target_type(&target, env);
        let mut next = self.narrow_by_typeof(cur, &tag, eq);
        if matches!(target, NarrowTarget::Path(ref p) if !p.props.is_empty())
            && matches!(self.store.get(cur), Ty::Unknown)
            && !eq
            && &*tag == "undefined"
        {
            next = TypeStore::DYNAMIC_OPEN_PROP;
        }
        self.set_target_type(&target, next, env);
        true
    }

    fn matches_typeof_tag(&self, ty: TypeId, tag: &str) -> bool {
        if let Ty::TypeParam(idx) = self.store.get(ty) {
            if let Some(bound) = self.store.type_param_bound(*idx) {
                return self.matches_typeof_tag(bound, tag);
            }
            return tag == "object";
        }
        match tag {
            "string" => matches!(
                self.store.get(ty),
                Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
            ),
            "number" => matches!(
                self.store.get(ty),
                Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_)
            ),
            "boolean" => matches!(self.store.get(ty), Ty::Boolean | Ty::BoolLiteral(_)),
            "bigint" => matches!(self.store.get(ty), Ty::BigInt | Ty::RefinedBigInt(_)),
            "symbol" => matches!(self.store.get(ty), Ty::Symbol | Ty::RefinedSymbol(_)),
            "undefined" => matches!(self.store.get(ty), Ty::Undefined | Ty::Void),
            "function" => matches!(self.store.get(ty), Ty::Callable(_)),
            "object" => matches!(
                self.store.get(ty),
                Ty::Object(_)
                    | Ty::Array(_)
                    | Ty::Tuple(_)
                    | Ty::Null
                    | Ty::Map(_, _)
                    | Ty::Set(_)
                    | Ty::Promise(_)
            ),
            _ => true,
        }
    }

    fn narrow_by_typeof(&mut self, cur: TypeId, tag: &str, eq: bool) -> TypeId {
        if matches!(self.store.get(cur), Ty::Error) {
            return cur;
        }
        let target_ty = match tag {
            "string" => TypeStore::STRING,
            "number" => TypeStore::NUMBER,
            "boolean" => TypeStore::BOOLEAN,
            "bigint" => TypeStore::BIGINT,
            "symbol" => TypeStore::SYMBOL,
            "undefined" => TypeStore::UNDEFINED,
            "function" => self.store.function(FnSig::simple(
                vec![],
                Some(TypeStore::DYNAMIC_UNRESOLVED),
                TypeStore::DYNAMIC_UNRESOLVED,
            )),
            "object" => TypeStore::UNKNOWN,
            _ => return cur,
        };
        if matches!(self.store.get(cur), Ty::Unknown | Ty::Any | Ty::Dynamic(_)) {
            return if eq && tag != "object" {
                target_ty
            } else {
                cur
            };
        }
        if let Ty::TypeParam(idx) = self.store.get(cur).clone() {
            return match self.store.type_param_bound(idx) {
                Some(bound) if self.narrow_by_typeof(bound, tag, eq) == TypeStore::NEVER => {
                    TypeStore::NEVER
                }
                _ => cur,
            };
        }
        if let Ty::Union(members) = self.store.get(cur).clone() {
            let has_gradual = members
                .iter()
                .any(|&m| matches!(self.store.get(m), Ty::Unknown | Ty::Any | Ty::Dynamic(_)));
            let mut kept: Vec<TypeId> = members
                .into_iter()
                .filter(|&m| {
                    if !eq && let Ty::TypeParam(idx) = self.store.get(m).clone() {
                        return match self.store.type_param_bound(idx) {
                            Some(bound) => {
                                self.narrow_by_typeof(bound, tag, eq) != TypeStore::NEVER
                            }
                            None => true,
                        };
                    }
                    let matches_tag = self.matches_typeof_tag(m, tag);
                    if eq { matches_tag } else { !matches_tag }
                })
                .collect();
            if eq && has_gradual && tag != "object" && !kept.contains(&target_ty) {
                kept.push(target_ty);
            }
            return self.store.union(kept);
        }
        let matches_tag = self.matches_typeof_tag(cur, tag);
        if eq {
            if matches_tag { cur } else { TypeStore::NEVER }
        } else if matches_tag {
            TypeStore::NEVER
        } else {
            cur
        }
    }

    pub(in crate::infer) fn is_unit_type(&self, id: TypeId) -> bool {
        match self.store.get(id) {
            Ty::Null
            | Ty::Undefined
            | Ty::StringLiteral(_)
            | Ty::NumberLiteral(_)
            | Ty::BoolLiteral(_) => true,
            Ty::RefinedBigInt(bd) => bd.singleton_value().is_some(),
            Ty::RefinedSymbol(sd) => {
                matches!(sd, SymbolDomain::Unique(_) | SymbolDomain::Registered(_))
            }
            _ => false,
        }
    }

    pub(super) fn apply_relational_narrowing(
        &mut self,
        target: &NarrowTarget,
        rhs: TypeId,
        mask: CmpMask,
        env: &mut FlowEnv,
    ) {
        if let NarrowTarget::Path(path) = target
            && path.props.len() == 1
            && &*path.props[0] == "length"
            && let AccessRoot::Binding(b) = path.root
            && let Some(c_bits) = self
                .store
                .as_num_domain(rhs)
                .and_then(|d| d.singleton_f64())
        {
            let cur_obj = env.get_binding(b);
            if let Some(sd) = self.store.as_str_domain(cur_obj) {
                let next_sd = sd.narrow_length_cmp(mask, f64::from_bits(c_bits));
                let next_str = self.store.refined_string(next_sd);
                env.narrow_binding(b, next_str);
            }
        }
        let cur = self.get_target_type(target, env);
        if let Some(c_bits) = self
            .store
            .as_num_domain(rhs)
            .and_then(|d| d.singleton_f64())
        {
            let nd = self
                .store
                .as_num_domain(cur)
                .or_else(|| matches!(self.store.get(cur), Ty::Dynamic(_)).then(NumDomain::top));
            if let Some(nd) = nd {
                let next_nd = nd.narrow_cmp(mask, f64::from_bits(c_bits));
                let next = self.store.refined_number(next_nd);
                if !(next == cur && matches!(self.store.get(cur), Ty::Unknown)) {
                    self.set_target_type(target, next, env);
                }
                return;
            }
        }
        if let Some(c) = self
            .store
            .as_bigint_domain(rhs)
            .and_then(|d| d.singleton_value())
            && let Some(bd) = self.store.as_bigint_domain(cur)
        {
            let next_bd = bd.narrow_cmp(mask, c);
            let next = self.store.refined_bigint(next_bd);
            if !(next == cur && matches!(self.store.get(cur), Ty::Unknown)) {
                self.set_target_type(target, next, env);
            }
        }
    }

    pub(in crate::infer) fn apply_equality_narrowing(
        &mut self,
        target: &NarrowTarget,
        rhs: TypeId,
        eq: bool,
        env: &mut FlowEnv,
    ) {
        let rhs_is_unit = self.is_unit_type(rhs);
        if let NarrowTarget::Path(path) = target
            && let Some(prop) = path.props.last()
        {
            let parent_path = AccessPath {
                root: path.root.clone(),
                props: path.props[..path.props.len() - 1].to_vec(),
            };
            let base_ty = self.resolve_path_type(&parent_path, env);
            if let Ty::Union(members) = self.store.get(base_ty).clone() {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| {
                        let Some(pt) = lookup_member_on_type(&mut self.store, m, prop) else {
                            return if eq {
                                matches!(self.store.get(rhs), Ty::Undefined)
                            } else {
                                true
                            };
                        };
                        if eq {
                            !self.store.is_disjoint(pt, rhs)
                        } else if rhs_is_unit {
                            pt != rhs
                        } else {
                            true
                        }
                    })
                    .collect();
                if !kept.is_empty() {
                    let narrowed_obj = self.store.union(kept);
                    if let Some(b) = parent_path.as_binding() {
                        env.narrow_binding(b, narrowed_obj);
                    } else if !parent_path.props.is_empty() {
                        env.narrow_path(parent_path, narrowed_obj);
                    }
                }
            } else if eq
                && base_ty == TypeStore::UNKNOWN
                && prop.as_ref() == "name"
                && let Ty::StringLiteral(s) = self.store.get(rhs).clone()
                && matches!(
                    s.as_ref(),
                    "Error"
                        | "TypeError"
                        | "RangeError"
                        | "SyntaxError"
                        | "ReferenceError"
                        | "URIError"
                        | "EvalError"
                )
            {
                let err_ty = self
                    .builtins
                    .ctor_instances
                    .get("Error")
                    .copied()
                    .or_else(|| {
                        crate::stdlib_bridge::materialize_stdlib_global(
                            &mut self.store,
                            "Error",
                            self.options.env,
                        )
                        .and_then(|(_, inst)| inst)
                    });
                if let Some(err_ty) = err_ty {
                    if let Some(b) = parent_path.as_binding() {
                        env.narrow_binding(b, err_ty);
                    } else if !parent_path.props.is_empty() {
                        env.narrow_path(parent_path, err_ty);
                    }
                }
            }
        }

        if let NarrowTarget::Path(path) = target
            && path.props.len() == 1
            && &*path.props[0] == "length"
            && let AccessRoot::Binding(b) = path.root
            && let Some(c_bits) = self
                .store
                .as_num_domain(rhs)
                .and_then(|d| d.singleton_f64())
        {
            let cur_obj = env.get_binding(b);
            if let Some(sd) = self.store.as_str_domain(cur_obj) {
                let mask = if eq { CmpMask::eq() } else { CmpMask::neq() };
                let next_sd = sd.narrow_length_cmp(mask, f64::from_bits(c_bits));
                let next_str = self.store.refined_string(next_sd);
                env.narrow_binding(b, next_str);
            }
        }

        let cur = self.get_target_type(target, env);
        let next = if matches!(self.store.get(cur), Ty::Error) {
            cur
        } else if eq {
            if matches!(self.store.get(cur), Ty::TypeParam(_)) {
                cur
            } else if matches!(self.store.get(rhs), Ty::Null) {
                TypeStore::NULL
            } else if matches!(self.store.get(rhs), Ty::Undefined) {
                TypeStore::UNDEFINED
            } else if rhs_is_unit {
                rhs
            } else {
                cur
            }
        } else if matches!(
            self.store.get(rhs),
            Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error
        ) {
            cur
        } else if matches!(self.store.get(rhs), Ty::Null) {
            self.store.remove_null(cur)
        } else if matches!(self.store.get(rhs), Ty::Undefined) {
            self.store.remove_undefined(cur)
        } else if let Some(c_bits) = self
            .store
            .as_num_domain(rhs)
            .and_then(|d| d.singleton_f64())
            && let Some(nd) = self.store.as_num_domain(cur)
        {
            let next_nd = nd.narrow_cmp(CmpMask::neq(), f64::from_bits(c_bits));
            self.store.refined_number(next_nd)
        } else if let Some(c) = self
            .store
            .as_bigint_domain(rhs)
            .and_then(|d| d.singleton_value())
            && let Some(bd) = self.store.as_bigint_domain(cur)
        {
            let next_bd = bd.exclude_singleton(c);
            self.store.refined_bigint(next_bd)
        } else if let Ty::StringLiteral(s) = self.store.get(rhs).clone()
            && let Some(sd) = self.store.as_str_domain(cur)
        {
            let next_sd = sd.narrow_exclude_lit(&s);
            self.store.refined_string(next_sd)
        } else if rhs_is_unit {
            self.exclude_assignable(cur, rhs)
        } else {
            cur
        };
        if next != cur {
            self.set_target_type(target, next, env);
        }
        if let NarrowTarget::Binding(flag_b) = target {
            match self.store.get(rhs).clone() {
                Ty::BoolLiteral(b) => {
                    for (target_b, narrowed_ty) in env.fresh_flag_implications(*flag_b, eq == b) {
                        env.narrow_binding(target_b, narrowed_ty);
                    }
                }
                Ty::StringLiteral(s) => {
                    for (target_b, narrowed_ty) in env.fresh_str_flag_implications(*flag_b, &s, eq)
                    {
                        env.narrow_binding(target_b, narrowed_ty);
                    }
                }
                _ => {}
            }
        }
        if !eq
            && matches!(self.store.get(next), Ty::Never)
            && matches!(self.store.get(cur), Ty::Null | Ty::Undefined)
        {
            env.terminated = true;
        }
    }

    pub(super) fn exclude_assignable(&mut self, cur: TypeId, excl: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Error => cur,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| m != excl && !self.store.is_assignable(m, excl))
                    .collect();
                self.store.union(kept)
            }
            _ => {
                if cur == excl {
                    TypeStore::NEVER
                } else {
                    cur
                }
            }
        }
    }

    pub(super) fn filter_array_type(&mut self, cur: TypeId) -> TypeId {
        if matches!(self.store.get(cur), Ty::Dynamic(_)) {
            return self.store.array(cur);
        }
        let arr_top = self.store.array(TypeStore::UNKNOWN);
        let met = self.store.meet(cur, arr_top);
        if met == TypeStore::NEVER && !matches!(self.store.get(cur), Ty::Union(_) | Ty::Never) {
            arr_top
        } else {
            met
        }
    }

    pub(super) fn exclude_array_type(&mut self, cur: TypeId) -> TypeId {
        match self.store.get(cur).clone() {
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.store.get(m), Ty::Array(_) | Ty::Tuple(_)))
                    .collect();
                self.store.union(kept)
            }
            _ => cur,
        }
    }

    pub(in crate::infer) fn resolve_path_type(
        &mut self,
        path: &AccessPath,
        env: &FlowEnv,
    ) -> TypeId {
        if !path.props.is_empty()
            && let Some(m) = env.get_path(path)
        {
            return m;
        }
        let mut cur = match &path.root {
            AccessRoot::Binding(b) => env.get_binding(*b),
            AccessRoot::This => self
                .this_stack
                .last()
                .copied()
                .unwrap_or(TypeStore::UNKNOWN),
            AccessRoot::Global(name) => {
                if let Some(&gty) = self.globals.get(name) {
                    gty
                } else if let Some((gty, opt_inst)) =
                    crate::stdlib_bridge::materialize_stdlib_global(
                        &mut self.store,
                        name,
                        self.options.env,
                    )
                {
                    self.globals.insert(name.clone(), gty);
                    if let Some(inst) = opt_inst {
                        self.builtins.ctor_instances.insert(name.clone(), inst);
                    }
                    gty
                } else {
                    TypeStore::UNKNOWN
                }
            }
        };
        let mut prefix = AccessPath {
            root: path.root.clone(),
            props: Vec::new(),
        };
        for p in &path.props {
            prefix.props.push(p.clone());
            if let Some(narrowed) = env.get_path(&prefix) {
                cur = narrowed;
                continue;
            }
            cur = if let Some(idx_str) = p.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
                && let Ok(idx) = idx_str.parse::<usize>()
            {
                match self.store.get(cur).clone() {
                    Ty::Tuple(elems) => elems.get(idx).copied().unwrap_or(TypeStore::UNDEFINED),
                    Ty::Array(elem) => {
                        if self.options.strict_null {
                            self.store.union([elem, TypeStore::UNDEFINED])
                        } else {
                            elem
                        }
                    }
                    _ => TypeStore::UNKNOWN,
                }
            } else {
                let res = self.store.resolve_member(cur, p);
                if let Some(v) = res.value_ty {
                    if res.missing_on_nullish || res.missing_on_closed {
                        self.store.union([v, TypeStore::UNDEFINED])
                    } else if res.missing_on_open {
                        self.store.union([v, TypeStore::DYNAMIC_OPEN_PROP])
                    } else {
                        v
                    }
                } else {
                    let non_null = self.store.remove_nullish(cur);
                    let non_null_res = if non_null != cur && non_null != TypeStore::NEVER {
                        Some(self.store.resolve_member(non_null, p))
                    } else {
                        None
                    };
                    if let Some(t) = non_null_res.and_then(|r| r.value_ty) {
                        self.store.union([t, TypeStore::UNDEFINED])
                    } else {
                        match self.store.get(cur) {
                            Ty::Any | Ty::Dynamic(_) => cur,
                            Ty::Object(o) if o.open => TypeStore::DYNAMIC_OPEN_PROP,
                            Ty::Callable(c) if c.open => TypeStore::DYNAMIC_OPEN_PROP,
                            _ if !self.options.strict && self.is_non_strict_open_stdlib(cur) => {
                                TypeStore::DYNAMIC_OPEN_PROP
                            }
                            _ => TypeStore::UNKNOWN,
                        }
                    }
                }
            };
        }
        cur
    }

    pub(in crate::infer) fn get_target_type(
        &mut self,
        target: &NarrowTarget,
        env: &FlowEnv,
    ) -> TypeId {
        match target {
            NarrowTarget::Binding(b) => env.get_binding(*b),
            NarrowTarget::Path(path) => self.resolve_path_type(path, env),
        }
    }

    pub(in crate::infer) fn set_target_type(
        &mut self,
        target: &NarrowTarget,
        ty: TypeId,
        env: &mut FlowEnv,
    ) {
        match target {
            NarrowTarget::Binding(b) => {
                let prev = env.get_binding(*b);
                let ty = if ty == TypeStore::UNKNOWN
                    && !matches!(
                        self.store.get(prev),
                        Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error
                    ) {
                    prev
                } else {
                    ty
                };
                env.narrow_binding(*b, ty);
                if self.options.trace_flow && ty != prev {
                    let (expr, condition) = self
                        .current_narrow_cond
                        .clone()
                        .unwrap_or_else(|| (None, Box::from("guard")));
                    self.trace_event(
                        Some(*b),
                        expr,
                        crate::trace::FlowEventKind::Narrow { condition },
                        ty,
                    );
                }
                self.apply_tuple_correlation_narrowing(*b, ty, env);
                if let Some(alias_path) = env.resolve_path_alias(*b)
                    && !alias_path.props.is_empty()
                {
                    env.narrow_path(alias_path, ty);
                }
            }
            NarrowTarget::Path(path) => {
                if self.options.certified
                    && let Some(prop) = path.props.last()
                    && self.hir_has_getter_named(prop)
                {
                    return;
                }
                env.narrow_path(path.clone(), ty);
                if self.options.trace_flow {
                    let (expr, base_cond) = self
                        .current_narrow_cond
                        .clone()
                        .unwrap_or_else(|| (None, Box::from("guard")));
                    let suffix = path.prop_suffix();
                    let condition = format!("{base_cond} ({suffix})").into_boxed_str();
                    self.trace_event(
                        path.root_binding(),
                        expr,
                        crate::trace::FlowEventKind::Narrow { condition },
                        ty,
                    );
                }
                for alias_b in env.alias_bindings_for_path(path) {
                    env.narrow_binding(alias_b, ty);
                }
            }
        }
    }

    pub(in crate::infer) fn apply_guard_atom_narrowing(
        &mut self,
        target: &NarrowTarget,
        atom: &GuardAtom,
        env: &mut FlowEnv,
    ) {
        let cur = self.get_target_type(target, env);
        let next = match atom {
            GuardAtom::TypeOf { tag, .. } => self.narrow_by_typeof(cur, tag, true),
            GuardAtom::Nullish(_) => self.keep_nullish(cur),
            GuardAtom::Truthy(_) => self.store.keep_truthy(cur),
            GuardAtom::InstanceOf { nominal_name, .. } => {
                let inst_opt = self
                    .store
                    .module_nominal_id_by_name(nominal_name)
                    .and_then(|nom| {
                        self.store
                            .hydrate_nominal(nom)
                            .or_else(|| self.store.nominal_instance_ty(nom))
                    })
                    .or_else(|| {
                        self.store
                            .stdlib_nominal_by_name(nominal_name)
                            .and_then(|nom| self.store.nominal_instance_ty(nom))
                    });
                if let Some(inst) = inst_opt {
                    self.store.meet(cur, inst)
                } else {
                    cur
                }
            }
            GuardAtom::InNumDomain { domain, .. } => {
                if let Some(actual) = self.store.as_num_domain(cur) {
                    self.store.refined_number(actual.intersect(domain))
                } else {
                    self.store.refined_number(domain.clone())
                }
            }
            GuardAtom::InStrDomain { domain, .. } => {
                if let Some(actual) = self.store.as_str_domain(cur) {
                    let merged = crate::domain::StrDomain {
                        len: actual.len.intersect(&domain.len),
                        prefix: if domain.prefix.len() >= actual.prefix.len() {
                            domain.prefix.clone()
                        } else {
                            actual.prefix
                        },
                        suffix: if domain.suffix.len() >= actual.suffix.len() {
                            domain.suffix.clone()
                        } else {
                            actual.suffix
                        },
                        contains: actual.contains,
                        excludes_lit: actual.excludes_lit,
                        excludes_sub: actual.excludes_sub,
                        charset: actual.charset & domain.charset,
                    };
                    self.store.refined_string(merged)
                } else {
                    self.store.refined_string(domain.clone())
                }
            }
            GuardAtom::InBigIntDomain { domain, .. } => {
                if let Some(actual) = self.store.as_bigint_domain(cur) {
                    self.store.refined_bigint(actual.intersect(domain))
                } else {
                    self.store.refined_bigint(domain.clone())
                }
            }
            GuardAtom::InStringSet { allowed, .. } => {
                let lits: Vec<TypeId> = allowed
                    .iter()
                    .map(|s| self.store.string_lit(s.clone()))
                    .collect();
                let allowed_ty = self.store.union(lits);
                self.store.meet(cur, allowed_ty)
            }
            GuardAtom::RelCmp { .. } => cur,
        };
        if next != cur {
            self.set_target_type(target, next, env);
        }
    }
}
