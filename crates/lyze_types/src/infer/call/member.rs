use lyze_hir::{Expr, ExprId};

use crate::builtins::lookup_member_on_type;
use crate::ty::{PropVisibility, Ty, TypeId, TypeStore};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn infer_member(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let Some(obj_path) = self.extract_access_path(object)
            && let Some(full_path) = obj_path.extend(prop.into())
            && let Some(narrowed) = env.get_path(&full_path)
        {
            let _ = self.infer_expr(object, env, None);
            return self.record_expr(expr_id, narrowed);
        }

        let obj_ty = if matches!(self.hir.exprs[object.0 as usize], Expr::Super) {
            if env.super_initialized == Some(false) {
                self.emit(
                    TypeDiagCode::SuperBeforeThis,
                    object,
                    "Must call `super()` in derived constructor before accessing `super`"
                        .to_string(),
                    Some("Call `super(...)` before referencing `super`".to_string()),
                );
            }
            if let Some(Some(p_nom)) = self.super_parent_stack.last().copied()
                && let Some(p_inst) = self.store.hydrate_nominal(p_nom)
            {
                self.record_expr(object, p_inst)
            } else {
                self.record_expr(object, TypeStore::DYNAMIC_UNRESOLVED)
            }
        } else if optional {
            self.infer_optional_chain_base(object, env)
        } else {
            self.record_member_deref_demand(object, prop, optional, env);
            if !self.is_unconditional_entry_flow() {
                self.mark_unguarded_dynamic_param_use(object, env);
            }
            let ty = self.infer_expr(object, env, None);
            self.check_certified_dynamic_use(expr_id, object, ty, env, "member access");
            ty
        };
        self.infer_member_with_obj(expr_id, object, obj_ty, prop, optional, env)
    }

    pub(in crate::infer) fn infer_optional_chain_base(
        &mut self,
        expr_id: ExprId,
        env: &mut FlowEnv,
    ) -> TypeId {
        if let Expr::Member {
            object,
            prop,
            optional,
        } = self.hir.exprs[expr_id.0 as usize].clone()
        {
            self.infer_member_probe_mode(expr_id, object, &prop, optional, env, true)
        } else {
            self.probe_eval_depth += 1;
            let ty = self.infer_expr(expr_id, env, None);
            self.probe_eval_depth -= 1;
            ty
        }
    }

    pub(in crate::infer) fn infer_member_probe(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        self.infer_member_probe_mode(expr_id, object, prop, optional, env, false)
    }

    fn infer_member_probe_mode(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
        probe_union_only: bool,
    ) -> TypeId {
        self.probe_eval_depth += 1;
        self.record_member_deref_demand(object, prop, optional, env);
        let res = self.infer_member_probe_mode_inner(
            expr_id,
            object,
            prop,
            optional,
            env,
            probe_union_only,
        );
        self.probe_eval_depth -= 1;
        res
    }

    fn infer_member_probe_mode_inner(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
        probe_union_only: bool,
    ) -> TypeId {
        let suppress_missing = !probe_union_only;
        let probe_union = probe_union_only;
        if let Some(obj_path) = self.extract_access_path(object)
            && let Some(full_path) = obj_path.extend(prop.into())
            && let Some(narrowed) = env.get_path(&full_path)
        {
            let _ = self.infer_expr(object, env, None);
            return self.record_expr(expr_id, narrowed);
        }
        let obj_ty = self.infer_expr(object, env, None);
        if self.store.is_gradual(obj_ty) {
            return self.record_expr(expr_id, obj_ty);
        }
        if matches!(self.store.get(obj_ty), Ty::Unknown) && !self.options.strict {
            return self.record_expr(expr_id, TypeStore::UNKNOWN);
        }
        if optional && self.store.is_nullable(obj_ty) {
            let non_null = self.store.remove_nullish(obj_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return self.record_expr(expr_id, TypeStore::UNDEFINED);
            }
            let inner = self.lookup_member_union_mode(
                expr_id,
                non_null,
                prop,
                suppress_missing,
                false,
                probe_union,
            );
            let ty = self.store.union([inner, TypeStore::UNDEFINED]);
            return self.record_expr(expr_id, ty);
        }
        if self.is_strict_nullish_deref(obj_ty)
            && (self.options.strict || !self.is_nullable_lifecycle_expr(object))
        {
            self.emit(
                TypeDiagCode::NullableAccess,
                object,
                self.format_nullable_access("Object", obj_ty),
                Some("Narrow with a null check or use optional chaining `?.`".to_string()),
            );
            let non_null = self.store.remove_nullish(obj_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return self.record_expr(expr_id, TypeStore::ERROR);
            }
            let ty = self.lookup_member_union_mode(
                expr_id,
                non_null,
                prop,
                suppress_missing,
                false,
                probe_union,
            );
            return self.record_expr(expr_id, ty);
        }
        let ty = self.lookup_member_union_mode(
            expr_id,
            obj_ty,
            prop,
            suppress_missing,
            false,
            probe_union,
        );
        self.record_expr(expr_id, ty)
    }

    pub(in crate::infer) fn infer_member_callee(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        obj_ty: TypeId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        self.infer_member_with_obj_mode(expr_id, object, obj_ty, prop, optional, env, true)
    }

    pub(in crate::infer) fn infer_member_with_obj(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        obj_ty: TypeId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
    ) -> TypeId {
        self.infer_member_with_obj_mode(expr_id, object, obj_ty, prop, optional, env, false)
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_member_with_obj_mode(
        &mut self,
        expr_id: ExprId,
        object: ExprId,
        obj_ty: TypeId,
        prop: &str,
        optional: bool,
        env: &mut FlowEnv,
        is_call_callee: bool,
    ) -> TypeId {
        if self.store.is_gradual(obj_ty) {
            return self.record_expr(expr_id, obj_ty);
        }
        if matches!(self.store.get(obj_ty), Ty::Unknown) && !self.options.strict {
            return self.record_expr(expr_id, TypeStore::UNKNOWN);
        }

        if optional {
            let suppress_missing = self.probe_eval_depth > 0;
            if self.store.is_nullable(obj_ty) {
                let non_null = self.store.remove_nullish(obj_ty);
                if matches!(self.store.get(non_null), Ty::Never) {
                    return self.record_expr(expr_id, TypeStore::UNDEFINED);
                }
                let inner = self.lookup_member_union_mode(
                    expr_id,
                    non_null,
                    prop,
                    suppress_missing,
                    is_call_callee,
                    true,
                );
                let ty = self.store.union([inner, TypeStore::UNDEFINED]);
                return self.record_expr(expr_id, ty);
            }
            let ty = self.lookup_member_union_mode(
                expr_id,
                obj_ty,
                prop,
                suppress_missing,
                is_call_callee,
                true,
            );
            return self.record_expr(expr_id, ty);
        }

        if self.is_strict_nullish_deref(obj_ty)
            && (self.options.strict || !self.is_nullable_lifecycle_expr(object))
        {
            self.emit(
                TypeDiagCode::NullableAccess,
                object,
                self.format_nullable_access("Object", obj_ty),
                Some("Narrow with a null check or use optional chaining `?.`".to_string()),
            );
            let non_null = self.store.remove_nullish(obj_ty);
            if matches!(self.store.get(non_null), Ty::Never) {
                return self.record_expr(expr_id, TypeStore::ERROR);
            }
            let ty = self.lookup_member_union_mode(
                expr_id,
                non_null,
                prop,
                false,
                is_call_callee,
                false,
            );
            return self.record_expr(expr_id, ty);
        }

        let _ = env;
        if let Some(doc_ty) = self.phase_aware_document_prop(obj_ty, prop) {
            return self.record_expr(expr_id, doc_ty);
        }
        self.check_member_visibility(expr_id, obj_ty, prop);
        let ty = self.lookup_member_union_mode(expr_id, obj_ty, prop, false, is_call_callee, false);
        let ty = if ty == TypeStore::DYNAMIC_OPEN_PROP
            && self.resolve_chain_node_for_expr(object).is_some()
        {
            TypeStore::DYNAMIC_PARAM
        } else {
            ty
        };
        self.record_expr(expr_id, ty)
    }

    pub(in crate::infer) fn check_member_visibility(
        &mut self,
        expr_id: ExprId,
        obj_ty: TypeId,
        prop: &str,
    ) {
        let Ty::Object(obj) = self.store.get(obj_ty).clone() else {
            return;
        };
        let Some(target_nom) = obj.nominal else {
            return;
        };
        let mut cur = Some(target_nom);
        let mut steps = 0usize;
        while let Some(nom) = cur {
            let prop_vis = self
                .store
                .hydrate_nominal(nom)
                .and_then(|inst| match self.store.get(inst) {
                    Ty::Object(o) => o
                        .properties
                        .iter()
                        .find(|p| &*p.name == prop)
                        .map(|p| p.visibility),
                    _ => None,
                })
                .or_else(|| {
                    if nom == target_nom {
                        obj.properties
                            .iter()
                            .find(|p| &*p.name == prop)
                            .map(|p| p.visibility)
                    } else {
                        None
                    }
                });
            if let Some(vis) = prop_vis
                && vis != PropVisibility::Public
            {
                let in_declaring_class = self.current_class_nominal.contains(&nom);
                if !in_declaring_class {
                    let owner_name = self.store.nominal_name(nom).to_string();
                    match vis {
                        PropVisibility::HardPrivate => {
                            self.emit(
                                TypeDiagCode::PrivateAccess,
                                expr_id,
                                format!(
                                    "Property `{prop}` is not accessible outside class `{owner_name}`"
                                ),
                                None,
                            );
                        }
                        PropVisibility::JsDocPrivate => {
                            self.emit(
                                TypeDiagCode::JsDocPrivateAccess,
                                expr_id,
                                format!(
                                    "Property `{prop}` is private and only accessible within class `{owner_name}`"
                                ),
                                None,
                            );
                        }
                        PropVisibility::Public => {}
                    }
                }
                return;
            }
            cur = self.store.nominal_parent(nom);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
    }

    pub(in crate::infer) fn is_nullable_lifecycle_expr(&self, expr_id: ExprId) -> bool {
        let Expr::Member { object, prop, .. } = &self.hir.exprs[expr_id.0 as usize] else {
            return false;
        };
        let obj_ty = self.expr_types[object.0 as usize];
        let Ty::Object(obj) = self.store.get(obj_ty) else {
            return false;
        };
        let Some(nom) = obj.nominal else {
            return false;
        };
        self.store.is_nullable_lifecycle_field(nom, prop)
    }

    pub(in crate::infer) fn is_strict_nullish_deref(&self, ty: TypeId) -> bool {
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

    fn lookup_member_union_mode(
        &mut self,
        expr_id: ExprId,
        ty: TypeId,
        prop: &str,
        suppress_missing: bool,
        is_call_callee: bool,
        probe_union: bool,
    ) -> TypeId {
        let ty = self.store.unwrap_recursive_alias(ty);
        if let Ty::Union(members) = self.store.get(ty).clone() {
            let mut results = Vec::new();
            let mut any_missing_closed = false;
            let mut any_missing_open = false;
            for m in members {
                if let Some(pt) = lookup_member_on_type(&mut self.store, m, prop) {
                    results.push(pt);
                } else if matches!(self.store.get(m), Ty::Object(obj) if obj.open)
                    || matches!(self.store.get(m), Ty::Callable(c) if c.open)
                    || (!self.options.strict && self.is_non_strict_open_stdlib(m))
                {
                    any_missing_open = true;
                } else {
                    any_missing_closed = true;
                }
            }
            if !results.is_empty() {
                if any_missing_closed && !suppress_missing && !probe_union && self.options.strict {
                    self.emit(
                        TypeDiagCode::PropertyNotFound,
                        expr_id,
                        format!(
                            "Property `{prop}` does not exist on all members of `{}`",
                            self.store.display_concise(ty)
                        ),
                        None,
                    );
                }
                if any_missing_closed && (suppress_missing || probe_union) {
                    results.push(TypeStore::UNDEFINED);
                }
                if any_missing_open {
                    results.push(TypeStore::DYNAMIC_OPEN_PROP);
                }
                return self.store.union(results);
            }
            if any_missing_open && !any_missing_closed {
                return TypeStore::DYNAMIC_OPEN_PROP;
            }
        }

        if let Some(pt) = lookup_member_on_type(&mut self.store, ty, prop) {
            pt
        } else if matches!(self.store.get(ty), Ty::Object(obj) if obj.open)
            || matches!(self.store.get(ty), Ty::Callable(c) if c.open)
            || (!self.options.strict && self.is_non_strict_open_stdlib(ty))
        {
            if !suppress_missing
                && let Ty::Object(obj) = self.store.get(ty)
                && obj.null_proto
                && matches!(
                    prop,
                    "hasOwnProperty"
                        | "toString"
                        | "valueOf"
                        | "isPrototypeOf"
                        | "propertyIsEnumerable"
                        | "toLocaleString"
                )
            {
                self.emit(
                    TypeDiagCode::PropertyNotFound,
                    expr_id,
                    format!(
                        "Property `{prop}` does not exist on null-prototype object `{}`",
                        self.store.display_concise(ty)
                    ),
                    Some(
                        "Use `Object.hasOwn(obj, key)` or `Object.prototype.<method>.call(obj, ...)`"
                            .to_string(),
                    ),
                );
                return TypeStore::ERROR;
            }
            if !suppress_missing
                && !self.options.strict
                && let Ty::Object(obj) = self.store.get(ty)
                && let Some(nom) = obj.nominal
                && !self.store.is_stdlib_nominal(nom)
                && self.store.is_nominal_strict_closed(nom)
            {
                let typo = self.suggest_property_typo_filtered(ty, prop, 5, 1);
                let is_root_class_call = is_call_callee
                    && self.store.nominal_parent(nom).is_none()
                    && !self.has_stdlib_ancestor(nom);
                if typo.is_some() || is_root_class_call {
                    let help = typo.map(|best| format!("Did you mean `{best}`?"));
                    self.emit(
                        TypeDiagCode::PropertyNotFound,
                        expr_id,
                        format!(
                            "Property `{prop}` does not exist on type `{}`",
                            self.store.display_concise(ty)
                        ),
                        help,
                    );
                    return TypeStore::ERROR;
                }
            }
            TypeStore::DYNAMIC_OPEN_PROP
        } else {
            if !suppress_missing && !matches!(self.store.get(ty), Ty::Never | Ty::Error) {
                let help = self
                    .suggest_property_typo(ty, prop)
                    .map(|best| format!("Did you mean `{best}`?"));
                self.emit(
                    TypeDiagCode::PropertyNotFound,
                    expr_id,
                    format!(
                        "Property `{prop}` does not exist on type `{}`",
                        self.store.display_concise(ty)
                    ),
                    help,
                );
            }
            TypeStore::ERROR
        }
    }

    fn suggest_property_typo(&mut self, obj_ty: TypeId, prop: &str) -> Option<String> {
        if prop.len() < 2 {
            return None;
        }
        let max_dist = if prop.len() <= 4 { 1 } else { 2 };
        self.suggest_property_typo_filtered(obj_ty, prop, 2, max_dist)
    }

    fn suggest_property_typo_filtered(
        &mut self,
        obj_ty: TypeId,
        prop: &str,
        min_len: usize,
        max_dist: usize,
    ) -> Option<String> {
        if prop.len() < min_len {
            return None;
        }
        let candidates = crate::builtins::list_properties(&mut self.store, obj_ty);
        let mut best: Option<(usize, String)> = None;
        for (name, _) in candidates {
            if name.as_ref() == prop {
                continue;
            }
            let len_diff = name.chars().count().abs_diff(prop.chars().count());
            if len_diff > max_dist {
                continue;
            }
            let dist = damerau_levenshtein(prop, &name);
            if dist == 0 || dist > max_dist {
                continue;
            }
            let candidate = name.into_string();
            let replace = match &best {
                None => true,
                Some((best_dist, best_name)) => {
                    dist < *best_dist || (dist == *best_dist && candidate < *best_name)
                }
            };
            if replace {
                best = Some((dist, candidate));
            }
        }
        best.map(|(_, name)| name)
    }

    pub(in crate::infer) fn infer_index_access(
        &mut self,
        obj_ty: TypeId,
        idx_ty: TypeId,
        idx_expr: ExprId,
    ) -> TypeId {
        match self.store.get(obj_ty).clone() {
            Ty::Array(elem) => {
                if self.options.strict_null() || self.options.certified {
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
                let u = self.store.union(items);
                if self.options.certified {
                    self.store.union([u, TypeStore::UNDEFINED])
                } else {
                    u
                }
            }
            Ty::Union(members) => {
                let parts: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| self.infer_index_access(m, idx_ty, idx_expr))
                    .collect();
                self.store.union(parts)
            }
            Ty::String | Ty::StringLiteral(_) => TypeStore::STRING,
            Ty::Object(obj) => {
                if let Ty::StringLiteral(key) = self.store.get(idx_ty).clone() {
                    if let Some(p) = obj.properties.iter().find(|p| p.name == key) {
                        return p.ty;
                    }
                    if let Some(nom) = obj.nominal
                        && let Some(ty) = self.store.lookup_lazy_namespace_prop(nom, &key)
                    {
                        return ty;
                    }
                }
                if self.is_number_or_bool_like(idx_ty) {
                    if let Some(n_ty) = obj.number_index {
                        return if self.options.certified {
                            self.store.union([n_ty, TypeStore::UNDEFINED])
                        } else {
                            n_ty
                        };
                    }
                    if let Some(nom) = obj.nominal
                        && self.store.is_stdlib_nominal(nom)
                    {
                        let name = self.store.nominal_name(nom).to_owned();
                        if let Some(elem) =
                            crate::ty::typed_array_elem_ty_for_name(&mut self.store, &name)
                        {
                            return if self.options.certified {
                                self.store.union([elem, TypeStore::UNDEFINED])
                            } else {
                                elem
                            };
                        }
                    }
                }
                obj.string_index.unwrap_or(TypeStore::DYNAMIC_UNRESOLVED)
            }
            Ty::Any | Ty::Dynamic(_) | Ty::Error => obj_ty,
            _ => TypeStore::DYNAMIC_UNRESOLVED,
        }
    }

    fn has_stdlib_ancestor(&self, nom: crate::ty::NominalId) -> bool {
        let mut cur = self.store.nominal_parent(nom);
        let mut steps = 0usize;
        while let Some(nid) = cur {
            if self.store.is_stdlib_nominal(nid) {
                return true;
            }
            cur = self.store.nominal_parent(nid);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        false
    }

    pub(in crate::infer) fn is_non_strict_open_stdlib(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Object(obj) => obj.nominal.is_some_and(|nom| {
                self.store.is_stdlib_nominal(nom) && self.store.nominal_name(nom) == "Window"
            }),
            Ty::Callable(c) => c.nominal.is_some_and(|nom| {
                self.store.is_stdlib_nominal(nom) && self.store.nominal_name(nom) == "Function"
            }),
            _ => false,
        }
    }
}

fn damerau_levenshtein(a: &str, b: &str) -> usize {
    let ac: Vec<char> = a.chars().collect();
    let bc: Vec<char> = b.chars().collect();
    let m = ac.len();
    let n = bc.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut dp = vec![vec![0usize; n + 1]; m + 1];
    for (i, row) in dp.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in dp[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=m {
        for j in 1..=n {
            let cost = usize::from(ac[i - 1] != bc[j - 1]);
            let mut best = (dp[i - 1][j] + 1)
                .min(dp[i][j - 1] + 1)
                .min(dp[i - 1][j - 1] + cost);
            if i > 1 && j > 1 && ac[i - 1] == bc[j - 2] && ac[i - 2] == bc[j - 1] {
                best = best.min(dp[i - 2][j - 2] + 1);
            }
            dp[i][j] = best;
        }
    }
    dp[m][n]
}
