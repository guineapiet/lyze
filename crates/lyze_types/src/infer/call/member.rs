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
        } else {
            self.infer_expr(object, env, None)
        };
        self.infer_member_with_obj(expr_id, object, obj_ty, prop, optional, env)
    }

    pub(in crate::infer) fn infer_member_probe(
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
            let inner = self.lookup_member_union(expr_id, non_null, prop, true);
            let ty = self.store.union([inner, TypeStore::UNDEFINED]);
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
            let ty = self.lookup_member_union(expr_id, non_null, prop, true);
            return self.record_expr(expr_id, ty);
        }
        let ty = self.lookup_member_union(expr_id, obj_ty, prop, true);
        self.record_expr(expr_id, ty)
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
        if let Some(doc_ty) = self.phase_aware_document_prop(obj_ty, prop) {
            return self.record_expr(expr_id, doc_ty);
        }
        self.check_member_visibility(expr_id, obj_ty, prop);
        let ty = self.lookup_member_union(expr_id, obj_ty, prop, false);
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

    fn lookup_member_union(
        &mut self,
        expr_id: ExprId,
        ty: TypeId,
        prop: &str,
        suppress_missing: bool,
    ) -> TypeId {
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
                if any_missing_closed && !suppress_missing && self.options.strict {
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
            TypeStore::DYNAMIC_OPEN_PROP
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
            TypeStore::ERROR
        }
    }

    pub(in crate::infer) fn infer_index_access(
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
                        return n_ty;
                    }
                    if let Some(nom) = obj.nominal
                        && self.store.is_stdlib_nominal(nom)
                    {
                        match self.store.nominal_name(nom) {
                            "Int8Array" | "Uint8Array" | "Uint8ClampedArray" | "Int16Array"
                            | "Uint16Array" | "Int32Array" | "Uint32Array" | "Float16Array"
                            | "Float32Array" | "Float64Array" => return TypeStore::NUMBER,
                            "BigInt64Array" | "BigUint64Array" => return TypeStore::BIGINT,
                            _ => {}
                        }
                    }
                }
                obj.string_index.unwrap_or(TypeStore::DYNAMIC_UNRESOLVED)
            }
            Ty::Any | Ty::Dynamic(_) | Ty::Error => obj_ty,
            _ => TypeStore::DYNAMIC_UNRESOLVED,
        }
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
