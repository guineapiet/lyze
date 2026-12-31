use lyze_hir::{AssignOp, ExprId};

use crate::infer::{InferCtx, TypeDiagCode};
use crate::ty::{Ty, TypeId};

impl<'a> InferCtx<'a> {
    pub(in crate::infer::expr) fn check_typed_prop_assign(
        &mut self,
        value_expr: ExprId,
        obj_ty: TypeId,
        prop: &str,
        op: AssignOp,
        rhs_ty: TypeId,
    ) {
        if self.store.is_gradual(rhs_ty) {
            return;
        }
        let Some((prop_ty, is_stdlib_nom)) = self.lookup_concrete_declared_prop_ty(obj_ty, prop)
        else {
            return;
        };
        if self.store.is_gradual(prop_ty)
            || matches!(self.store.get(prop_ty), Ty::Unknown | Ty::Error | Ty::Never)
            || (!is_stdlib_nom && matches!(self.store.get(prop_ty), Ty::Undefined | Ty::Null))
        {
            return;
        }
        let effective_rhs = match op {
            AssignOp::Assign => rhs_ty,
            AssignOp::AddAssign => self.infer_add_type(prop_ty, rhs_ty),
            AssignOp::OtherAssign => {
                if self.store.as_bigint_domain(prop_ty).is_some()
                    && self.store.as_bigint_domain(rhs_ty).is_some()
                {
                    crate::ty::TypeStore::BIGINT
                } else {
                    crate::ty::TypeStore::NUMBER
                }
            }
        };
        if self.store.is_assignable(effective_rhs, prop_ty) {
            return;
        }
        let should_enforce = if is_stdlib_nom {
            self.options.strict_null() || !self.is_dom_string_coercible(prop_ty, effective_rhs)
        } else {
            self.options.strict_null()
                || (matches!(op, AssignOp::AddAssign)
                    && self.is_numeric_prop_ty(prop_ty)
                    && self.is_string_rhs_ty(effective_rhs))
        };
        if should_enforce {
            self.emit(
                TypeDiagCode::TypeMismatch,
                value_expr,
                format!(
                    "Type `{}` is not assignable to property `{prop}` of type `{}`",
                    self.store.display(effective_rhs),
                    self.store.display(prop_ty)
                ),
                None,
            );
        }
    }

    fn is_dom_string_coercible(&self, prop_ty: TypeId, rhs_ty: TypeId) -> bool {
        if !matches!(self.store.get(prop_ty), Ty::String) {
            return false;
        }
        matches!(
            self.store.get(rhs_ty),
            Ty::Number
                | Ty::NumberLiteral(_)
                | Ty::RefinedNumber(_)
                | Ty::Boolean
                | Ty::BoolLiteral(_)
        )
    }

    fn is_numeric_prop_ty(&self, ty: TypeId) -> bool {
        matches!(
            self.store.get(ty),
            Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_)
        )
    }

    fn is_string_rhs_ty(&self, ty: TypeId) -> bool {
        matches!(
            self.store.get(ty),
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
        )
    }

    fn lookup_concrete_declared_prop_ty(
        &mut self,
        obj_ty: TypeId,
        prop: &str,
    ) -> Option<(TypeId, bool)> {
        match self.store.get(obj_ty).clone() {
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    let is_stdlib = self.store.is_stdlib_nominal(nom);
                    if self.store.is_lazy_namespace(nom) {
                        return None;
                    }
                    let mut cur = Some(nom);
                    let mut steps = 0usize;
                    while let Some(nid) = cur {
                        if let Some(inst) = self.store.hydrate_nominal(nid)
                            && let Ty::Object(o) = self.store.get(inst)
                            && let Some(p) = o.properties.iter().find(|p| &*p.name == prop)
                        {
                            return Some((p.ty, is_stdlib));
                        }
                        cur = self.store.nominal_parent(nid);
                        steps += 1;
                        if steps > 32 {
                            break;
                        }
                    }
                    if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop) {
                        return Some((p.ty, is_stdlib));
                    }
                    if is_stdlib
                        && let Some(ty) =
                            crate::builtins::lookup_member_on_type(&mut self.store, obj_ty, prop)
                    {
                        return Some((ty, true));
                    }
                    None
                } else {
                    None
                }
            }
            Ty::Callable(c) => c.static_props.iter().find(|p| &*p.name == prop).map(|p| {
                (
                    p.ty,
                    c.nominal.is_some_and(|n| self.store.is_stdlib_nominal(n)),
                )
            }),
            Ty::Union(members) => {
                let mut found_tys = Vec::new();
                let mut any_stdlib = false;
                for m in members {
                    if matches!(self.store.get(m), Ty::Null | Ty::Undefined) {
                        continue;
                    }
                    if let Some((pt, is_std)) = self.lookup_concrete_declared_prop_ty(m, prop) {
                        found_tys.push(pt);
                        any_stdlib |= is_std;
                    } else {
                        return None;
                    }
                }
                if found_tys.is_empty() {
                    None
                } else {
                    let combined = self.store.union(found_tys);
                    Some((combined, any_stdlib))
                }
            }
            _ => None,
        }
    }
}
