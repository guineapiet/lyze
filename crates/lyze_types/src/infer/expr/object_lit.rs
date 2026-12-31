use crate::infer::InferCtx;
use crate::ty::{Ty, TypeId};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn has_literal_type(&self, ty: TypeId) -> bool {
        self.has_literal_type_inner(ty, 0)
    }

    fn has_literal_type_inner(&self, ty: TypeId, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        let ty = self.store.unwrap_recursive_alias(ty);
        match self.store.get(ty) {
            Ty::StringLiteral(_) | Ty::NumberLiteral(_) | Ty::BoolLiteral(_) => true,
            Ty::Union(members) => members
                .iter()
                .any(|&m| self.has_literal_type_inner(m, depth + 1)),
            _ => false,
        }
    }

    pub(in crate::infer) fn prop_expects_literal(&self, ctx_ty: TypeId, key: &str) -> bool {
        self.prop_expects_literal_inner(ctx_ty, key, 0)
    }

    fn prop_expects_literal_inner(&self, ctx_ty: TypeId, key: &str, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        let ctx_ty = self.store.unwrap_recursive_alias(ctx_ty);
        match self.store.get(ctx_ty) {
            Ty::Object(obj) => obj
                .properties
                .iter()
                .find(|p| p.name.as_ref() == key)
                .is_some_and(|p| self.has_literal_type(p.ty)),
            Ty::Callable(c) => c
                .static_props
                .iter()
                .find(|p| p.name.as_ref() == key)
                .is_some_and(|p| self.has_literal_type(p.ty)),
            Ty::Union(members) => members
                .iter()
                .any(|&m| self.prop_expects_literal_inner(m, key, depth + 1)),
            _ => false,
        }
    }

    pub(in crate::infer) fn expected_prop_ty(
        &mut self,
        ctx_ty: TypeId,
        key: &str,
    ) -> Option<TypeId> {
        self.expected_prop_ty_inner(ctx_ty, key, 0)
    }

    fn expected_prop_ty_inner(
        &mut self,
        ctx_ty: TypeId,
        key: &str,
        depth: usize,
    ) -> Option<TypeId> {
        if depth > 12 {
            return None;
        }
        let clean = self.store.remove_nullish(ctx_ty);
        let clean = self.store.unwrap_recursive_alias(clean);
        match self.store.get(clean).clone() {
            Ty::Object(obj) => obj
                .properties
                .iter()
                .find(|p| p.name.as_ref() == key)
                .map(|p| p.ty)
                .or(obj.string_index),
            Ty::Callable(c) => c
                .static_props
                .iter()
                .find(|p| p.name.as_ref() == key)
                .map(|p| p.ty),
            Ty::Union(members) => {
                let mut found = Vec::new();
                for m in members {
                    if let Some(pt) = self.expected_prop_ty_inner(m, key, depth + 1) {
                        found.push(pt);
                    }
                }
                if found.is_empty() {
                    None
                } else {
                    Some(self.store.union(found))
                }
            }
            _ => None,
        }
    }
}
