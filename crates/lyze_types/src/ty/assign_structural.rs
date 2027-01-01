use rustc_hash::FxHashSet;

use super::{ObjectTy, Ty, TypeId, TypeStore};

impl TypeStore {
    pub(super) fn is_array_or_readonly_assignable_to_structural_row(
        &self,
        src_id: TypeId,
        src_ty: &Ty,
        do_: &ObjectTy,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        let is_mutable_array = matches!(src_ty, Ty::Array(_));
        let allowed_all = do_.properties.iter().all(|dp| {
            let n = dp.name.as_ref();
            dp.optional
                || n == crate::ty::iter::ITERATOR_SYM_PROP
                || (is_mutable_array
                    && matches!(
                        n,
                        "push"
                            | "pop"
                            | "shift"
                            | "unshift"
                            | "splice"
                            | "sort"
                            | "reverse"
                            | "fill"
                            | "copyWithin"
                    ))
                || matches!(
                    n,
                    "length"
                        | "values"
                        | "keys"
                        | "entries"
                        | "at"
                        | "map"
                        | "filter"
                        | "flatMap"
                        | "flat"
                        | "reduce"
                        | "reduceRight"
                        | "forEach"
                        | "some"
                        | "every"
                        | "find"
                        | "findIndex"
                        | "findLast"
                        | "findLastIndex"
                        | "includes"
                        | "indexOf"
                        | "lastIndexOf"
                        | "slice"
                        | "concat"
                        | "join"
                        | "toReversed"
                        | "toSorted"
                        | "toSpliced"
                        | "with"
                        | "toString"
                        | "toLocaleString"
                )
        });
        if !allowed_all {
            return false;
        }
        let mut any_checked = false;
        for dp in &do_.properties {
            let n = dp.name.as_ref();
            if n == crate::ty::iter::ITERATOR_SYM_PROP
                && let Some((dest_elem, dest_is_async)) = self.extract_iterable_target_elem(do_)
            {
                if !self.is_iterable_assignable(
                    src_ty,
                    dest_elem,
                    dest_is_async,
                    visited,
                    depth + 1,
                ) {
                    return false;
                }
                any_checked = true;
                continue;
            }
            if let Some(cached) = self.cached_structural_member(src_id, n) {
                if !self.is_assignable_inner(cached, dp.ty, visited, depth + 1) {
                    return false;
                }
                any_checked = true;
                continue;
            }
            if n == "length"
                && !self.is_assignable_inner(TypeStore::NUMBER, dp.ty, visited, depth + 1)
            {
                return false;
            }
            any_checked = true;
        }
        any_checked
    }

    pub(super) fn is_builtin_or_prim_assignable_to_structural_row(
        &self,
        src_id: TypeId,
        src_ty: &Ty,
        do_: &ObjectTy,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        let reg = lyze_stdlib::StdlibRegistry::global();
        let iface = self.structural_row_stdlib_iface(src_ty);
        let fallback_id = match src_ty {
            Ty::StringLiteral(_) | Ty::RefinedString(_) => Some(TypeStore::STRING),
            Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => Some(TypeStore::NUMBER),
            Ty::BoolLiteral(_) => Some(TypeStore::BOOLEAN),
            Ty::RefinedBigInt(_) => Some(TypeStore::BIGINT),
            Ty::RefinedSymbol(_) => Some(TypeStore::SYMBOL),
            _ => None,
        };
        let mut matched_any = false;
        for dprop in &do_.properties {
            let pname = dprop.name.as_ref();
            if pname == crate::ty::iter::ITERATOR_SYM_PROP
                && let Some((dest_elem, dest_is_async)) = self.extract_iterable_target_elem(do_)
            {
                if !self.is_iterable_assignable(
                    src_ty,
                    dest_elem,
                    dest_is_async,
                    visited,
                    depth + 1,
                ) {
                    return false;
                }
                matched_any = true;
                continue;
            }
            if let Some(cached) = self
                .cached_structural_member(src_id, pname)
                .or_else(|| fallback_id.and_then(|fid| self.cached_structural_member(fid, pname)))
            {
                if !self.is_assignable_inner(cached, dprop.ty, visited, depth + 1) {
                    return false;
                }
                matched_any = true;
                continue;
            }
            if pname == "length"
                && matches!(
                    src_ty,
                    Ty::Array(_)
                        | Ty::Tuple(_)
                        | Ty::String
                        | Ty::StringLiteral(_)
                        | Ty::RefinedString(_)
                )
            {
                if !self.is_assignable_inner(TypeStore::NUMBER, dprop.ty, visited, depth + 1) {
                    return false;
                }
                matched_any = true;
                continue;
            }
            let is_obj_proto_fn = matches!(
                pname,
                "toString"
                    | "valueOf"
                    | "hasOwnProperty"
                    | "toLocaleString"
                    | "isPrototypeOf"
                    | "propertyIsEnumerable"
            );
            let stdlib_member = iface.and_then(|name| reg.lookup_member(name, pname));
            if let Some(member) = stdlib_member {
                if matches!(self.get(dprop.ty), Ty::Callable(_)) {
                    let is_fn = matches!(
                        &member.ty,
                        lyze_stdlib::model::StdlibType::Fn { .. }
                            | lyze_stdlib::model::StdlibType::Overloaded { .. }
                    );
                    if !is_fn {
                        return false;
                    }
                }
                matched_any = true;
                continue;
            }
            if is_obj_proto_fn {
                matched_any = true;
                continue;
            }
            if !dprop.optional {
                return false;
            }
        }
        matched_any
    }

    pub(super) fn is_builtin_or_prim_for_structural_row(&self, ty: &Ty) -> bool {
        matches!(
            ty,
            Ty::Number
                | Ty::NumberLiteral(_)
                | Ty::RefinedNumber(_)
                | Ty::String
                | Ty::StringLiteral(_)
                | Ty::RefinedString(_)
                | Ty::Boolean
                | Ty::BoolLiteral(_)
                | Ty::BigInt
                | Ty::RefinedBigInt(_)
                | Ty::Symbol
                | Ty::RefinedSymbol(_)
                | Ty::Array(_)
                | Ty::Tuple(_)
                | Ty::Map(..)
                | Ty::Set(_)
                | Ty::Promise(_)
        )
    }

    pub(super) fn structural_row_stdlib_iface(&self, ty: &Ty) -> Option<&'static str> {
        match ty {
            Ty::Number | Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => Some("Number"),
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => Some("String"),
            Ty::Boolean | Ty::BoolLiteral(_) => Some("Boolean"),
            Ty::BigInt | Ty::RefinedBigInt(_) => Some("BigInt"),
            Ty::Symbol | Ty::RefinedSymbol(_) => Some("Symbol"),
            Ty::Array(_) | Ty::Tuple(_) => Some("Array"),
            Ty::Map(..) => Some("Map"),
            Ty::Set(_) => Some("Set"),
            Ty::Promise(_) => Some("Promise"),
            _ => None,
        }
    }
}
