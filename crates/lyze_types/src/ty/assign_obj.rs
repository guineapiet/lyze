use rustc_hash::FxHashSet;

use super::{FnSig, ObjectTy, Ty, TypeId, TypeStore};

impl TypeStore {
    pub(super) fn is_iterable_assignable(
        &self,
        src: &Ty,
        dest_elem: TypeId,
        dest_is_async: bool,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        let dest_any = matches!(self.get(dest_elem), Ty::Unknown | Ty::Any);
        match src {
            Ty::Array(e) => {
                !dest_is_async
                    && (dest_any
                        || matches!(self.get(*e), Ty::Never)
                        || self.is_assignable_inner(*e, dest_elem, visited, depth))
            }
            Ty::Tuple(items) => {
                !dest_is_async
                    && (dest_any
                        || items
                            .iter()
                            .all(|&i| self.is_assignable_inner(i, dest_elem, visited, depth)))
            }
            Ty::Set(e) => {
                !dest_is_async
                    && (dest_any || self.is_assignable_inner(*e, dest_elem, visited, depth))
            }
            Ty::Map(k, v) => {
                if dest_is_async {
                    return false;
                }
                if dest_any {
                    return true;
                }
                match self.get(dest_elem) {
                    Ty::Tuple(dt) if dt.len() == 2 => {
                        self.is_assignable_inner(*k, dt[0], visited, depth)
                            && self.is_assignable_inner(*v, dt[1], visited, depth)
                    }
                    Ty::Array(de) => {
                        self.is_assignable_inner(*k, *de, visited, depth)
                            && self.is_assignable_inner(*v, *de, visited, depth)
                    }
                    _ => false,
                }
            }
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => {
                !dest_is_async
                    && (dest_any
                        || self.is_assignable_inner(TypeStore::STRING, dest_elem, visited, depth))
            }
            Ty::Object(so) => {
                if let Some(sn) = so.nominal
                    && self.is_stdlib_nominal(sn)
                {
                    let name = self.nominal_name(sn);
                    if dest_is_async && name == "ReadableStream" {
                        return true;
                    }
                    if !dest_is_async && crate::ty::is_numeric_typed_array_name(name) {
                        return dest_any
                            || self.is_assignable_inner(
                                TypeStore::NUMBER,
                                dest_elem,
                                visited,
                                depth,
                            );
                    }
                    if !dest_is_async && matches!(name, "BigInt64Array" | "BigUint64Array") {
                        return dest_any
                            || self.is_assignable_inner(
                                TypeStore::BIGINT,
                                dest_elem,
                                visited,
                                depth,
                            );
                    }
                }
                if let Some((src_elem, src_is_async)) = self.extract_iterable_target_elem(so)
                    && src_is_async == dest_is_async
                {
                    return dest_any
                        || self.is_assignable_inner(src_elem, dest_elem, visited, depth);
                }
                false
            }
            _ => false,
        }
    }

    pub(super) fn is_object_assignable_to_object(
        &self,
        so: &ObjectTy,
        do_: &ObjectTy,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        if let Some(dn) = do_.nominal
            && let Some(sn) = so.nominal
        {
            if self.is_nominal_subtype(sn, dn) {
                return true;
            }
            if self.is_stdlib_nominal(dn)
                && self.is_stdlib_nominal(sn)
                && self.nominal_name(dn) == "ArrayBufferView"
                && matches!(
                    self.nominal_name(sn),
                    "Int8Array"
                        | "Uint8Array"
                        | "Uint8ClampedArray"
                        | "Int16Array"
                        | "Uint16Array"
                        | "Int32Array"
                        | "Uint32Array"
                        | "Float16Array"
                        | "Float32Array"
                        | "Float64Array"
                        | "BigInt64Array"
                        | "BigUint64Array"
                        | "DataView"
                )
            {
                return true;
            }
        }
        if let Some(dn) = do_.nominal
            && !so.nominal.is_some_and(|sn| self.is_nominal_subtype(sn, dn))
        {
            if so.nominal.is_some_and(|sn| {
                self.is_specialized_nominal(dn)
                    && self.nominal_parent(dn).is_some_and(|dp| {
                        dp == sn
                            || (self.is_specialized_nominal(sn)
                                && self.nominal_parent(sn) == Some(dp))
                    })
            }) {
            } else if self.is_stdlib_nominal(dn)
                && do_.properties.is_empty()
                && do_.string_index.is_none()
                && self.is_object_assignable_to_stdlib_dict(so, self.nominal_name(dn))
            {
                return true;
            } else if so.nominal.is_none()
                && !self.is_stdlib_nominal(dn)
                && !self.is_nominal_strict_closed(dn)
                && !do_.properties.is_empty()
                && !do_.properties.iter().any(|p| p.name.starts_with('#'))
            {
            } else if so.nominal.is_none()
                && !self.is_stdlib_nominal(dn)
                && !self.is_nominal_strict_closed(dn)
                && do_.properties.is_empty()
                && let Some(def) = self.pending_nominals.get(&dn)
                && !def.properties.is_empty()
                && !def.properties.iter().any(|p| p.name.starts_with('#'))
                && def.properties.iter().all(|dp| {
                    dp.optional
                        || so.string_index.is_some()
                        || so.properties.iter().any(|sp| sp.name == dp.name)
                })
            {
                return true;
            } else {
                return false;
            }
        }
        for dprop in &do_.properties {
            if let Some(sprop) = so.properties.iter().find(|p| p.name == dprop.name) {
                if !self.is_assignable_inner(sprop.ty, dprop.ty, visited, depth + 1) {
                    return false;
                }
            } else if do_.nominal.is_none()
                && let Some(sn) = so.nominal
                && let Some(sty) = self.peek_nominal_member(sn, &dprop.name)
            {
                if !self.is_assignable_inner(sty, dprop.ty, visited, depth + 1) {
                    return false;
                }
            } else if let Some(idx_ty) = so.string_index {
                if !self.is_assignable_inner(idx_ty, dprop.ty, visited, depth + 1) {
                    return false;
                }
            } else if !dprop.optional {
                if do_.open
                    && do_.nominal.is_none()
                    && so.open
                    && !so.nominal.is_some_and(|sn| {
                        self.is_stdlib_nominal(sn) || self.is_nominal_strict_closed(sn)
                    })
                {
                    continue;
                }
                return false;
            }
        }
        if let Some(d_idx) = do_.string_index {
            if let Some(s_idx) = so.string_index {
                if !self.is_assignable_inner(s_idx, d_idx, visited, depth + 1) {
                    return false;
                }
            } else if !so
                .properties
                .iter()
                .all(|p| self.is_assignable_inner(p.ty, d_idx, visited, depth + 1))
            {
                return false;
            }
        }
        if let Some(d_num) = do_.number_index
            && let Some(s_num) = so.number_index
            && !self.is_assignable_inner(s_num, d_num, visited, depth + 1)
        {
            return false;
        }
        true
    }

    fn is_object_assignable_to_stdlib_dict(&self, so: &ObjectTy, iface_name: &str) -> bool {
        let reg = lyze_stdlib::StdlibRegistry::global();
        let Some(iface) = reg.lookup_interface(iface_name) else {
            return false;
        };
        if !iface.call_sigs.is_empty() || !iface.ctor_sigs.is_empty() {
            return false;
        }
        let members = reg.collect_interface_members(iface_name);
        if members.is_empty() {
            return false;
        }
        for m in members {
            if matches!(
                m.ty,
                lyze_stdlib::model::StdlibType::Fn(_)
                    | lyze_stdlib::model::StdlibType::Overloaded(_)
            ) {
                return false;
            }
            if !m.optional {
                let name = reg.str_at(m.name);
                let found_in_props = so.properties.iter().any(|p| &*p.name == name);
                let found_in_nominal = so
                    .nominal
                    .is_some_and(|sn| self.peek_nominal_has_member(sn, name));
                if !found_in_props && !found_in_nominal && so.string_index.is_none() {
                    return false;
                }
            }
        }
        true
    }

    pub fn is_assignable_to_optional(&self, src: TypeId, dst: TypeId) -> bool {
        if self.is_assignable(src, dst) || self.is_assignable(src, Self::UNDEFINED) {
            return true;
        }
        if let Ty::Union(members) = self.get(src) {
            return members
                .iter()
                .all(|&m| self.is_assignable_to_optional(m, dst));
        }
        false
    }

    pub(super) fn is_fn_assignable(
        &self,
        src: &FnSig,
        dst: &FnSig,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        if !matches!(self.get(dst.ret), Ty::Void)
            && !self.is_assignable_inner(src.ret, dst.ret, visited, depth)
        {
            return false;
        }
        let required_src = src.params.iter().take_while(|p| !p.optional).count();
        if required_src > dst.params.len() && dst.rest_param.is_none() {
            return false;
        }
        for (i, sp) in src.params.iter().enumerate() {
            if let Some(dp) = dst.params.get(i) {
                let ok = if sp.optional {
                    self.is_assignable_to_optional(dp.ty, sp.ty)
                } else {
                    self.is_assignable_inner(dp.ty, sp.ty, visited, depth)
                };
                if !ok {
                    return false;
                }
            } else if let Some(dr) = dst.rest_param {
                let ok = if sp.optional {
                    self.is_assignable_to_optional(dr, sp.ty)
                } else {
                    self.is_assignable_inner(dr, sp.ty, visited, depth)
                };
                if !ok {
                    return false;
                }
            }
        }
        true
    }

    pub fn is_disjoint(&self, a: TypeId, b: TypeId) -> bool {
        self.is_disjoint_inner(a, b, 0)
    }

    fn is_disjoint_inner(&self, a: TypeId, b: TypeId, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        if a == b {
            return matches!(self.get(a), Ty::Never);
        }
        let ta = self.get(a);
        let tb = self.get(b);

        if matches!(ta, Ty::Never) || matches!(tb, Ty::Never) {
            return true;
        }
        if matches!(
            ta,
            Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown | Ty::TypeParam(_)
        ) || matches!(
            tb,
            Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown | Ty::TypeParam(_)
        ) {
            return false;
        }
        if let Ty::Union(ma) = ta {
            return ma.iter().all(|&x| self.is_disjoint_inner(x, b, depth + 1));
        }
        if let Ty::Union(mb) = tb {
            return mb.iter().all(|&y| self.is_disjoint_inner(a, y, depth + 1));
        }

        match (ta, tb) {
            (Ty::NumberLiteral(x), Ty::NumberLiteral(y)) => x != y,
            (Ty::RefinedNumber(x), Ty::RefinedNumber(y)) => x.is_disjoint(y),
            (Ty::RefinedNumber(x), Ty::NumberLiteral(y))
            | (Ty::NumberLiteral(y), Ty::RefinedNumber(x)) => {
                x.is_disjoint(&crate::domain::NumDomain::singleton(f64::from_bits(*y)))
            }
            (Ty::RefinedNumber(_), Ty::Number) | (Ty::Number, Ty::RefinedNumber(_)) => false,
            (Ty::StringLiteral(x), Ty::StringLiteral(y)) => x != y,
            (Ty::RefinedString(x), Ty::RefinedString(y)) => x.is_disjoint(y),
            (Ty::RefinedString(x), Ty::StringLiteral(y))
            | (Ty::StringLiteral(y), Ty::RefinedString(x)) => {
                x.is_disjoint(&crate::domain::StrDomain::from_literal(y))
            }
            (Ty::RefinedString(_), Ty::String) | (Ty::String, Ty::RefinedString(_)) => false,
            (Ty::RefinedBigInt(x), Ty::RefinedBigInt(y)) => x.is_disjoint(y),
            (Ty::RefinedBigInt(_), Ty::BigInt) | (Ty::BigInt, Ty::RefinedBigInt(_)) => false,
            (Ty::RefinedSymbol(x), Ty::RefinedSymbol(y)) => x.is_disjoint(y),
            (Ty::RefinedSymbol(_), Ty::Symbol) | (Ty::Symbol, Ty::RefinedSymbol(_)) => false,
            (Ty::BoolLiteral(x), Ty::BoolLiteral(y)) => x != y,
            (Ty::Number, Ty::NumberLiteral(_))
            | (Ty::NumberLiteral(_), Ty::Number)
            | (Ty::String, Ty::StringLiteral(_))
            | (Ty::StringLiteral(_), Ty::String)
            | (Ty::Boolean, Ty::BoolLiteral(_))
            | (Ty::BoolLiteral(_), Ty::Boolean)
            | (Ty::Undefined, Ty::Void)
            | (Ty::Void, Ty::Undefined) => false,
            (Ty::Object(oa), Ty::Object(ob)) => {
                if let (Some(na), Some(nb)) = (oa.nominal, ob.nominal)
                    && !self.is_nominal_subtype(na, nb)
                    && !self.is_nominal_subtype(nb, na)
                {
                    return true;
                }
                for pa in &oa.properties {
                    if let Some(pb) = ob.properties.iter().find(|p| p.name == pa.name)
                        && !pa.optional
                        && !pb.optional
                        && self.is_disjoint_inner(pa.ty, pb.ty, depth + 1)
                    {
                        return true;
                    }
                }
                false
            }
            (Ty::Array(_), Ty::Tuple(_)) | (Ty::Tuple(_), Ty::Array(_)) => false,
            (Ty::Object(_), Ty::Callable(_)) | (Ty::Callable(_), Ty::Object(_)) => false,
            _ => std::mem::discriminant(ta) != std::mem::discriminant(tb),
        }
    }
}
