use crate::domain::{BigIntDomain, NanState, NumDomain, StrDomain};

use super::{FnSig, ObjectTy, Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn widen_literal(&self, id: TypeId) -> TypeId {
        match self.get(id) {
            Ty::NumberLiteral(_) | Ty::RefinedNumber(_) => Self::NUMBER,
            Ty::StringLiteral(_) | Ty::RefinedString(_) => Self::STRING,
            Ty::BoolLiteral(_) => Self::BOOLEAN,
            Ty::RefinedBigInt(_) => Self::BIGINT,
            Ty::RefinedSymbol(_) => Self::SYMBOL,
            _ => id,
        }
    }

    pub fn widen_union_literals(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::NumberLiteral(_)
            | Ty::StringLiteral(_)
            | Ty::BoolLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::RefinedString(_)
            | Ty::RefinedBigInt(_)
            | Ty::RefinedSymbol(_) => self.widen_literal(id),
            Ty::Union(members) => {
                let mut str_lit_count = 0usize;
                let mut num_lit_count = 0usize;
                for &m in &members {
                    match self.get(m) {
                        Ty::StringLiteral(_) => str_lit_count += 1,
                        Ty::NumberLiteral(_) => num_lit_count += 1,
                        _ => {}
                    }
                }
                let preserve_str_lits = (2..=16).contains(&str_lit_count);
                let preserve_num_lits = (2..=16).contains(&num_lit_count);
                let has_bool_false = members
                    .iter()
                    .any(|&m| matches!(self.get(m), Ty::BoolLiteral(false)));
                let has_bool_true = members
                    .iter()
                    .any(|&m| matches!(self.get(m), Ty::BoolLiteral(true) | Ty::Boolean));
                let has_non_bool = members.iter().any(|&m| {
                    !matches!(
                        self.get(m),
                        Ty::BoolLiteral(_)
                            | Ty::Boolean
                            | Ty::Null
                            | Ty::Undefined
                            | Ty::Void
                            | Ty::Never
                    )
                });
                let preserve_false = has_bool_false && !has_bool_true && has_non_bool;
                let widened: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| match self.get(m) {
                        Ty::StringLiteral(_) if preserve_str_lits => m,
                        Ty::NumberLiteral(_) if preserve_num_lits => m,
                        Ty::BoolLiteral(false) if preserve_false => m,
                        _ => self.widen_literal(m),
                    })
                    .collect();
                self.union(widened)
            }
            _ => id,
        }
    }

    pub fn coalesce_literals(&mut self, id: TypeId, max_per_sort: usize) -> TypeId {
        let Ty::Union(members) = self.get(id).clone() else {
            return id;
        };
        let mut str_count = 0usize;
        let mut num_count = 0usize;
        for &m in &members {
            match self.get(m) {
                Ty::StringLiteral(_) => str_count += 1,
                Ty::NumberLiteral(_) => num_count += 1,
                _ => {}
            }
        }
        let widen_str = str_count > max_per_sort;
        let widen_num = num_count > max_per_sort;
        if !widen_str && !widen_num {
            return id;
        }
        let next: Vec<TypeId> = members
            .into_iter()
            .map(|m| match self.get(m) {
                Ty::StringLiteral(_) if widen_str => Self::STRING,
                Ty::NumberLiteral(_) if widen_num => Self::NUMBER,
                _ => m,
            })
            .collect();
        self.union(next)
    }

    pub fn is_gradual(&self, id: TypeId) -> bool {
        matches!(self.get(id), Ty::Any | Ty::Dynamic(_) | Ty::Error)
    }

    pub fn is_dynamic(&self, id: TypeId) -> bool {
        matches!(self.get(id), Ty::Dynamic(_))
    }

    pub fn is_nullable(&self, id: TypeId) -> bool {
        match self.get(id) {
            Ty::Null | Ty::Undefined | Ty::Void => true,
            Ty::Union(members) => members.iter().any(|&m| self.is_nullable(m)),
            _ => false,
        }
    }

    pub fn is_promise(&self, id: TypeId) -> bool {
        match self.get(id) {
            Ty::Promise(_) => true,
            Ty::Union(members) => members.iter().any(|&m| self.is_promise(m)),
            _ => false,
        }
    }

    pub fn awaited(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Promise(inner) => self.awaited(inner),
            Ty::Union(members) => {
                let mapped: Vec<TypeId> = members.into_iter().map(|m| self.awaited(m)).collect();
                self.union(mapped)
            }
            _ => id,
        }
    }

    pub fn remove_nullish(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null | Ty::Undefined | Ty::Void => Self::NEVER,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.get(m), Ty::Null | Ty::Undefined | Ty::Void))
                    .collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn remove_null(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null => Self::NEVER,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.get(m), Ty::Null))
                    .collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn remove_undefined(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Undefined => Self::NEVER,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members
                    .into_iter()
                    .filter(|&m| !matches!(self.get(m), Ty::Undefined))
                    .collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn keep_truthy(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null | Ty::Undefined | Ty::Void | Ty::BoolLiteral(false) => Self::NEVER,
            Ty::StringLiteral(s) if s.is_empty() => Self::NEVER,
            Ty::NumberLiteral(bits)
                if f64::from_bits(bits) == 0.0 || f64::from_bits(bits).is_nan() =>
            {
                Self::NEVER
            }
            Ty::RefinedNumber(nd) => {
                let kept = nd.keep_truthy();
                self.refined_number(kept)
            }
            Ty::RefinedString(sd) => {
                let kept = sd.keep_truthy();
                self.refined_string(kept)
            }
            Ty::RefinedBigInt(bd) => {
                let kept = bd.exclude_singleton(0);
                self.refined_bigint(kept)
            }
            Ty::Boolean => self.bool_lit(true),
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members.into_iter().map(|m| self.keep_truthy(m)).collect();
                self.union(kept)
            }
            _ => id,
        }
    }

    pub fn keep_falsy(&mut self, id: TypeId) -> TypeId {
        match self.get(id).clone() {
            Ty::Null | Ty::Undefined | Ty::Void | Ty::BoolLiteral(false) => id,
            Ty::BoolLiteral(true) => Self::NEVER,
            Ty::Boolean => self.bool_lit(false),
            Ty::StringLiteral(s) => {
                if s.is_empty() {
                    id
                } else {
                    Self::NEVER
                }
            }
            Ty::String => self.string_lit(""),
            Ty::RefinedString(sd) => {
                if sd.len.contains_finite(0.0) {
                    self.string_lit("")
                } else {
                    Self::NEVER
                }
            }
            Ty::NumberLiteral(bits) => {
                let n = f64::from_bits(bits);
                if n == 0.0 || n.is_nan() {
                    id
                } else {
                    Self::NEVER
                }
            }
            Ty::RefinedNumber(nd) => {
                let kept = nd.keep_falsy();
                if kept.is_bottom() {
                    Self::NEVER
                } else {
                    self.refined_number(kept)
                }
            }
            Ty::RefinedBigInt(bd) => {
                if bd.contains(0) {
                    self.refined_bigint(BigIntDomain::singleton(0))
                } else {
                    Self::NEVER
                }
            }
            Ty::Number => Self::NUMBER,
            Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown => id,
            Ty::Union(members) => {
                let kept: Vec<TypeId> = members.into_iter().map(|m| self.keep_falsy(m)).collect();
                self.union(kept)
            }
            _ => Self::NEVER,
        }
    }

    pub fn is_assignable(&self, src: TypeId, dst: TypeId) -> bool {
        self.is_assignable_inner(src, dst, 0)
    }

    fn is_assignable_inner(&self, src: TypeId, dst: TypeId, depth: usize) -> bool {
        if src == dst || depth > 16 {
            return true;
        }
        let s = self.get(src);
        let d = self.get(dst);

        if matches!(
            s,
            Ty::Never | Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::TypeParam(_)
        ) {
            return true;
        }
        if matches!(
            d,
            Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::TypeParam(_)
        ) {
            return true;
        }
        if matches!(d, Ty::Never) {
            return false;
        }
        if matches!(s, Ty::Unknown) {
            return false;
        }

        if let Ty::Union(src_members) = s {
            return src_members
                .iter()
                .all(|&m| self.is_assignable_inner(m, dst, depth + 1));
        }
        if let Ty::Union(dst_members) = d {
            if dst_members
                .iter()
                .any(|&m| self.is_assignable_inner(src, m, depth + 1))
            {
                return true;
            }
            if let Ty::Array(se) = s
                && let Ty::Union(src_elems) = self.get(*se)
                && src_elems.iter().all(|&em| {
                    dst_members.iter().any(|&dm| {
                        matches!(self.get(dm), Ty::Array(de) if self.is_assignable_inner(em, *de, depth + 1))
                    })
                })
            {
                return true;
            }
            return false;
        }

        match (s, d) {
            (Ty::NumberLiteral(_), Ty::Number) => true,
            (Ty::RefinedNumber(_), Ty::Number) => true,
            (Ty::Number, Ty::RefinedNumber(d)) => NumDomain::top().is_subset(d),
            (Ty::NumberLiteral(bits), Ty::RefinedNumber(d)) => {
                NumDomain::singleton(f64::from_bits(*bits)).is_subset(d)
            }
            (Ty::RefinedNumber(d), Ty::NumberLiteral(bits)) => {
                d.nan == NanState::Absent && d.singleton_f64() == Some(*bits)
            }
            (Ty::RefinedNumber(a), Ty::RefinedNumber(b)) => a.is_subset(b),
            (Ty::StringLiteral(_), Ty::String) => true,
            (Ty::RefinedString(_), Ty::String) => true,
            (Ty::String, Ty::RefinedString(d)) => d.is_top(),
            (Ty::StringLiteral(s), Ty::RefinedString(d)) => StrDomain::from_literal(s).is_subset(d),
            (Ty::RefinedString(d), Ty::StringLiteral(s)) => d.singleton_str() == Some(s.as_ref()),
            (Ty::RefinedString(a), Ty::RefinedString(b)) => a.is_subset(b),
            (Ty::RefinedBigInt(_), Ty::BigInt) => true,
            (Ty::BigInt, Ty::RefinedBigInt(d)) => d.is_top(),
            (Ty::RefinedBigInt(a), Ty::RefinedBigInt(b)) => a.is_subset(b),
            (Ty::RefinedSymbol(_), Ty::Symbol) => true,
            (Ty::Symbol, Ty::RefinedSymbol(d)) => d.is_top(),
            (Ty::RefinedSymbol(a), Ty::RefinedSymbol(b)) => a.is_subset(b),
            (Ty::BoolLiteral(_), Ty::Boolean) => true,
            (Ty::Undefined, Ty::Void) => true,
            (Ty::Array(se), Ty::Array(de)) => self.is_assignable_inner(*se, *de, depth + 1),
            (Ty::Tuple(se), Ty::Tuple(de)) => {
                se.len() == de.len()
                    && se
                        .iter()
                        .zip(de.iter())
                        .all(|(&a, &b)| self.is_assignable_inner(a, b, depth + 1))
            }
            (Ty::Tuple(se), Ty::Array(de)) => se
                .iter()
                .all(|&a| self.is_assignable_inner(a, *de, depth + 1)),
            (
                Ty::Array(_)
                | Ty::Tuple(_)
                | Ty::Callable(_)
                | Ty::Map(..)
                | Ty::Set(_)
                | Ty::Number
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
                | Ty::RefinedSymbol(_),
                Ty::Object(do_),
            ) if do_.open
                && do_.nominal.is_none()
                && do_.properties.is_empty()
                && do_.string_index.is_none() =>
            {
                true
            }
            (Ty::Object(so), Ty::Array(de))
                if so.nominal.is_some_and(|sn| {
                    self.is_stdlib_nominal(sn)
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
                        )
                }) && self.is_assignable_inner(TypeStore::NUMBER, *de, depth + 1) =>
            {
                true
            }
            (Ty::Promise(si), Ty::Promise(di)) => self.is_assignable_inner(*si, *di, depth + 1),
            (Ty::Map(sk, sv), Ty::Map(dk, dv)) => {
                self.is_assignable_inner(*sk, *dk, depth + 1)
                    && self.is_assignable_inner(*sv, *dv, depth + 1)
            }
            (Ty::Set(se), Ty::Set(de)) => self.is_assignable_inner(*se, *de, depth + 1),
            (Ty::Callable(sc), Ty::Callable(dc)) => {
                if !dc.call_sigs.is_empty() {
                    if sc.call_sigs.is_empty() {
                        return false;
                    }
                    let calls_ok = dc.call_sigs.iter().all(|df| {
                        sc.call_sigs
                            .iter()
                            .any(|sf| self.is_fn_assignable(sf, df, depth + 1))
                    });
                    if !calls_ok {
                        return false;
                    }
                } else if !dc.ctor_sigs.is_empty() {
                    if sc.ctor_sigs.is_empty() {
                        return false;
                    }
                    let ctors_ok = dc.ctor_sigs.iter().all(|df| {
                        sc.ctor_sigs
                            .iter()
                            .any(|sf| self.is_fn_assignable(sf, df, depth + 1))
                    });
                    if !ctors_ok {
                        return false;
                    }
                }
                for dprop in &dc.static_props {
                    if let Some(sprop) = sc.static_props.iter().find(|p| p.name == dprop.name) {
                        if !self.is_assignable_inner(sprop.ty, dprop.ty, depth + 1) {
                            return false;
                        }
                    } else if !dprop.optional {
                        return false;
                    }
                }
                true
            }
            (Ty::Callable(sc), Ty::Object(do_)) if do_.nominal.is_none() => {
                for dprop in &do_.properties {
                    if let Some(sprop) = sc.static_props.iter().find(|p| p.name == dprop.name) {
                        if !self.is_assignable_inner(sprop.ty, dprop.ty, depth + 1) {
                            return false;
                        }
                    } else if !dprop.optional {
                        return false;
                    }
                }
                true
            }
            (src_ty, Ty::Object(do_))
                if do_.nominal.is_none()
                    && self.extract_iterable_target_elem(do_).is_some()
                    && !matches!(src_ty, Ty::Callable(_)) =>
            {
                let (dest_elem, dest_is_async) = self.extract_iterable_target_elem(do_).unwrap();
                if self.is_iterable_assignable(src_ty, dest_elem, dest_is_async, depth + 1) {
                    return true;
                }
                if let Ty::Object(so) = src_ty {
                    return self.is_object_assignable_to_object(so, do_, depth + 1);
                }
                false
            }
            (Ty::Object(so), Ty::Object(do_)) => {
                self.is_object_assignable_to_object(so, do_, depth)
            }
            _ => false,
        }
    }

    fn is_iterable_assignable(
        &self,
        src: &Ty,
        dest_elem: TypeId,
        dest_is_async: bool,
        depth: usize,
    ) -> bool {
        let dest_any = matches!(self.get(dest_elem), Ty::Unknown | Ty::Any);
        match src {
            Ty::Array(e) => {
                !dest_is_async
                    && (dest_any
                        || matches!(self.get(*e), Ty::Never)
                        || self.is_assignable_inner(*e, dest_elem, depth))
            }
            Ty::Tuple(items) => {
                !dest_is_async
                    && (dest_any
                        || items
                            .iter()
                            .all(|&i| self.is_assignable_inner(i, dest_elem, depth)))
            }
            Ty::Set(e) => {
                !dest_is_async && (dest_any || self.is_assignable_inner(*e, dest_elem, depth))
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
                        self.is_assignable_inner(*k, dt[0], depth)
                            && self.is_assignable_inner(*v, dt[1], depth)
                    }
                    Ty::Array(de) => {
                        self.is_assignable_inner(*k, *de, depth)
                            && self.is_assignable_inner(*v, *de, depth)
                    }
                    _ => false,
                }
            }
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => {
                !dest_is_async
                    && (dest_any || self.is_assignable_inner(TypeStore::STRING, dest_elem, depth))
            }
            Ty::Object(so) => {
                if let Some(sn) = so.nominal
                    && self.is_stdlib_nominal(sn)
                {
                    let name = self.nominal_name(sn);
                    if !dest_is_async && crate::ty::is_numeric_typed_array_name(name) {
                        return dest_any
                            || self.is_assignable_inner(TypeStore::NUMBER, dest_elem, depth);
                    }
                    if !dest_is_async && matches!(name, "BigInt64Array" | "BigUint64Array") {
                        return dest_any
                            || self.is_assignable_inner(TypeStore::BIGINT, dest_elem, depth);
                    }
                }
                if let Some((src_elem, src_is_async)) = self.extract_iterable_target_elem(so)
                    && src_is_async == dest_is_async
                {
                    return dest_any || self.is_assignable_inner(src_elem, dest_elem, depth);
                }
                false
            }
            _ => false,
        }
    }

    fn is_object_assignable_to_object(&self, so: &ObjectTy, do_: &ObjectTy, depth: usize) -> bool {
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
            if so.nominal.is_none()
                && self.is_stdlib_nominal(dn)
                && do_.properties.is_empty()
                && do_.string_index.is_none()
                && self.is_object_assignable_to_stdlib_dict(so, self.nominal_name(dn))
            {
                return true;
            }
            if so.nominal.is_none()
                && !self.is_stdlib_nominal(dn)
                && !self.is_nominal_strict_closed(dn)
                && !do_.properties.is_empty()
                && !do_.properties.iter().any(|p| p.name.starts_with('#'))
            {
            } else {
                return false;
            }
        }
        for dprop in &do_.properties {
            if let Some(sprop) = so.properties.iter().find(|p| p.name == dprop.name) {
                if !self.is_assignable_inner(sprop.ty, dprop.ty, depth + 1) {
                    return false;
                }
            } else if let Some(idx_ty) = so.string_index {
                if !self.is_assignable_inner(idx_ty, dprop.ty, depth + 1) {
                    return false;
                }
            } else if !dprop.optional {
                return false;
            }
        }
        if let Some(d_idx) = do_.string_index {
            if let Some(s_idx) = so.string_index {
                if !self.is_assignable_inner(s_idx, d_idx, depth + 1) {
                    return false;
                }
            } else if !so
                .properties
                .iter()
                .all(|p| self.is_assignable_inner(p.ty, d_idx, depth + 1))
            {
                return false;
            }
        }
        if let Some(d_num) = do_.number_index
            && let Some(s_num) = so.number_index
            && !self.is_assignable_inner(s_num, d_num, depth + 1)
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
                if !so.properties.iter().any(|p| &*p.name == name) && so.string_index.is_none() {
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

    fn is_fn_assignable(&self, src: &FnSig, dst: &FnSig, depth: usize) -> bool {
        if !matches!(self.get(dst.ret), Ty::Void)
            && !self.is_assignable_inner(src.ret, dst.ret, depth)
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
                    self.is_assignable_inner(dp.ty, sp.ty, depth)
                };
                if !ok {
                    return false;
                }
            } else if let Some(dr) = dst.rest_param {
                let ok = if sp.optional {
                    self.is_assignable_to_optional(dr, sp.ty)
                } else {
                    self.is_assignable_inner(dr, sp.ty, depth)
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
                x.is_disjoint(&NumDomain::singleton(f64::from_bits(*y)))
            }
            (Ty::RefinedNumber(_), Ty::Number) | (Ty::Number, Ty::RefinedNumber(_)) => false,
            (Ty::StringLiteral(x), Ty::StringLiteral(y)) => x != y,
            (Ty::RefinedString(x), Ty::RefinedString(y)) => x.is_disjoint(y),
            (Ty::RefinedString(x), Ty::StringLiteral(y))
            | (Ty::StringLiteral(y), Ty::RefinedString(x)) => {
                x.is_disjoint(&StrDomain::from_literal(y))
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
