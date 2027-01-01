use rustc_hash::FxHashSet;

use crate::domain::{BigIntDomain, NumDomain, StrDomain};

use super::{Ty, TypeId, TypeStore};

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
            Ty::BigInt => self.refined_bigint(BigIntDomain::singleton(0)),
            Ty::TypeParam(idx) => {
                if let Some(bound) = self.type_param_bound(idx)
                    && self.keep_falsy(bound) == Self::NEVER
                {
                    Self::NEVER
                } else {
                    id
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
        let mut visited = FxHashSet::default();
        self.is_assignable_inner(src, dst, &mut visited, 0)
    }

    pub(super) fn is_assignable_inner(
        &self,
        src: TypeId,
        dst: TypeId,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        if src == dst {
            return true;
        }
        if depth > 256 {
            return false;
        }
        if !visited.insert((src, dst)) {
            return true;
        }
        let res = self.is_assignable_step(src, dst, visited, depth);
        if !res {
            visited.remove(&(src, dst));
        }
        res
    }

    fn is_assignable_step(
        &self,
        src: TypeId,
        dst: TypeId,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        let u_src = self.unwrap_recursive_alias(src);
        let u_dst = self.unwrap_recursive_alias(dst);
        if u_src != src || u_dst != dst {
            return self.is_assignable_inner(u_src, u_dst, visited, depth + 1);
        }
        let s = self.get(src);
        let d = self.get(dst);

        if matches!(s, Ty::Never | Ty::Any | Ty::Dynamic(_) | Ty::Error) {
            return true;
        }
        if matches!(d, Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error) {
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
                .all(|&m| self.is_assignable_inner(m, dst, visited, depth + 1));
        }
        if let Ty::Union(dst_members) = d {
            if dst_members
                .iter()
                .any(|&m| self.is_assignable_inner(src, m, visited, depth + 1))
            {
                return true;
            }
            if let Ty::Array(se) = s
                && let Ty::Union(src_elems) = self.get(*se)
                && src_elems.iter().all(|&em| {
                    dst_members.iter().any(|&dm| {
                        matches!(self.get(dm), Ty::Array(de) if self.is_assignable_inner(em, *de, visited, depth + 1))
                    })
                })
            {
                return true;
            }
            return false;
        }

        if let Ty::TypeParam(idx) = s {
            if let Some(bound) = self.type_param_bound(*idx) {
                return self.is_assignable_inner(bound, dst, visited, depth + 1);
            }
            return false;
        }
        if matches!(d, Ty::TypeParam(_)) {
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
                d.exact_singleton_f64() == Some(*bits)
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
            (Ty::Array(se), Ty::Array(de)) => {
                self.is_assignable_inner(*se, *de, visited, depth + 1)
            }
            (Ty::Array(se), Ty::Object(do_))
                if do_.nominal.is_none()
                    && do_.string_index.is_none()
                    && let Some(de) = do_.number_index
                    && do_.properties.iter().all(|dp| {
                        dp.optional
                            || (dp.name.as_ref() == "length"
                                && (matches!(self.get(dp.ty), Ty::Number | Ty::RefinedNumber(_))
                                    || self.is_assignable_inner(
                                        TypeStore::NUMBER,
                                        dp.ty,
                                        visited,
                                        depth + 1,
                                    )))
                    }) =>
            {
                self.is_assignable_inner(*se, de, visited, depth + 1)
            }
            (Ty::Tuple(se), Ty::Object(do_))
                if do_.nominal.is_none()
                    && do_.string_index.is_none()
                    && let Some(de) = do_.number_index
                    && do_.properties.iter().all(|dp| {
                        dp.optional
                            || (dp.name.as_ref() == "length"
                                && (matches!(self.get(dp.ty), Ty::Number | Ty::RefinedNumber(_))
                                    || self.is_assignable_inner(
                                        TypeStore::NUMBER,
                                        dp.ty,
                                        visited,
                                        depth + 1,
                                    )))
                    }) =>
            {
                se.iter()
                    .all(|&a| self.is_assignable_inner(a, de, visited, depth + 1))
            }
            (Ty::Object(so), Ty::Object(do_))
                if do_.nominal.is_none()
                    && do_.string_index.is_none()
                    && let Some(de) = do_.number_index
                    && let Some(nom) = so.nominal
                    && self.is_stdlib_nominal(nom)
                    && let Some(elem_ty) =
                        super::iter::typed_array_elem_ty_for_name_ro(self.nominal_name(nom))
                    && do_.properties.iter().all(|dp| {
                        dp.optional
                            || (dp.name.as_ref() == "length"
                                && (matches!(self.get(dp.ty), Ty::Number | Ty::RefinedNumber(_))
                                    || self.is_assignable_inner(
                                        TypeStore::NUMBER,
                                        dp.ty,
                                        visited,
                                        depth + 1,
                                    )))
                    }) =>
            {
                self.is_assignable_inner(elem_ty, de, visited, depth + 1)
            }
            (Ty::Array(se), Ty::Object(do_))
                if do_
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let Some(de) = do_.number_index =>
            {
                self.is_assignable_inner(*se, de, visited, depth + 1)
            }
            (Ty::Tuple(se), Ty::Object(do_))
                if do_
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let Some(de) = do_.number_index =>
            {
                se.iter()
                    .all(|&a| self.is_assignable_inner(a, de, visited, depth + 1))
            }
            (Ty::Object(so), Ty::Object(do_))
                if so
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && do_
                        .nominal
                        .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let (Some(se), Some(de)) = (so.number_index, do_.number_index) =>
            {
                self.is_assignable_inner(se, de, visited, depth + 1)
            }
            (Ty::Tuple(se), Ty::Tuple(de)) => {
                se.len() == de.len()
                    && se
                        .iter()
                        .zip(de.iter())
                        .all(|(&a, &b)| self.is_assignable_inner(a, b, visited, depth + 1))
            }
            (Ty::Tuple(se), Ty::Array(de)) => se
                .iter()
                .all(|&a| self.is_assignable_inner(a, *de, visited, depth + 1)),
            (Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_), Ty::Object(do_))
                if do_.nominal.is_none()
                    && do_.string_index.is_none()
                    && do_.number_index.is_none()
                    && !do_.properties.is_empty()
                    && do_.properties.iter().all(|dp| {
                        dp.optional
                            || (dp.name.as_ref() == "length"
                                && self.is_assignable_inner(
                                    TypeStore::NUMBER,
                                    dp.ty,
                                    visited,
                                    depth + 1,
                                ))
                    }) =>
            {
                true
            }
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
                }) && self.is_assignable_inner(TypeStore::NUMBER, *de, visited, depth + 1) =>
            {
                true
            }
            (Ty::Promise(si), Ty::Promise(di)) => {
                self.is_assignable_inner(*si, *di, visited, depth + 1)
            }
            (Ty::Map(sk, sv), Ty::Map(dk, dv)) => {
                self.is_assignable_inner(*sk, *dk, visited, depth + 1)
                    && self.is_assignable_inner(*sv, *dv, visited, depth + 1)
            }
            (Ty::Set(se), Ty::Set(de)) => self.is_assignable_inner(*se, *de, visited, depth + 1),
            (Ty::Callable(sc), Ty::Callable(dc)) => {
                if !dc.call_sigs.is_empty() {
                    if sc.call_sigs.is_empty() {
                        return false;
                    }
                    let calls_ok = dc.call_sigs.iter().all(|df| {
                        sc.call_sigs
                            .iter()
                            .any(|sf| self.is_fn_assignable(sf, df, visited, depth + 1))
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
                            .any(|sf| self.is_fn_assignable(sf, df, visited, depth + 1))
                    });
                    if !ctors_ok {
                        return false;
                    }
                }
                for dprop in &dc.static_props {
                    if let Some(sprop) = sc.static_props.iter().find(|p| p.name == dprop.name) {
                        if !self.is_assignable_inner(sprop.ty, dprop.ty, visited, depth + 1) {
                            return false;
                        }
                    } else if !dprop.optional {
                        return false;
                    }
                }
                true
            }
            (Ty::Callable(sc), Ty::Object(do_)) if do_.nominal.is_none() => {
                let reg = lyze_stdlib::StdlibRegistry::global();
                for dprop in &do_.properties {
                    if let Some(sprop) = sc.static_props.iter().find(|p| p.name == dprop.name) {
                        if !self.is_assignable_inner(sprop.ty, dprop.ty, visited, depth + 1) {
                            return false;
                        }
                    } else if let Some(member) = reg.lookup_member("Function", dprop.name.as_ref())
                    {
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
                    } else if !dprop.optional {
                        return false;
                    }
                }
                true
            }
            (src_ty, Ty::Object(do_))
                if do_.nominal.is_none()
                    && !matches!(src_ty, Ty::Callable(_))
                    && let Some((dest_elem, dest_is_async)) =
                        self.extract_iterable_target_elem(do_) =>
            {
                if self.is_iterable_assignable(src_ty, dest_elem, dest_is_async, visited, depth + 1)
                {
                    return true;
                }
                if let Ty::Object(so) = src_ty {
                    return self.is_object_assignable_to_object(so, do_, visited, depth + 1);
                }
                false
            }
            (src_ty, Ty::Object(do_))
                if do_.nominal.is_none()
                    && do_.string_index.is_none()
                    && do_.number_index.is_none()
                    && !do_.properties.is_empty()
                    && (matches!(src_ty, Ty::Array(_))
                        || matches!(src_ty, Ty::Object(so) if so.nominal.is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")))
                    && do_.properties.iter().all(|dp| {
                        let n = dp.name.as_ref();
                        dp.optional
                            || n == crate::ty::iter::ITERATOR_SYM_PROP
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
                    }) =>
            {
                true
            }
            (Ty::Object(so), Ty::Object(do_)) => {
                self.is_object_assignable_to_object(so, do_, visited, depth)
            }
            (src_ty, Ty::Object(do_))
                if do_.open
                    && do_.nominal.is_none()
                    && do_.string_index.is_none()
                    && do_.number_index.is_none()
                    && !do_.properties.is_empty()
                    && self.is_builtin_or_prim_for_structural_row(src_ty) =>
            {
                let reg = lyze_stdlib::StdlibRegistry::global();
                let iface = self.structural_row_stdlib_iface(src_ty);
                let mut matched_any = false;
                for dprop in &do_.properties {
                    let pname = dprop.name.as_ref();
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
                        if !self.is_assignable_inner(
                            TypeStore::NUMBER,
                            dprop.ty,
                            visited,
                            depth + 1,
                        ) {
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
            _ => false,
        }
    }

    fn is_builtin_or_prim_for_structural_row(&self, ty: &Ty) -> bool {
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

    fn structural_row_stdlib_iface(&self, ty: &Ty) -> Option<&'static str> {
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
