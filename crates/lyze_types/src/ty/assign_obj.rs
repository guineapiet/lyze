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
            Ty::Object(so)
                if so
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let Some(e) = so.number_index =>
            {
                !dest_is_async
                    && (dest_any
                        || matches!(self.get(e), Ty::Never)
                        || self.is_assignable_inner(e, dest_elem, visited, depth))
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
            } else if (do_.nominal.is_none()
                || do_
                    .nominal
                    .is_some_and(|dn| self.is_specialized_nominal(dn)))
                && let Some(sn) = so.nominal
                && let Some(sty) = self.peek_nominal_member(sn, &dprop.name)
            {
                if !self.is_assignable_inner(sty, dprop.ty, visited, depth + 1) {
                    return false;
                }
            } else if crate::builtins::iterator::extract_iterator_elem(self, so).is_some()
                && crate::builtins::iterator::ITERATOR_PROTO_MEMBERS.contains(&dprop.name.as_ref())
            {
                continue;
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
        let required_src = src.params.iter().take_while(|p| !p.optional).count();
        if required_src > dst.params.len() && dst.rest_param.is_none() {
            return false;
        }
        if self.sig_has_type_param(src) {
            let mut tp_map: rustc_hash::FxHashMap<u8, TypeId> = rustc_hash::FxHashMap::default();
            let mut dst_tps: rustc_hash::FxHashSet<u8> = rustc_hash::FxHashSet::default();
            let mut tp_seen: FxHashSet<TypeId> = FxHashSet::default();
            for dp in &dst.params {
                self.collect_type_params_into(dp.ty, &mut dst_tps, &mut tp_seen, 0);
            }
            if let Some(dr) = dst.rest_param {
                self.collect_type_params_into(dr, &mut dst_tps, &mut tp_seen, 0);
            }
            self.collect_type_params_into(dst.ret, &mut dst_tps, &mut tp_seen, 0);
            let mut match_seen: FxHashSet<(TypeId, TypeId)> = FxHashSet::default();
            for (i, sp) in src.params.iter().enumerate() {
                if let Some(dp) = dst.params.get(i) {
                    self.match_type_params_readonly(
                        sp.ty,
                        dp.ty,
                        &dst_tps,
                        &mut tp_map,
                        &mut match_seen,
                        0,
                    );
                } else if let Some(dr) = dst.rest_param {
                    self.match_type_params_readonly(
                        sp.ty,
                        dr,
                        &dst_tps,
                        &mut tp_map,
                        &mut match_seen,
                        0,
                    );
                }
            }
            if !tp_map.is_empty() {
                for (i, sp) in src.params.iter().enumerate() {
                    if let Some(dp) = dst.params.get(i) {
                        let ok = if sp.optional {
                            self.is_assignable_inner(dp.ty, Self::UNDEFINED, visited, depth + 1)
                                || self.is_dst_assignable_to_mapped_src(
                                    dp.ty,
                                    sp.ty,
                                    &tp_map,
                                    visited,
                                    depth + 1,
                                )
                        } else {
                            self.is_dst_assignable_to_mapped_src(
                                dp.ty,
                                sp.ty,
                                &tp_map,
                                visited,
                                depth + 1,
                            )
                        };
                        if !ok {
                            return false;
                        }
                    } else if let Some(dr) = dst.rest_param {
                        let ok = if sp.optional {
                            self.is_assignable_inner(dr, Self::UNDEFINED, visited, depth + 1)
                                || self.is_dst_assignable_to_mapped_src(
                                    dr,
                                    sp.ty,
                                    &tp_map,
                                    visited,
                                    depth + 1,
                                )
                        } else {
                            self.is_dst_assignable_to_mapped_src(
                                dr,
                                sp.ty,
                                &tp_map,
                                visited,
                                depth + 1,
                            )
                        };
                        if !ok {
                            return false;
                        }
                    }
                }
                if !matches!(self.get(dst.ret), Ty::Void)
                    && !self.is_assignable_with_tp_map(
                        src.ret,
                        dst.ret,
                        &tp_map,
                        visited,
                        depth + 1,
                    )
                {
                    return false;
                }
                return true;
            }
        }
        if !matches!(self.get(dst.ret), Ty::Void)
            && !self.is_assignable_inner(src.ret, dst.ret, visited, depth)
        {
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

    fn collect_type_params_into(
        &self,
        ty: TypeId,
        out: &mut rustc_hash::FxHashSet<u8>,
        seen: &mut FxHashSet<TypeId>,
        depth: usize,
    ) {
        if depth > 6 || !seen.insert(ty) {
            return;
        }
        match self.get(ty) {
            Ty::TypeParam(idx) => {
                out.insert(*idx);
            }
            Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
                self.collect_type_params_into(*e, out, seen, depth + 1);
            }
            Ty::Map(k, v) => {
                self.collect_type_params_into(*k, out, seen, depth + 1);
                self.collect_type_params_into(*v, out, seen, depth + 1);
            }
            Ty::Tuple(ts) | Ty::Union(ts) => {
                for &t in ts {
                    self.collect_type_params_into(t, out, seen, depth + 1);
                }
            }
            Ty::Object(o) => {
                if o.nominal.is_some_and(|n| {
                    self.is_stdlib_nominal(n) && self.nominal_name(n) != "ReadonlyArray"
                }) {
                    return;
                }
                for p in &o.properties {
                    self.collect_type_params_into(p.ty, out, seen, depth + 1);
                }
                if let Some(idx) = o.string_index {
                    self.collect_type_params_into(idx, out, seen, depth + 1);
                }
                if let Some(idx) = o.number_index {
                    self.collect_type_params_into(idx, out, seen, depth + 1);
                }
            }
            Ty::Callable(c) => {
                for s in &c.call_sigs {
                    for p in &s.params {
                        self.collect_type_params_into(p.ty, out, seen, depth + 1);
                    }
                    if let Some(r) = s.rest_param {
                        self.collect_type_params_into(r, out, seen, depth + 1);
                    }
                    self.collect_type_params_into(s.ret, out, seen, depth + 1);
                }
            }
            _ => {}
        }
    }

    fn match_type_params_readonly(
        &self,
        pat: TypeId,
        actual: TypeId,
        forbidden: &rustc_hash::FxHashSet<u8>,
        out: &mut rustc_hash::FxHashMap<u8, TypeId>,
        seen: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) {
        if depth > 6 || !seen.insert((pat, actual)) {
            return;
        }
        match (self.get(pat), self.get(actual)) {
            (Ty::TypeParam(idx), _) if !forbidden.contains(idx) => {
                out.entry(*idx).or_insert(actual);
            }
            (Ty::Array(pe), Ty::Array(ae))
            | (Ty::Promise(pe), Ty::Promise(ae))
            | (Ty::Set(pe), Ty::Set(ae)) => {
                self.match_type_params_readonly(*pe, *ae, forbidden, out, seen, depth + 1);
            }
            (Ty::Map(pk, pv), Ty::Map(ak, av)) => {
                self.match_type_params_readonly(*pk, *ak, forbidden, out, seen, depth + 1);
                self.match_type_params_readonly(*pv, *av, forbidden, out, seen, depth + 1);
            }
            (Ty::Tuple(pts), Ty::Tuple(ats)) if pts.len() == ats.len() => {
                for (&p, &a) in pts.iter().zip(ats.iter()) {
                    self.match_type_params_readonly(p, a, forbidden, out, seen, depth + 1);
                }
            }
            (Ty::Object(po), Ty::Object(ao)) if po.nominal.is_none() && ao.nominal.is_none() => {
                for pp in &po.properties {
                    if let Some(ap) = ao.properties.iter().find(|p| p.name == pp.name) {
                        self.match_type_params_readonly(
                            pp.ty,
                            ap.ty,
                            forbidden,
                            out,
                            seen,
                            depth + 1,
                        );
                    }
                }
            }
            (Ty::Callable(pc), Ty::Callable(ac))
                if pc.call_sigs.len() == 1 && ac.call_sigs.len() == 1 =>
            {
                let ps = &pc.call_sigs[0];
                let asig = &ac.call_sigs[0];
                for (pp, ap) in ps.params.iter().zip(asig.params.iter()) {
                    self.match_type_params_readonly(pp.ty, ap.ty, forbidden, out, seen, depth + 1);
                }
                self.match_type_params_readonly(ps.ret, asig.ret, forbidden, out, seen, depth + 1);
            }
            _ => {}
        }
    }

    fn is_dst_assignable_to_mapped_src(
        &self,
        dst: TypeId,
        src_pat: TypeId,
        tp_map: &rustc_hash::FxHashMap<u8, TypeId>,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return true;
        }
        match (self.get(dst), self.get(src_pat)) {
            (_, Ty::TypeParam(idx)) => {
                if let Some(&mapped) = tp_map.get(idx) {
                    self.is_assignable_inner(dst, mapped, visited, depth + 1)
                } else {
                    self.is_assignable_inner(dst, src_pat, visited, depth + 1)
                }
            }
            (Ty::Union(dms), _) => dms.iter().all(|&dm| {
                self.is_dst_assignable_to_mapped_src(dm, src_pat, tp_map, visited, depth + 1)
            }),
            (_, Ty::Union(sms)) => sms.iter().any(|&sm| {
                self.is_dst_assignable_to_mapped_src(dst, sm, tp_map, visited, depth + 1)
            }),
            (Ty::Tuple(dts), Ty::Tuple(sts)) if dts.len() == sts.len() => {
                dts.iter().zip(sts.iter()).all(|(&d, &s)| {
                    self.is_dst_assignable_to_mapped_src(d, s, tp_map, visited, depth + 1)
                })
            }
            (Ty::Array(de), Ty::Array(se))
            | (Ty::Promise(de), Ty::Promise(se))
            | (Ty::Set(de), Ty::Set(se)) => {
                self.is_dst_assignable_to_mapped_src(*de, *se, tp_map, visited, depth + 1)
            }
            (Ty::Map(dk, dv), Ty::Map(sk, sv)) => {
                self.is_dst_assignable_to_mapped_src(*dk, *sk, tp_map, visited, depth + 1)
                    && self.is_dst_assignable_to_mapped_src(*dv, *sv, tp_map, visited, depth + 1)
            }
            (Ty::Object(do_), Ty::Object(so)) if do_.nominal.is_none() && so.nominal.is_none() => {
                for sp in &so.properties {
                    let Some(dp) = do_.properties.iter().find(|p| p.name == sp.name) else {
                        if sp.optional {
                            continue;
                        }
                        return false;
                    };
                    if !self.is_dst_assignable_to_mapped_src(
                        dp.ty,
                        sp.ty,
                        tp_map,
                        visited,
                        depth + 1,
                    ) {
                        return false;
                    }
                }
                true
            }
            (Ty::Callable(dc), Ty::Callable(sc))
                if !dc.call_sigs.is_empty() && !sc.call_sigs.is_empty() =>
            {
                let ds = &dc.call_sigs[0];
                let ss = &sc.call_sigs[0];
                let params_ok = ss.params.iter().enumerate().all(|(i, sp)| {
                    if let Some(dp) = ds.params.get(i) {
                        self.is_assignable_with_tp_map(sp.ty, dp.ty, tp_map, visited, depth + 1)
                    } else if let Some(dr) = ds.rest_param {
                        self.is_assignable_with_tp_map(sp.ty, dr, tp_map, visited, depth + 1)
                    } else {
                        sp.optional
                    }
                });
                let ret_ok = matches!(self.get(ss.ret), Ty::Void)
                    || self.is_dst_assignable_to_mapped_src(
                        ds.ret,
                        ss.ret,
                        tp_map,
                        visited,
                        depth + 1,
                    );
                params_ok && ret_ok
            }
            _ => self.is_assignable_inner(dst, src_pat, visited, depth + 1),
        }
    }

    fn is_assignable_with_tp_map(
        &self,
        src: TypeId,
        dst: TypeId,
        tp_map: &rustc_hash::FxHashMap<u8, TypeId>,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        if depth > 16 {
            return true;
        }
        if matches!(self.get(dst), Ty::Any | Ty::Unknown | Ty::Dynamic(_)) {
            return true;
        }
        match (self.get(src), self.get(dst)) {
            (Ty::TypeParam(idx), _) => {
                if let Some(&mapped) = tp_map.get(idx) {
                    self.is_assignable_inner(mapped, dst, visited, depth + 1)
                } else {
                    self.is_assignable_inner(src, dst, visited, depth + 1)
                }
            }
            (Ty::Union(sms), _) => sms
                .iter()
                .all(|&sm| self.is_assignable_with_tp_map(sm, dst, tp_map, visited, depth + 1)),
            (_, Ty::Union(dms)) => dms
                .iter()
                .any(|&dm| self.is_assignable_with_tp_map(src, dm, tp_map, visited, depth + 1)),
            (Ty::Object(so), Ty::Object(do_)) if so.nominal.is_none() && do_.nominal.is_none() => {
                for dp in &do_.properties {
                    let Some(sp) = so.properties.iter().find(|p| p.name == dp.name) else {
                        if dp.optional {
                            continue;
                        }
                        return false;
                    };
                    if !self.is_assignable_with_tp_map(sp.ty, dp.ty, tp_map, visited, depth + 1) {
                        return false;
                    }
                }
                true
            }
            (Ty::Tuple(sts), Ty::Tuple(dts)) if sts.len() == dts.len() => sts
                .iter()
                .zip(dts.iter())
                .all(|(&s, &d)| self.is_assignable_with_tp_map(s, d, tp_map, visited, depth + 1)),
            (Ty::Array(se), Ty::Array(de))
            | (Ty::Promise(se), Ty::Promise(de))
            | (Ty::Set(se), Ty::Set(de)) => {
                self.is_assignable_with_tp_map(*se, *de, tp_map, visited, depth + 1)
            }
            (Ty::Map(sk, sv), Ty::Map(dk, dv)) => {
                self.is_assignable_with_tp_map(*sk, *dk, tp_map, visited, depth + 1)
                    && self.is_assignable_with_tp_map(*sv, *dv, tp_map, visited, depth + 1)
            }
            (Ty::Callable(sc), Ty::Callable(dc))
                if !sc.call_sigs.is_empty() && !dc.call_sigs.is_empty() =>
            {
                let ss = &sc.call_sigs[0];
                let ds = &dc.call_sigs[0];
                let params_ok = ss.params.iter().enumerate().all(|(i, sp)| {
                    if let Some(dp) = ds.params.get(i) {
                        self.is_dst_assignable_to_mapped_src(
                            dp.ty,
                            sp.ty,
                            tp_map,
                            visited,
                            depth + 1,
                        )
                    } else if let Some(dr) = ds.rest_param {
                        self.is_dst_assignable_to_mapped_src(dr, sp.ty, tp_map, visited, depth + 1)
                    } else {
                        sp.optional
                    }
                });
                let ret_ok = matches!(self.get(ds.ret), Ty::Void)
                    || self.is_assignable_with_tp_map(ss.ret, ds.ret, tp_map, visited, depth + 1);
                params_ok && ret_ok
            }
            _ => self.is_assignable_inner(src, dst, visited, depth + 1),
        }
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
