use super::{Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn meet(&mut self, a: TypeId, b: TypeId) -> TypeId {
        let mut memo = rustc_hash::FxHashMap::default();
        self.meet_inner(a, b, 0, &mut memo)
    }

    fn meet_inner(
        &mut self,
        a: TypeId,
        b: TypeId,
        depth: usize,
        memo: &mut rustc_hash::FxHashMap<(TypeId, TypeId), TypeId>,
    ) -> TypeId {
        if a == b {
            return a;
        }
        if depth > 8 {
            return Self::NEVER;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&cached) = memo.get(&key) {
            return cached;
        }
        let res = self.meet_step(a, b, depth, memo);
        memo.insert(key, res);
        res
    }

    fn meet_step(
        &mut self,
        a: TypeId,
        b: TypeId,
        depth: usize,
        memo: &mut rustc_hash::FxHashMap<(TypeId, TypeId), TypeId>,
    ) -> TypeId {
        let ta = self.get(a).clone();
        let tb = self.get(b).clone();

        if matches!(ta, Ty::Never) || matches!(tb, Ty::Never) {
            return Self::NEVER;
        }
        if matches!(ta, Ty::Error) || matches!(tb, Ty::Error) {
            return Self::ERROR;
        }
        if matches!(ta, Ty::Unknown) {
            return b;
        }
        if matches!(tb, Ty::Unknown) {
            return a;
        }

        if matches!(ta, Ty::Any | Ty::Dynamic(_)) {
            if let Ty::Array(elem) = tb
                && elem == Self::UNKNOWN
            {
                return self.array(a);
            }
            if matches!(tb, Ty::Any | Ty::Dynamic(_)) {
                return a.min(b);
            }
            return b;
        }
        if matches!(tb, Ty::Any | Ty::Dynamic(_)) {
            if let Ty::Array(elem) = ta
                && elem == Self::UNKNOWN
            {
                return self.array(b);
            }
            return a;
        }

        if let Ty::Union(ms) = ta {
            let parts: Vec<TypeId> = ms
                .into_iter()
                .map(|m| self.meet_inner(m, b, depth + 1, memo))
                .collect();
            return self.union(parts);
        }
        if let Ty::Union(ms) = tb {
            let parts: Vec<TypeId> = ms
                .into_iter()
                .map(|m| self.meet_inner(a, m, depth + 1, memo))
                .collect();
            return self.union(parts);
        }

        if let (Some(da), Some(db)) = (self.as_num_domain(a), self.as_num_domain(b)) {
            let d = da.intersect(&db);
            if d.is_bottom() {
                return Self::NEVER;
            }
            if let Some(bits) = d.exact_singleton_f64() {
                return self.number_lit(bits);
            }
            return self.refined_number(d);
        }
        if let (Some(da), Some(db)) = (self.as_str_domain(a), self.as_str_domain(b)) {
            let d = da.intersect(&db);
            if d.is_bottom() {
                return Self::NEVER;
            }
            if let Some(s) = d.singleton_str() {
                let owned: Box<str> = s.into();
                return self.string_lit(owned);
            }
            return self.refined_string(d);
        }
        if let (Some(da), Some(db)) = (self.as_bigint_domain(a), self.as_bigint_domain(b)) {
            let d = da.intersect(&db);
            if d.is_bottom() {
                return Self::NEVER;
            }
            return self.refined_bigint(d);
        }

        if let (Ty::TypeParam(i), Ty::TypeParam(j)) = (ta.clone(), tb.clone())
            && i != j
        {
            match (self.type_param_bound(i), self.type_param_bound(j)) {
                (Some(bi), Some(bj)) => return self.meet_inner(bi, bj, depth + 1, memo),
                _ => return Self::NEVER,
            }
        }
        if let Ty::TypeParam(idx) = ta {
            if let Some(bound) = self.type_param_bound(idx) {
                if self.is_disjoint(bound, b) {
                    return Self::NEVER;
                }
                if self.is_assignable(bound, b) || self.is_gradual(b) {
                    return a;
                }
                return Self::NEVER;
            }
            if self.is_gradual(b) {
                return a;
            }
            return Self::NEVER;
        }
        if let Ty::TypeParam(idx) = tb {
            if let Some(bound) = self.type_param_bound(idx) {
                if self.is_disjoint(a, bound) {
                    return Self::NEVER;
                }
                if self.is_assignable(bound, a) || self.is_gradual(a) {
                    return b;
                }
                return Self::NEVER;
            }
            if self.is_gradual(a) {
                return b;
            }
            return Self::NEVER;
        }

        if let (Ty::Object(oa), Ty::Object(ob)) = (&ta, &tb) {
            let a_empty_open = oa.open
                && oa.nominal.is_none()
                && oa.properties.is_empty()
                && oa.string_index.is_none()
                && oa.number_index.is_none();
            let b_empty_open = ob.open
                && ob.nominal.is_none()
                && ob.properties.is_empty()
                && ob.string_index.is_none()
                && ob.number_index.is_none();
            if a_empty_open {
                return b;
            }
            if b_empty_open {
                return a;
            }
        }

        if self.is_assignable(a, b) {
            return a;
        }
        if self.is_assignable(b, a) {
            return b;
        }
        if self.is_disjoint(a, b) {
            return Self::NEVER;
        }

        if let (Ty::Object(oa), Ty::Object(ob)) = (&ta, &tb) {
            let oa = oa.clone();
            let ob = ob.clone();
            let a_empty_open = oa.open
                && oa.nominal.is_none()
                && oa.properties.is_empty()
                && oa.string_index.is_none();
            let b_empty_open = ob.open
                && ob.nominal.is_none()
                && ob.properties.is_empty()
                && ob.string_index.is_none();
            if a_empty_open {
                return b;
            }
            if b_empty_open {
                return a;
            }
            let mut props = oa.properties;
            for pb in ob.properties {
                if let Some(pa) = props.iter_mut().find(|p| p.name == pb.name) {
                    pa.ty = self.meet_inner(pa.ty, pb.ty, depth + 1, memo);
                    pa.optional = pa.optional && pb.optional;
                } else {
                    props.push(pb);
                }
            }
            props.sort_by(|a, b| a.name.cmp(&b.name));
            let string_index = match (oa.string_index, ob.string_index) {
                (Some(sa), Some(sb)) => Some(self.meet_inner(sa, sb, depth + 1, memo)),
                (Some(s), None) | (None, Some(s)) => Some(s),
                (None, None) => None,
            };
            let number_index = match (oa.number_index, ob.number_index) {
                (Some(na), Some(nb)) => Some(self.meet_inner(na, nb, depth + 1, memo)),
                (Some(n), None) | (None, Some(n)) => Some(n),
                (None, None) => None,
            };
            let nominal = match (oa.nominal, ob.nominal) {
                (Some(na), Some(nb)) if na == nb => Some(na),
                (Some(na), Some(nb)) if self.is_nominal_subtype(na, nb) => Some(na),
                (Some(na), Some(nb)) if self.is_nominal_subtype(nb, na) => Some(nb),
                (Some(_), Some(_)) => return Self::NEVER,
                (Some(n), None) | (None, Some(n)) => Some(n),
                (None, None) => None,
            };
            let open = oa.open && ob.open;
            return self.object_with_init(
                props,
                string_index,
                number_index,
                nominal,
                Vec::new(),
                open,
            );
        }

        if let (Ty::Callable(ca), Ty::Callable(cb)) = (ta, tb)
            && ca.call_sigs.len() == 1
            && cb.call_sigs.len() == 1
            && ca.ctor_sigs.is_empty()
            && cb.ctor_sigs.is_empty()
        {
            let sa = &ca.call_sigs[0];
            let sb = &cb.call_sigs[0];
            let max_len = sa.params.len().max(sb.params.len());
            let mut params = Vec::with_capacity(max_len);
            for i in 0..max_len {
                match (sa.params.get(i), sb.params.get(i)) {
                    (Some(pa), Some(pb)) => {
                        let ty = self.union([pa.ty, pb.ty]);
                        params.push(crate::ty::ParamTy {
                            name: pa.name.clone(),
                            ty,
                            optional: pa.optional && pb.optional,
                        });
                    }
                    (Some(pa), None) => {
                        let ty = if let Some(rb) = sb.rest_param {
                            self.union([pa.ty, rb])
                        } else {
                            pa.ty
                        };
                        params.push(crate::ty::ParamTy {
                            name: pa.name.clone(),
                            ty,
                            optional: pa.optional,
                        });
                    }
                    (None, Some(pb)) => {
                        let ty = if let Some(ra) = sa.rest_param {
                            self.union([ra, pb.ty])
                        } else {
                            pb.ty
                        };
                        params.push(crate::ty::ParamTy {
                            name: pb.name.clone(),
                            ty,
                            optional: pb.optional,
                        });
                    }
                    (None, None) => break,
                }
            }
            let rest_param = match (sa.rest_param, sb.rest_param) {
                (Some(ra), Some(rb)) => Some(self.union([ra, rb])),
                (Some(r), None) | (None, Some(r)) => Some(r),
                (None, None) => None,
            };
            let ret = self.meet_inner(sa.ret, sb.ret, depth + 1, memo);
            let mut sig = crate::ty::FnSig::simple(params, rest_param, ret);
            sig.arity = crate::ty::ArityMode::PlainJs;
            return self.function(sig);
        }

        Self::NEVER
    }
}
