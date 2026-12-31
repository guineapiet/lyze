use crate::domain::NanState;

use super::{Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn meet(&mut self, a: TypeId, b: TypeId) -> TypeId {
        self.meet_inner(a, b, 0)
    }

    fn meet_inner(&mut self, a: TypeId, b: TypeId, depth: usize) -> TypeId {
        if a == b {
            return a;
        }
        if depth > 16 {
            return b;
        }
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
                return a;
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
                .map(|m| self.meet_inner(m, b, depth + 1))
                .collect();
            return self.union(parts);
        }
        if let Ty::Union(ms) = tb {
            let parts: Vec<TypeId> = ms
                .into_iter()
                .map(|m| self.meet_inner(a, m, depth + 1))
                .collect();
            return self.union(parts);
        }

        if let (Some(da), Some(db)) = (self.as_num_domain(a), self.as_num_domain(b)) {
            let d = da.intersect(&db);
            if d.is_bottom() {
                return Self::NEVER;
            }
            if let Some(bits) = d.singleton_f64()
                && d.nan == NanState::Absent
            {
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

        if let Ty::TypeParam(idx) = ta {
            if let Some(bound) = self.type_param_bound(idx) {
                if self.is_disjoint(bound, b) {
                    return Self::NEVER;
                }
                if self.is_assignable(bound, b) {
                    return a;
                }
                return self.meet_inner(bound, b, depth + 1);
            }
            if !self.is_gradual(b) {
                return b;
            }
            return a;
        }
        if let Ty::TypeParam(idx) = tb {
            if let Some(bound) = self.type_param_bound(idx) {
                if self.is_disjoint(a, bound) {
                    return Self::NEVER;
                }
                if self.is_assignable(bound, a) {
                    return b;
                }
                return self.meet_inner(a, bound, depth + 1);
            }
            if !self.is_gradual(a) {
                return a;
            }
            return b;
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

        if let (Ty::Object(oa), Ty::Object(ob)) = (ta, tb) {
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
                    pa.ty = self.meet_inner(pa.ty, pb.ty, depth + 1);
                    pa.optional = pa.optional && pb.optional;
                } else {
                    props.push(pb);
                }
            }
            let string_index = match (oa.string_index, ob.string_index) {
                (Some(sa), Some(sb)) => Some(self.meet_inner(sa, sb, depth + 1)),
                (Some(s), None) | (None, Some(s)) => Some(s),
                (None, None) => None,
            };
            let number_index = match (oa.number_index, ob.number_index) {
                (Some(na), Some(nb)) => Some(self.meet_inner(na, nb, depth + 1)),
                (Some(n), None) | (None, Some(n)) => Some(n),
                (None, None) => None,
            };
            let nominal = oa.nominal.or(ob.nominal);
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

        b
    }
}
