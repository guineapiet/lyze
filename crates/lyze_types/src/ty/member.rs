use super::{NominalId, Ty, TypeId, TypeStore};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemberResolution {
    pub value_ty: Option<TypeId>,
    pub missing_on_nullish: bool,
    pub missing_on_closed: bool,
    pub missing_on_open: bool,
}

impl TypeStore {
    pub fn resolve_member(&mut self, ty: TypeId, prop_name: &str) -> MemberResolution {
        self.resolve_member_inner(ty, prop_name, 0)
    }

    fn resolve_member_inner(
        &mut self,
        ty: TypeId,
        prop_name: &str,
        depth: usize,
    ) -> MemberResolution {
        if depth > 16 {
            return MemberResolution {
                missing_on_open: true,
                ..Default::default()
            };
        }
        let unwrapped = self.unwrap_recursive_alias(ty);
        if unwrapped != ty {
            return self.resolve_member_inner(unwrapped, prop_name, depth + 1);
        }
        match self.get(ty).clone() {
            Ty::Never => MemberResolution::default(),
            Ty::Null | Ty::Undefined | Ty::Void => MemberResolution {
                missing_on_nullish: true,
                ..Default::default()
            },
            Ty::Unknown => MemberResolution {
                missing_on_closed: true,
                ..Default::default()
            },
            Ty::Any | Ty::Dynamic(_) | Ty::Error => MemberResolution {
                value_ty: Some(ty),
                ..Default::default()
            },
            Ty::TypeParam(idx) => {
                if let Some(bound) = self.type_param_bound(idx) {
                    return self.resolve_member_inner(bound, prop_name, depth + 1);
                }
                MemberResolution {
                    missing_on_open: true,
                    ..Default::default()
                }
            }
            Ty::Union(members) => {
                let mut found = Vec::new();
                let mut res = MemberResolution::default();
                for m in members {
                    let sub = self.resolve_member_inner(m, prop_name, depth + 1);
                    res.missing_on_nullish |= sub.missing_on_nullish;
                    res.missing_on_closed |= sub.missing_on_closed;
                    res.missing_on_open |= sub.missing_on_open;
                    if let Some(t) = sub.value_ty {
                        found.push(t);
                    }
                }
                if !found.is_empty() {
                    if res.missing_on_open && !found.contains(&Self::DYNAMIC_OPEN_PROP) {
                        found.push(Self::DYNAMIC_OPEN_PROP);
                    }
                    res.value_ty = Some(self.union(found));
                }
                res
            }
            Ty::Object(obj) => {
                if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop_name) {
                    if matches!(p.ty, Self::UNKNOWN | Self::DYNAMIC_UNRESOLVED)
                        && let Some(nom) = obj.nominal
                        && let Some(canon_ty) = self.hydrate_nominal(nom)
                        && let Ty::Object(canon_obj) = self.get(canon_ty)
                        && let Some(cp) =
                            canon_obj.properties.iter().find(|p| &*p.name == prop_name)
                        && !matches!(cp.ty, Self::UNKNOWN | Self::DYNAMIC_UNRESOLVED)
                    {
                        return MemberResolution {
                            value_ty: Some(cp.ty),
                            ..Default::default()
                        };
                    }
                    return MemberResolution {
                        value_ty: Some(p.ty),
                        ..Default::default()
                    };
                }
                if let Some(nom) = obj.nominal {
                    if self.is_lazy_namespace(nom) {
                        if let Some(v) = self.lookup_lazy_namespace_prop(nom, prop_name) {
                            return MemberResolution {
                                value_ty: Some(v),
                                ..Default::default()
                            };
                        }
                    } else if let Some(v) = self.resolve_nominal_chain_member(nom, prop_name) {
                        return MemberResolution {
                            value_ty: Some(v),
                            ..Default::default()
                        };
                    }
                }
                if let Some(v) = crate::builtins::lookup_member_on_type(self, ty, prop_name) {
                    return MemberResolution {
                        value_ty: Some(v),
                        ..Default::default()
                    };
                }
                if let Some(idx_ty) = obj.string_index {
                    return MemberResolution {
                        value_ty: Some(idx_ty),
                        ..Default::default()
                    };
                }
                if prop_name.parse::<usize>().is_ok()
                    && let Some(num_ty) = obj.number_index
                {
                    return MemberResolution {
                        value_ty: Some(num_ty),
                        ..Default::default()
                    };
                }
                if obj.open {
                    MemberResolution {
                        missing_on_open: true,
                        ..Default::default()
                    }
                } else {
                    MemberResolution {
                        missing_on_closed: true,
                        ..Default::default()
                    }
                }
            }
            _ => match crate::builtins::lookup_member_on_type(self, ty, prop_name) {
                Some(v) => MemberResolution {
                    value_ty: Some(v),
                    ..Default::default()
                },
                None => MemberResolution {
                    missing_on_closed: true,
                    ..Default::default()
                },
            },
        }
    }

    pub(crate) fn resolve_nominal_chain_member(
        &mut self,
        start: NominalId,
        prop_name: &str,
    ) -> Option<TypeId> {
        let mut cur = Some(start);
        let mut accumulated_subst: Option<Vec<Option<TypeId>>> = None;
        let mut steps = 0usize;
        while let Some(nom) = cur {
            if let Some(canon_ty) = self.hydrate_nominal(nom)
                && let Ty::Object(canon_obj) = self.get(canon_ty).clone()
                && let Some(p) = canon_obj.properties.iter().find(|p| &*p.name == prop_name)
            {
                let ty = if let Some(ref subst) = accumulated_subst {
                    self.substitute_type_params(p.ty, subst)
                } else {
                    p.ty
                };
                return Some(ty);
            }
            if self.is_stdlib_nominal(nom) {
                let nom_name = self.nominal_name(nom).to_owned();
                if let Some(mty) =
                    crate::stdlib_bridge::materialize_stdlib_member(self, &nom_name, prop_name)
                {
                    let ty = crate::builtins::exceptions::apply_member_effects(
                        self, &nom_name, prop_name, mty,
                    );
                    return Some(if let Some(ref subst) = accumulated_subst {
                        self.substitute_type_params(ty, subst)
                    } else {
                        ty
                    });
                }
            }
            if let Some(args) = self.nominal_super_type_args(nom) {
                accumulated_subst = Some(args.to_vec());
            }
            cur = self.nominal_parent(nom);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        None
    }

    pub fn peek_member(&self, ty: TypeId, prop_name: &str) -> Option<TypeId> {
        self.peek_member_inner(ty, prop_name, 0)
    }

    fn peek_member_inner(&self, ty: TypeId, prop_name: &str, depth: usize) -> Option<TypeId> {
        if depth > 16 {
            return None;
        }
        let unwrapped = self.unwrap_recursive_alias(ty);
        if unwrapped != ty {
            return self.peek_member_inner(unwrapped, prop_name, depth + 1);
        }
        match self.get(ty) {
            Ty::Any | Ty::Dynamic(_) | Ty::Error => Some(ty),
            Ty::TypeParam(idx) => {
                let bound = self.type_param_bound(*idx)?;
                self.peek_member_inner(bound, prop_name, depth + 1)
            }
            Ty::Union(members) => {
                let mut first = None;
                for &m in members {
                    let t = self.peek_member_inner(m, prop_name, depth + 1)?;
                    if first.is_none() {
                        first = Some(t);
                    }
                }
                first
            }
            Ty::Object(obj) => {
                if let Some(p) = obj.properties.iter().find(|p| &*p.name == prop_name) {
                    return Some(p.ty);
                }
                if let Some(nom) = obj.nominal
                    && let Some(t) = self.peek_nominal_member(nom, prop_name)
                {
                    return Some(t);
                }
                if let Some(idx_ty) = obj.string_index {
                    return Some(idx_ty);
                }
                if prop_name.parse::<usize>().is_ok()
                    && let Some(num_ty) = obj.number_index
                {
                    return Some(num_ty);
                }
                None
            }
            Ty::Callable(c) => {
                if let Some(p) = c.static_props.iter().find(|p| &*p.name == prop_name) {
                    return Some(p.ty);
                }
                if prop_name == "prototype" {
                    return c.prototype_ty;
                }
                match prop_name {
                    "name" => Some(Self::STRING),
                    _ => {
                        if let Some(nom) = c.nominal
                            && self.is_stdlib_nominal(nom)
                            && lyze_stdlib::StdlibRegistry::global()
                                .lookup_member(self.nominal_name(nom), prop_name)
                                .is_some()
                        {
                            return Some(Self::DYNAMIC_UNRESOLVED);
                        }
                        None
                    }
                }
            }
            Ty::Tuple(items) => {
                if let Ok(idx) = prop_name.parse::<usize>() {
                    return items.get(idx).copied();
                }
                None
            }
            Ty::Array(_) | Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_)
                if prop_name == "length" =>
            {
                Some(Self::NUMBER)
            }
            _ => None,
        }
    }

    pub(crate) fn peek_nominal_member(&self, start: NominalId, prop_name: &str) -> Option<TypeId> {
        let mut cur = Some(start);
        let mut steps = 0usize;
        while let Some(nom) = cur {
            if let Some(inst) = self.nominal_instance_ty(nom)
                && let Ty::Object(obj) = self.get(inst)
                && let Some(p) = obj.properties.iter().find(|p| &*p.name == prop_name)
            {
                return Some(p.ty);
            }
            if let Some(pending) = self.pending_nominals.get(&nom)
                && pending.properties.iter().any(|p| &*p.name == prop_name)
            {
                return Some(Self::DYNAMIC_UNRESOLVED);
            }
            if self.is_stdlib_nominal(nom)
                && lyze_stdlib::StdlibRegistry::global()
                    .lookup_member(self.nominal_name(nom), prop_name)
                    .is_some()
            {
                return Some(Self::DYNAMIC_UNRESOLVED);
            }
            cur = self.nominal_parent(nom);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        None
    }

    pub(crate) fn peek_nominal_has_member(&self, start: NominalId, prop_name: &str) -> bool {
        self.peek_nominal_member(start, prop_name).is_some()
    }
}
