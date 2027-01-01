use crate::ty::{NominalId, NominalKey, NominalOrigin, Ty, TypeStore};

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct NominalContractMeta {
    pub abstract_methods: Vec<Box<str>>,
    pub explicit_void_methods: Vec<Box<str>>,
}

impl TypeStore {
    pub fn new_nominal_with_key(
        &mut self,
        key: NominalKey,
        parent: Option<NominalId>,
    ) -> NominalId {
        if let Some(&existing) = self.nominal_by_key.get(&key) {
            if self.nominal_parents[existing.0 as usize].is_none() && parent.is_some() {
                self.set_nominal_parent(existing, parent);
            }
            return existing;
        }
        let id = NominalId(self.nominal_keys.len() as u32);
        self.nominal_by_key.insert(key.clone(), id);
        self.nominal_keys.push(key);
        self.nominal_parents.push(parent);
        self.nominal_instance_tys.push(None);
        id
    }

    pub fn new_stdlib_nominal(
        &mut self,
        name: impl Into<Box<str>>,
        parent: Option<NominalId>,
    ) -> NominalId {
        self.new_nominal_with_key(
            NominalKey {
                origin: NominalOrigin::Stdlib,
                name: name.into(),
            },
            parent,
        )
    }

    pub fn new_module_nominal(
        &mut self,
        file_hash: u64,
        def_idx: u32,
        name: impl Into<Box<str>>,
        parent: Option<NominalId>,
    ) -> NominalId {
        self.new_nominal_with_key(
            NominalKey {
                origin: NominalOrigin::Module { file_hash, def_idx },
                name: name.into(),
            },
            parent,
        )
    }

    pub fn nominal_by_key(&self, key: &NominalKey) -> Option<NominalId> {
        self.nominal_by_key.get(key).copied()
    }

    pub fn stdlib_nominal_by_name(&self, name: &str) -> Option<NominalId> {
        let key = NominalKey {
            origin: NominalOrigin::Stdlib,
            name: Box::from(name),
        };
        self.nominal_by_key.get(&key).copied()
    }

    pub fn next_module_nominal_idx(&self) -> u32 {
        self.nominal_keys.len() as u32
    }

    pub fn module_nominal_id_by_name(&self, name: &str) -> Option<NominalId> {
        self.nominal_keys
            .iter()
            .enumerate()
            .rev()
            .find(|(_, key)| {
                matches!(key.origin, NominalOrigin::Module { def_idx, .. } if def_idx < 0x8000_0000)
                    && key.name.as_ref() == name
            })
            .map(|(idx, _)| NominalId(idx as u32))
    }

    pub fn module_nominal_instance_by_name(&self, name: &str) -> Option<crate::ty::TypeId> {
        self.nominal_keys
            .iter()
            .enumerate()
            .rev()
            .find(|(_, key)| {
                matches!(key.origin, NominalOrigin::Module { def_idx, .. } if def_idx < 0x8000_0000)
                    && key.name.as_ref() == name
            })
            .and_then(|(idx, _)| self.nominal_instance_tys[idx])
    }

    pub fn nominal_key(&self, id: NominalId) -> &NominalKey {
        &self.nominal_keys[id.0 as usize]
    }

    pub fn nominal_name(&self, id: NominalId) -> &str {
        &self.nominal_keys[id.0 as usize].name
    }

    pub fn is_stdlib_nominal(&self, id: NominalId) -> bool {
        matches!(
            self.nominal_keys[id.0 as usize].origin,
            NominalOrigin::Stdlib
        )
    }

    pub fn is_specialized_nominal(&self, id: NominalId) -> bool {
        matches!(
            self.nominal_keys[id.0 as usize].origin,
            NominalOrigin::Module { def_idx, .. } if def_idx >= 0x8000_0000
        )
    }

    pub fn nominal_parent(&self, id: NominalId) -> Option<NominalId> {
        self.nominal_parents[id.0 as usize]
    }

    pub fn set_nominal_parent(&mut self, id: NominalId, parent: Option<NominalId>) {
        if let Some(p) = parent
            && p == id
        {
            return;
        }
        self.nominal_parents[id.0 as usize] = parent;
    }

    pub fn find_prop_owner(&self, start: NominalId, prop: &str) -> Option<NominalId> {
        let mut cur = Some(start);
        let mut owner = None;
        let mut steps = 0usize;
        while let Some(id) = cur {
            if let Some(inst) = self.nominal_instance_tys[id.0 as usize]
                && let Ty::Object(obj) = self.get(inst)
                && obj.properties.iter().any(|p| &*p.name == prop)
            {
                owner = Some(id);
            }
            cur = self.nominal_parents[id.0 as usize];
            steps += 1;
            if steps > self.nominal_parents.len() {
                break;
            }
        }
        owner
    }

    pub fn set_nominal_instance_ty(&mut self, id: NominalId, ty: crate::ty::TypeId) {
        self.nominal_instance_tys[id.0 as usize] = Some(ty);
    }

    pub fn nominal_instance_ty(&self, id: NominalId) -> Option<crate::ty::TypeId> {
        self.nominal_instance_tys[id.0 as usize]
    }

    pub fn unwrap_recursive_alias(&self, ty: crate::ty::TypeId) -> crate::ty::TypeId {
        if let crate::ty::Ty::Object(o) = self.get(ty)
            && o.properties.is_empty()
            && o.string_index.is_none()
            && o.number_index.is_none()
            && let Some(nom) = o.nominal
            && !self.is_stdlib_nominal(nom)
            && !self.is_nominal_strict_closed(nom)
            && let Some(inst) = self.nominal_instance_ty(nom)
            && inst != ty
        {
            return match self.get(inst) {
                crate::ty::Ty::Union(_) => inst,
                crate::ty::Ty::Object(io)
                    if !io.properties.is_empty()
                        || io.string_index.is_some()
                        || io.number_index.is_some() =>
                {
                    inst
                }
                _ => ty,
            };
        }
        ty
    }

    pub fn set_type_param_bound(&mut self, idx: u8, bound: crate::ty::TypeId) {
        self.type_param_bounds.insert(idx, bound);
    }

    pub fn type_param_bound(&self, idx: u8) -> Option<crate::ty::TypeId> {
        self.type_param_bounds.get(&idx).copied()
    }

    pub fn remove_type_param_bound(&mut self, idx: u8) {
        self.type_param_bounds.remove(&idx);
    }

    pub fn type_param_bounds_snapshot(&self) -> Vec<(u8, crate::ty::TypeId)> {
        self.type_param_bounds
            .iter()
            .map(|(&k, &v)| (k, v))
            .collect()
    }

    pub fn set_nominal_super_type_args(
        &mut self,
        id: NominalId,
        args: Vec<Option<crate::ty::TypeId>>,
    ) {
        if args.is_empty() {
            self.nominal_super_type_args.remove(&id);
        } else {
            self.nominal_super_type_args.insert(id, args);
        }
    }

    pub fn nominal_super_type_args(&self, id: NominalId) -> Option<&[Option<crate::ty::TypeId>]> {
        self.nominal_super_type_args.get(&id).map(|v| v.as_slice())
    }

    pub fn set_nominal_param_truthy_non_null_fields(
        &mut self,
        id: NominalId,
        fields: Vec<(u8, Box<str>)>,
    ) {
        if fields.is_empty() {
            self.nominal_param_truthy_non_null_fields.remove(&id);
        } else {
            self.nominal_param_truthy_non_null_fields.insert(id, fields);
        }
    }

    pub fn nominal_param_truthy_non_null_fields(&self, id: NominalId) -> Option<&[(u8, Box<str>)]> {
        self.nominal_param_truthy_non_null_fields
            .get(&id)
            .map(|v| v.as_slice())
    }

    pub fn set_nominal_ctor_param_fields(&mut self, id: NominalId, fields: Vec<(Box<str>, usize)>) {
        if fields.is_empty() {
            self.nominal_ctor_param_fields.remove(&id);
        } else {
            self.nominal_ctor_param_fields.insert(id, fields);
        }
    }

    pub fn nominal_ctor_param_fields(&self, id: NominalId) -> Option<&[(Box<str>, usize)]> {
        self.nominal_ctor_param_fields
            .get(&id)
            .map(|v| v.as_slice())
    }

    pub fn mark_nullable_lifecycle_field(&mut self, id: NominalId, name: Box<str>) {
        self.nullable_lifecycle_fields.insert((id, name));
    }

    pub fn is_nullable_lifecycle_field(&self, id: NominalId, name: &str) -> bool {
        let mut cur = Some(id);
        let mut steps = 0usize;
        while let Some(nid) = cur {
            if self
                .nullable_lifecycle_fields
                .contains(&(nid, Box::from(name)))
            {
                return true;
            }
            cur = self.nominal_parent(nid);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        false
    }

    pub fn set_strict_mode(&mut self, strict: bool) {
        self.strict_mode = strict;
    }

    pub fn is_strict_mode(&self) -> bool {
        self.strict_mode
    }

    pub fn mark_nominal_strict_closed(&mut self, id: NominalId) {
        self.strict_closed_nominals.insert(id);
    }

    pub fn is_nominal_strict_closed(&self, id: NominalId) -> bool {
        self.strict_closed_nominals.contains(&id)
    }

    pub fn hydrate_nominal_object(&mut self, ty: crate::ty::TypeId) -> crate::ty::TypeId {
        if let Ty::Object(o) = self.get(ty)
            && o.properties.is_empty()
            && let Some(nom) = o.nominal
            && let Some(inst) = self.hydrate_nominal(nom)
        {
            return inst;
        }
        ty
    }

    pub fn hydrate_nominal(&mut self, id: NominalId) -> Option<crate::ty::TypeId> {
        if let Some(def) = self.pending_nominals.remove(&id) {
            if let Some(alias_ty) = def.alias_ty.as_deref() {
                let inst_ty = super::import::import_ty(self, alias_ty);
                if def.strict_closed {
                    self.strict_closed_nominals.insert(id);
                }
                self.set_nominal_instance_ty(id, inst_ty);
                return Some(inst_ty);
            }
            let properties: Vec<crate::ty::PropTy> = def
                .properties
                .iter()
                .map(|p| crate::ty::PropTy {
                    name: p.name.clone(),
                    ty: super::import::import_ty(self, &p.ty),
                    optional: p.optional,
                    readonly: p.readonly,
                    visibility: p.visibility,
                })
                .collect();
            let string_index = def
                .string_index
                .as_deref()
                .map(|i| super::import::import_ty(self, i));
            let number_index = def
                .number_index
                .as_deref()
                .map(|i| super::import::import_ty(self, i));
            let init_fields = def
                .init_fields
                .iter()
                .map(|(k, v)| (k.clone(), super::import::import_ty(self, v)))
                .collect();
            let is_open = def.open && !(self.strict_mode && def.strict_closed);
            let inst_ty = self.object_with_init(
                properties,
                string_index,
                number_index,
                Some(id),
                init_fields,
                is_open,
            );
            if def.strict_closed {
                self.strict_closed_nominals.insert(id);
            }
            self.set_nominal_instance_ty(id, inst_ty);
            if !def.param_truthy_non_null_fields.is_empty() {
                self.set_nominal_param_truthy_non_null_fields(
                    id,
                    def.param_truthy_non_null_fields.clone(),
                );
            }
            return Some(inst_ty);
        }
        self.nominal_instance_tys[id.0 as usize]
    }

    pub fn is_nominal_pending(&self, id: NominalId) -> bool {
        self.pending_nominals.contains_key(&id)
    }

    pub fn take_pending_nominal(
        &self,
        id: NominalId,
    ) -> Option<&std::sync::Arc<super::export::ExportedNominalDef>> {
        self.pending_nominals.get(&id)
    }

    pub fn is_nominal_subtype(&self, sub: NominalId, sup: NominalId) -> bool {
        let mut cur = Some(sub);
        let mut steps = 0usize;
        while let Some(id) = cur {
            if id == sup {
                return true;
            }
            cur = self.nominal_parents[id.0 as usize];
            steps += 1;
            if steps > self.nominal_parents.len() {
                break;
            }
        }
        false
    }

    pub fn new_lazy_namespace(&mut self, exports: super::export::ExportedNamespace) -> NominalId {
        let ns_id = self.next_namespace_id;
        self.next_namespace_id = self.next_namespace_id.saturating_add(1);
        let id = self.new_nominal_with_key(
            NominalKey {
                origin: NominalOrigin::Namespace(ns_id),
                name: "namespace".into(),
            },
            None,
        );
        self.lazy_namespaces.insert(
            id,
            super::store::LazyNamespace {
                exports,
                cached: rustc_hash::FxHashMap::default(),
            },
        );
        id
    }

    pub fn is_lazy_namespace(&self, id: NominalId) -> bool {
        self.lazy_namespaces.contains_key(&id)
    }

    pub fn lazy_namespace_exports(
        &self,
        id: NominalId,
    ) -> Option<&super::export::ExportedNamespace> {
        self.lazy_namespaces.get(&id).map(|ns| &ns.exports)
    }

    pub fn lazy_namespace_has_prop(&self, id: NominalId, prop_name: &str) -> bool {
        self.lazy_namespaces.get(&id).is_some_and(|ns| {
            ns.exports
                .binary_search_by(|(n, _)| n.as_ref().cmp(prop_name))
                .is_ok()
        })
    }

    pub fn lookup_lazy_namespace_prop(
        &mut self,
        id: NominalId,
        prop_name: &str,
    ) -> Option<crate::ty::TypeId> {
        let ns = self.lazy_namespaces.get(&id)?;
        if let Some(&ty) = ns.cached.get(prop_name) {
            return Some(ty);
        }
        let idx = ns
            .exports
            .binary_search_by(|(n, _)| n.as_ref().cmp(prop_name))
            .ok()?;
        let exp_ty = std::sync::Arc::clone(&ns.exports[idx].1);
        let ty = super::import::import_ty(self, &exp_ty);
        if let Some(ns_mut) = self.lazy_namespaces.get_mut(&id) {
            ns_mut.cached.insert(prop_name.into(), ty);
        }
        Some(ty)
    }

    pub fn hydrate_lazy_namespace(&mut self, id: NominalId) -> Option<crate::ty::TypeId> {
        let exports = std::sync::Arc::clone(&self.lazy_namespaces.get(&id)?.exports);
        let mut properties = Vec::with_capacity(exports.len());
        for (name, exp_ty) in exports.iter() {
            let ty = if let Some(&cached) = self
                .lazy_namespaces
                .get(&id)
                .and_then(|ns| ns.cached.get(name.as_ref()))
            {
                cached
            } else {
                let imported = super::import::import_ty(self, exp_ty);
                if let Some(ns_mut) = self.lazy_namespaces.get_mut(&id) {
                    ns_mut.cached.insert(name.clone(), imported);
                }
                imported
            };
            properties.push(crate::ty::PropTy {
                name: name.clone(),
                ty,
                optional: false,
                readonly: true,
                visibility: crate::ty::PropVisibility::Public,
            });
        }
        let inst_ty = self.object_with_init(properties, None, None, Some(id), Vec::new(), false);
        self.set_nominal_instance_ty(id, inst_ty);
        Some(inst_ty)
    }

    pub fn set_nominal_contracts(&mut self, id: NominalId, meta: NominalContractMeta) {
        if meta.abstract_methods.is_empty() && meta.explicit_void_methods.is_empty() {
            self.nominal_contracts.remove(&id);
        } else {
            self.nominal_contracts.insert(id, meta);
        }
    }

    pub fn nominal_contracts(&self, id: NominalId) -> Option<&NominalContractMeta> {
        self.nominal_contracts.get(&id)
    }

    pub fn nominal_is_instance_of_name(&self, start: NominalId, target_name: &str) -> bool {
        let mut cur = Some(start);
        let mut steps = 0usize;
        while let Some(id) = cur {
            if self.nominal_name(id) == target_name {
                return true;
            }
            cur = self.nominal_parent(id);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        false
    }
}
