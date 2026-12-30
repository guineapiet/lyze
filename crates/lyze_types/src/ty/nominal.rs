use crate::ty::{NominalId, NominalKey, NominalOrigin, Ty, TypeStore};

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

    pub fn module_nominal_instance_by_name(&self, name: &str) -> Option<crate::ty::TypeId> {
        self.nominal_keys
            .iter()
            .enumerate()
            .rev()
            .find(|(_, key)| {
                matches!(key.origin, NominalOrigin::Module { .. }) && key.name.as_ref() == name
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

    pub fn hydrate_nominal(&mut self, id: NominalId) -> Option<crate::ty::TypeId> {
        if let Some(def) = self.pending_nominals.remove(&id) {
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
            let inst_ty = self.object_with_init(
                properties,
                string_index,
                number_index,
                Some(id),
                init_fields,
                def.open,
            );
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
}
