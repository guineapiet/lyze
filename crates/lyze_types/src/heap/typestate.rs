use std::collections::BTreeMap;

use crate::summary::HeapDelta;
use crate::ty::{Ty, TypeId, TypeStore, import_ty};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstanceTypestate {
    pub nominal_name: Box<str>,
    pub fields: BTreeMap<Box<str>, TypeId>,
}

impl InstanceTypestate {
    pub fn new(nominal_name: Box<str>, fields: BTreeMap<Box<str>, TypeId>) -> Self {
        Self {
            nominal_name,
            fields,
        }
    }

    pub fn apply_delta(&mut self, store: &mut TypeStore, delta: &HeapDelta) -> bool {
        if delta.is_empty() {
            return false;
        }
        for (k, exp_ty) in delta {
            let ty = import_ty(store, exp_ty);
            self.fields.insert(k.clone(), ty);
        }
        true
    }

    pub fn apply_to_type(&self, store: &mut TypeStore, base_ty: TypeId) -> TypeId {
        if self.fields.is_empty() {
            return base_ty;
        }
        let Ty::Object(obj) = store.get(base_ty).clone() else {
            return base_ty;
        };
        let mut props = obj.properties;
        for (k, &v) in &self.fields {
            if let Some(p) = props.iter_mut().find(|p| &p.name == k) {
                p.ty = v;
            } else {
                props.push(crate::ty::PropTy {
                    name: k.clone(),
                    ty: v,
                    optional: false,
                    readonly: false,
                    visibility: crate::ty::PropVisibility::Public,
                });
            }
        }
        store.object_with_init(
            props,
            obj.string_index,
            obj.number_index,
            obj.nominal,
            obj.init_fields,
            obj.open,
        )
    }

    pub fn widen_to_lifecycle(&mut self, store: &TypeStore) {
        let Some(nom) = store.stdlib_nominal_by_name(&self.nominal_name) else {
            self.fields.clear();
            return;
        };
        let Some(inst) = store.nominal_instance_ty(nom) else {
            self.fields.clear();
            return;
        };
        let Ty::Object(obj) = store.get(inst) else {
            self.fields.clear();
            return;
        };
        for p in &obj.properties {
            if self.fields.contains_key(&p.name) {
                self.fields.insert(p.name.clone(), p.ty);
            }
        }
    }

    pub fn join(&self, other: &Self, store: &mut TypeStore) -> Self {
        let mut fields = BTreeMap::new();
        for (k, &va) in &self.fields {
            if let Some(&vb) = other.fields.get(k) {
                let joined = if va == vb { va } else { store.union([va, vb]) };
                fields.insert(k.clone(), joined);
            }
        }
        Self {
            nominal_name: self.nominal_name.clone(),
            fields,
        }
    }
}
