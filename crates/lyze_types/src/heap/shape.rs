use std::collections::BTreeMap;

use lyze_hir::BindingId;

use crate::ty::{Ty, TypeId, TypeStore};

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MutabilityTier {
    Mutable,
    Sealed,
    Frozen,
}

impl MutabilityTier {
    pub fn join(self, other: Self) -> Self {
        self.max(other)
    }

    pub fn is_frozen(self) -> bool {
        self == Self::Frozen
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShapeFact {
    pub tier: MutabilityTier,
    pub deleted_keys: Vec<Box<str>>,
    pub added_props: BTreeMap<Box<str>, TypeId>,
}

impl Default for ShapeFact {
    fn default() -> Self {
        Self {
            tier: MutabilityTier::Mutable,
            deleted_keys: Vec::new(),
            added_props: BTreeMap::new(),
        }
    }
}

impl ShapeFact {
    pub fn freeze(&mut self) {
        self.tier = MutabilityTier::Frozen;
    }

    pub fn seal(&mut self) {
        self.tier = self.tier.join(MutabilityTier::Sealed);
    }

    pub fn delete_prop(&mut self, name: &str) {
        self.added_props.remove(name);
        if !self.deleted_keys.iter().any(|k| k.as_ref() == name) {
            self.deleted_keys.push(name.into());
        }
    }

    pub fn set_prop(&mut self, name: Box<str>, ty: TypeId) {
        self.deleted_keys.retain(|k| k != &name);
        self.added_props.insert(name, ty);
    }

    pub fn join(&self, other: &Self, store: &mut TypeStore) -> Self {
        let mut deleted_keys: Vec<Box<str>> = self.deleted_keys.clone();
        for k in &other.deleted_keys {
            if !deleted_keys.contains(k) {
                deleted_keys.push(k.clone());
            }
        }
        let mut added_props = BTreeMap::new();
        for (k, &va) in &self.added_props {
            if let Some(&vb) = other.added_props.get(k) {
                let joined = if va == vb { va } else { store.union([va, vb]) };
                added_props.insert(k.clone(), joined);
            }
        }
        Self {
            tier: self.tier.join(other.tier),
            deleted_keys,
            added_props,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KeyLit {
    Str(Box<str>),
    Num(u64),
    Bool(bool),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KeyWitness {
    Lit(KeyLit),
    Var(BindingId, u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollectionFact {
    pub is_map: bool,
    pub must_have: Vec<KeyWitness>,
    pub inferred_val: Option<TypeId>,
}

impl CollectionFact {
    pub fn new_map() -> Self {
        Self {
            is_map: true,
            must_have: Vec::new(),
            inferred_val: None,
        }
    }

    pub fn new_set() -> Self {
        Self {
            is_map: false,
            must_have: Vec::new(),
            inferred_val: None,
        }
    }

    pub fn record_val_ty(&mut self, ty: TypeId, store: &mut TypeStore) {
        self.inferred_val = Some(match self.inferred_val {
            Some(prev) if prev != ty => store.union([prev, ty]),
            Some(prev) => prev,
            None => ty,
        });
    }

    pub fn has_key(&self, key: &KeyWitness) -> bool {
        self.must_have.contains(key)
    }

    pub fn add_key(&mut self, key: KeyWitness) {
        if !self.must_have.contains(&key) {
            if self.must_have.len() >= 16 {
                self.must_have.remove(0);
            }
            self.must_have.push(key);
        }
    }

    pub fn remove_key_overlapping(
        &mut self,
        key: Option<&KeyWitness>,
        key_ty: TypeId,
        store: &TypeStore,
        binding_types: &[TypeId],
    ) {
        self.must_have.retain(|w| {
            if let Some(k) = key
                && w == k
            {
                return false;
            }
            match w {
                KeyWitness::Lit(lit) => key_lit_disjoint(lit, key_ty, store),
                KeyWitness::Var(b, _) => binding_types
                    .get(b.0 as usize)
                    .is_some_and(|&b_ty| store.is_disjoint(b_ty, key_ty)),
            }
        });
    }

    pub fn clear(&mut self) {
        self.must_have.clear();
    }

    pub fn join(&self, other: &Self, store: &mut TypeStore) -> Self {
        let must_have = self
            .must_have
            .iter()
            .filter(|k| other.must_have.contains(k))
            .cloned()
            .collect();
        let inferred_val = match (self.inferred_val, other.inferred_val) {
            (Some(a), Some(b)) if a != b => Some(store.union([a, b])),
            (Some(a), Some(_)) => Some(a),
            (a, b) => a.or(b),
        };
        Self {
            is_map: self.is_map && other.is_map,
            must_have,
            inferred_val,
        }
    }
}

fn key_lit_disjoint(lit: &KeyLit, ty: TypeId, store: &TypeStore) -> bool {
    match store.get(ty) {
        Ty::Union(members) => members.iter().all(|&m| key_lit_disjoint(lit, m, store)),
        Ty::StringLiteral(s) => match lit {
            KeyLit::Str(ls) => ls.as_ref() != s.as_ref(),
            _ => true,
        },
        Ty::RefinedString(sd) => match lit {
            KeyLit::Str(ls) => sd.singleton_str().is_some_and(|s| s != ls.as_ref()),
            _ => true,
        },
        Ty::NumberLiteral(bits) => match lit {
            KeyLit::Num(ln) => *ln != *bits,
            _ => true,
        },
        Ty::RefinedNumber(nd) => match lit {
            KeyLit::Num(ln) => nd.singleton_f64().is_some_and(|b| b != *ln),
            _ => true,
        },
        Ty::BoolLiteral(b) => match lit {
            KeyLit::Bool(lb) => *lb != *b,
            _ => true,
        },
        Ty::String => !matches!(lit, KeyLit::Str(_)),
        Ty::Number => !matches!(lit, KeyLit::Num(_)),
        Ty::Boolean => !matches!(lit, KeyLit::Bool(_)),
        Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error => false,
        _ => true,
    }
}
