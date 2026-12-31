mod array;
mod shape;
mod typestate;

pub use array::{ArrayFact, ReduceThrow};
pub use shape::{CollectionFact, KeyLit, KeyWitness, MutabilityTier, ShapeFact};
pub use typestate::InstanceTypestate;

use lyze_hir::BindingId;

use crate::ty::{TypeId, TypeStore};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct AllocId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HeapFact {
    Array(ArrayFact),
    Shape(ShapeFact),
    Collection(CollectionFact),
    Instance(InstanceTypestate),
}

impl HeapFact {
    pub fn is_frozen(&self) -> bool {
        matches!(self, Self::Shape(s) if s.tier.is_frozen())
    }

    pub fn join(&self, other: &Self, store: &mut TypeStore) -> Option<Self> {
        match (self, other) {
            (Self::Array(a), Self::Array(b)) => Some(Self::Array(a.join(b))),
            (Self::Shape(a), Self::Shape(b)) => Some(Self::Shape(a.join(b, store))),
            (Self::Collection(a), Self::Collection(b)) => Some(Self::Collection(a.join(b, store))),
            (Self::Instance(a), Self::Instance(b)) if a.nominal_name == b.nominal_name => {
                Some(Self::Instance(a.join(b, store)))
            }
            _ => None,
        }
    }

    pub fn widen_loop(
        &self,
        other: &Self,
        store: &mut TypeStore,
        thresholds: &[f64],
    ) -> Option<Self> {
        match (self, other) {
            (Self::Array(a), Self::Array(b)) => Some(Self::Array(a.widen(b, thresholds))),
            (Self::Shape(a), Self::Shape(b)) => Some(Self::Shape(a.join(b, store))),
            (Self::Collection(a), Self::Collection(b)) => Some(Self::Collection(a.join(b, store))),
            (Self::Instance(a), Self::Instance(b)) if a.nominal_name == b.nominal_name => {
                Some(Self::Instance(a.join(b, store)))
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UpperBoundEdge {
    pub var: BindingId,
    pub var_rev: u32,
    pub alloc: AllocId,
    pub heap_rev: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HasKeyWitness {
    pub alloc: AllocId,
    pub heap_rev: u32,
    pub key: KeyWitness,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TupleCorrelation {
    pub bindings: Vec<BindingId>,
    pub rev_stamps: Vec<u32>,
    pub rows: Vec<Vec<TypeId>>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HeapOverlay {
    pub facts: Vec<Option<HeapFact>>,
    pub revs: Vec<u32>,
    pub binding_allocs: Vec<Option<AllocId>>,
    pub upper_bounds: Vec<UpperBoundEdge>,
    pub has_keys: Vec<HasKeyWitness>,
    pub tuple_corrs: Vec<TupleCorrelation>,
    pub frozen_allocs: Vec<AllocId>,
}

impl HeapOverlay {
    pub fn new(_binding_count: usize) -> Self {
        Self::default()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.facts.is_empty()
            && self.binding_allocs.is_empty()
            && self.upper_bounds.is_empty()
            && self.has_keys.is_empty()
            && self.tuple_corrs.is_empty()
            && self.frozen_allocs.is_empty()
    }

    pub fn alloc(&mut self, fact: HeapFact) -> AllocId {
        let id = AllocId(self.facts.len() as u32);
        if fact.is_frozen() {
            self.frozen_allocs.push(id);
        }
        self.facts.push(Some(fact));
        self.revs.push(0);
        id
    }

    pub fn rev(&self, id: AllocId) -> u32 {
        self.revs.get(id.0 as usize).copied().unwrap_or(0)
    }

    pub fn bump_rev(&mut self, id: AllocId) {
        if let Some(r) = self.revs.get_mut(id.0 as usize) {
            *r = r.wrapping_add(1);
        }
    }

    pub fn get(&self, id: AllocId) -> Option<&HeapFact> {
        self.facts.get(id.0 as usize).and_then(|o| o.as_ref())
    }

    pub fn get_mut(&mut self, id: AllocId) -> Option<&mut HeapFact> {
        self.facts.get_mut(id.0 as usize).and_then(|o| o.as_mut())
    }

    pub fn mark_frozen(&mut self, id: AllocId) {
        if !self.frozen_allocs.contains(&id) {
            self.frozen_allocs.push(id);
        }
        if let Some(Some(HeapFact::Shape(s))) = self.facts.get_mut(id.0 as usize) {
            s.freeze();
        }
    }

    pub fn is_frozen(&self, id: AllocId) -> bool {
        self.frozen_allocs.contains(&id)
            || matches!(self.get(id), Some(HeapFact::Shape(s)) if s.tier.is_frozen())
    }

    pub fn binding_alloc(&self, b: BindingId) -> Option<AllocId> {
        self.binding_allocs.get(b.0 as usize).copied().flatten()
    }

    pub fn set_binding_alloc(&mut self, b: BindingId, alloc: Option<AllocId>) {
        let idx = b.0 as usize;
        if alloc.is_none() && idx >= self.binding_allocs.len() {
            return;
        }
        if alloc.is_some() && idx >= self.binding_allocs.len() {
            self.binding_allocs.resize(idx + 1, None);
        }
        self.binding_allocs[idx] = alloc;
    }

    pub fn record_upper_bound(&mut self, var: BindingId, var_rev: u32, alloc: AllocId) {
        let heap_rev = self.rev(alloc);
        self.upper_bounds
            .retain(|e| !(e.var == var && e.alloc == alloc));
        self.upper_bounds.push(UpperBoundEdge {
            var,
            var_rev,
            alloc,
            heap_rev,
        });
    }

    pub fn has_valid_upper_bound(&self, var: BindingId, var_rev: u32, alloc: AllocId) -> bool {
        let heap_rev = self.rev(alloc);
        self.upper_bounds.iter().any(|e| {
            e.var == var && e.var_rev == var_rev && e.alloc == alloc && e.heap_rev == heap_rev
        })
    }

    pub fn record_has_key(&mut self, alloc: AllocId, key: KeyWitness) {
        let heap_rev = self.rev(alloc);
        self.has_keys
            .retain(|w| !(w.alloc == alloc && w.key == key));
        self.has_keys.push(HasKeyWitness {
            alloc,
            heap_rev,
            key,
        });
    }

    pub fn has_valid_key_witness(&self, alloc: AllocId, key: &KeyWitness) -> bool {
        let heap_rev = self.rev(alloc);
        self.has_keys
            .iter()
            .any(|w| w.alloc == alloc && w.heap_rev == heap_rev && &w.key == key)
    }

    pub fn invalidate_alloc(&mut self, alloc: AllocId, store: &TypeStore) {
        self.bump_rev(alloc);
        if self.is_frozen(alloc) {
            return;
        }
        if let Some(fact) = self.get_mut(alloc) {
            match fact {
                HeapFact::Array(arr) => arr.invalidate_len(),
                HeapFact::Collection(col) => col.clear(),
                HeapFact::Instance(inst) => inst.widen_to_lifecycle(store),
                HeapFact::Shape(_) => {}
            }
        }
    }

    pub fn join(&self, other: &Self, store: &mut TypeStore) -> Self {
        self.join_inner(other, store, None)
    }

    pub fn join_loop_backedge(
        &self,
        other: &Self,
        store: &mut TypeStore,
        thresholds: &[f64],
    ) -> Self {
        self.join_inner(other, store, Some(thresholds))
    }

    fn join_inner(
        &self,
        other: &Self,
        store: &mut TypeStore,
        loop_thresholds: Option<&[f64]>,
    ) -> Self {
        if self.is_empty() && other.is_empty() {
            return Self::default();
        }
        let fact_len = self.facts.len().max(other.facts.len());
        let mut facts = Vec::with_capacity(fact_len);
        let mut revs = Vec::with_capacity(fact_len);
        for i in 0..fact_len {
            let a = self.facts.get(i).and_then(|o| o.as_ref());
            let b = other.facts.get(i).and_then(|o| o.as_ref());
            let joined = match (a, b) {
                (Some(fa), Some(fb)) => match loop_thresholds {
                    Some(ts) => fa.widen_loop(fb, store, ts),
                    None => fa.join(fb, store),
                },
                (Some(fa), None) => Some(fa.clone()),
                (None, Some(fb)) => Some(fb.clone()),
                (None, None) => None,
            };
            facts.push(joined);
            let ra = self.revs.get(i).copied().unwrap_or(0);
            let rb = other.revs.get(i).copied().unwrap_or(0);
            revs.push(ra.max(rb));
        }

        let b_len = self.binding_allocs.len().min(other.binding_allocs.len());
        let mut binding_allocs = Vec::with_capacity(b_len);
        for i in 0..b_len {
            let a = self.binding_allocs[i];
            let b = other.binding_allocs[i];
            binding_allocs.push(if a == b { a } else { None });
        }
        while binding_allocs.last().copied() == Some(None) {
            binding_allocs.pop();
        }

        let upper_bounds = if self.upper_bounds.is_empty() || other.upper_bounds.is_empty() {
            Vec::new()
        } else {
            self.upper_bounds
                .iter()
                .filter(|e| other.upper_bounds.contains(e))
                .cloned()
                .collect()
        };

        let has_keys = if self.has_keys.is_empty() || other.has_keys.is_empty() {
            Vec::new()
        } else {
            self.has_keys
                .iter()
                .filter(|w| other.has_keys.contains(w))
                .cloned()
                .collect()
        };

        let tuple_corrs = if self.tuple_corrs.is_empty() || other.tuple_corrs.is_empty() {
            Vec::new()
        } else {
            self.tuple_corrs
                .iter()
                .filter(|c| other.tuple_corrs.contains(c))
                .cloned()
                .collect()
        };

        let frozen_allocs = if self.frozen_allocs.is_empty() && other.frozen_allocs.is_empty() {
            Vec::new()
        } else if self.frozen_allocs.is_empty() {
            other.frozen_allocs.clone()
        } else if other.frozen_allocs.is_empty() {
            self.frozen_allocs.clone()
        } else {
            let mut merged = self.frozen_allocs.clone();
            for &id in &other.frozen_allocs {
                if !merged.contains(&id) {
                    merged.push(id);
                }
            }
            merged
        };

        Self {
            facts,
            revs,
            binding_allocs,
            upper_bounds,
            has_keys,
            tuple_corrs,
            frozen_allocs,
        }
    }
}
