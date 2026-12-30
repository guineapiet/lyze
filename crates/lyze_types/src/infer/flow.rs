use std::collections::HashMap;

use lyze_hir::{BindingId, ExprId};

use crate::heap::HeapOverlay;
use crate::ty::{TypeId, TypeStore};

use super::{InferCtx, MAX_LIFECYCLE_LITERALS};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct StoredPredicate {
    pub(super) expr_id: ExprId,
    pub(super) rev_stamps: Vec<(BindingId, u32)>,
}

#[derive(Clone, Debug)]
pub(super) struct FlowEnv {
    pub(super) bindings: Vec<TypeId>,
    pub(super) bind_rev: Vec<u32>,
    pub(super) member_narrowings: HashMap<(BindingId, Box<str>), TypeId>,
    pub(super) predicate_aliases: HashMap<BindingId, StoredPredicate>,
    pub(super) heap: HeapOverlay,
    pub(super) terminated: bool,
    pub(super) super_initialized: Option<bool>,
}

impl FlowEnv {
    pub(super) fn new(binding_count: usize, init: TypeId) -> Self {
        Self {
            bindings: vec![init; binding_count],
            bind_rev: vec![0; binding_count],
            member_narrowings: HashMap::new(),
            predicate_aliases: HashMap::new(),
            heap: HeapOverlay::new(binding_count),
            terminated: false,
            super_initialized: None,
        }
    }

    pub(super) fn get_binding(&self, id: BindingId) -> TypeId {
        self.bindings
            .get(id.0 as usize)
            .copied()
            .unwrap_or(TypeStore::UNKNOWN)
    }

    pub(super) fn get_rev(&self, id: BindingId) -> u32 {
        self.bind_rev.get(id.0 as usize).copied().unwrap_or(0)
    }

    pub(super) fn set_binding(&mut self, id: BindingId, ty: TypeId) {
        let idx = id.0 as usize;
        if let Some(slot) = self.bindings.get_mut(idx) {
            *slot = ty;
        }
        if let Some(rev) = self.bind_rev.get_mut(idx) {
            *rev = rev.wrapping_add(1);
        }
        self.member_narrowings.retain(|(b, _), _| *b != id);
        self.predicate_aliases.remove(&id);
    }

    pub(super) fn narrow_binding(&mut self, id: BindingId, ty: TypeId) {
        if let Some(slot) = self.bindings.get_mut(id.0 as usize) {
            *slot = ty;
        }
    }

    pub(super) fn narrow_member(&mut self, id: BindingId, prop: Box<str>, ty: TypeId) {
        self.member_narrowings.insert((id, prop), ty);
    }

    pub(super) fn get_member(&self, id: BindingId, prop: &str) -> Option<TypeId> {
        self.member_narrowings
            .iter()
            .find(|((b, p), _)| *b == id && &**p == prop)
            .map(|(_, &ty)| ty)
    }

    pub(super) fn join(&self, other: &FlowEnv, store: &mut TypeStore) -> FlowEnv {
        if self.terminated && !other.terminated {
            return other.clone();
        }
        if other.terminated && !self.terminated {
            return self.clone();
        }
        self.join_fields(other, store, self.terminated && other.terminated)
    }

    pub(super) fn join_ignoring_terminated(
        &self,
        other: &FlowEnv,
        store: &mut TypeStore,
    ) -> FlowEnv {
        self.join_fields(other, store, false)
    }

    fn join_fields(&self, other: &FlowEnv, store: &mut TypeStore, terminated: bool) -> FlowEnv {
        let len = self.bindings.len().min(other.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        let mut bind_rev = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.bindings[i];
            let b = other.bindings[i];
            bindings.push(if a == b { a } else { store.union([a, b]) });
            let ra = self.bind_rev.get(i).copied().unwrap_or(0);
            let rb = other.bind_rev.get(i).copied().unwrap_or(0);
            bind_rev.push(ra.max(rb));
        }
        let mut member_narrowings = HashMap::new();
        for (k, &va) in &self.member_narrowings {
            if let Some(&vb) = other.member_narrowings.get(k) {
                let joined = if va == vb { va } else { store.union([va, vb]) };
                member_narrowings.insert(k.clone(), joined);
            }
        }
        let mut predicate_aliases = HashMap::new();
        for (k, pa) in &self.predicate_aliases {
            if let Some(pb) = other.predicate_aliases.get(k)
                && pa == pb
            {
                predicate_aliases.insert(*k, pa.clone());
            }
        }
        let heap = self.heap.join(&other.heap, store);
        let super_initialized = match (self.super_initialized, other.super_initialized) {
            (Some(a), Some(b)) => Some(a && b),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        FlowEnv {
            bindings,
            bind_rev,
            member_narrowings,
            predicate_aliases,
            heap,
            terminated,
            super_initialized,
        }
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn join_loop_backedge(&mut self, entry: &FlowEnv, back: &FlowEnv) -> FlowEnv {
        if back.terminated {
            return entry.clone();
        }
        let len = entry.bindings.len().min(back.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        let mut bind_rev = Vec::with_capacity(len);
        for i in 0..len {
            let a = entry.bindings[i];
            let b = back.bindings[i];
            let joined = if a == b {
                a
            } else if let (Some(na), Some(nb)) =
                (self.store.as_num_domain(a), self.store.as_num_domain(b))
            {
                let widened_nd = na.widen_with_thresholds(&nb, &self.loop_thresholds);
                let widened = self.store.refined_number(widened_nd);
                if self.reassigned_bindings.contains(&BindingId(i as u32))
                    && let Some(slot) = self.base_binding_types.get_mut(i)
                    && *slot != TypeStore::UNKNOWN
                {
                    let lu = self.store.union([*slot, widened]);
                    *slot = self.store.coalesce_literals(lu, MAX_LIFECYCLE_LITERALS);
                }
                widened
            } else if let (Some(sa), Some(sb)) =
                (self.store.as_str_domain(a), self.store.as_str_domain(b))
            {
                let widened_sd = sa.widen(&sb);
                let widened = self.store.refined_string(widened_sd);
                if self.reassigned_bindings.contains(&BindingId(i as u32))
                    && let Some(slot) = self.base_binding_types.get_mut(i)
                    && *slot != TypeStore::UNKNOWN
                {
                    let lu = self.store.union([*slot, widened]);
                    *slot = self.store.coalesce_literals(lu, MAX_LIFECYCLE_LITERALS);
                }
                widened
            } else {
                let u = self.store.union([a, b]);
                let widened = self.store.widen_union_literals(u);
                if self.reassigned_bindings.contains(&BindingId(i as u32))
                    && let Some(slot) = self.base_binding_types.get_mut(i)
                    && *slot != TypeStore::UNKNOWN
                {
                    let lu = self.store.union([*slot, widened]);
                    *slot = self.store.coalesce_literals(lu, MAX_LIFECYCLE_LITERALS);
                }
                widened
            };
            bindings.push(joined);
            let ra = entry.bind_rev.get(i).copied().unwrap_or(0);
            let rb = back.bind_rev.get(i).copied().unwrap_or(0);
            bind_rev.push(ra.max(rb));
        }
        let mut member_narrowings = HashMap::new();
        for (k, &va) in &entry.member_narrowings {
            if let Some(&vb) = back.member_narrowings.get(k) {
                let joined = if va == vb {
                    va
                } else {
                    self.store.union([va, vb])
                };
                member_narrowings.insert(k.clone(), joined);
            }
        }
        let mut predicate_aliases = HashMap::new();
        for (k, pa) in &entry.predicate_aliases {
            if let Some(pb) = back.predicate_aliases.get(k)
                && pa == pb
            {
                predicate_aliases.insert(*k, pa.clone());
            }
        }
        let heap =
            entry
                .heap
                .join_loop_backedge(&back.heap, &mut self.store, &self.loop_thresholds);
        FlowEnv {
            bindings,
            bind_rev,
            member_narrowings,
            predicate_aliases,
            heap,
            terminated: false,
            super_initialized: entry.super_initialized,
        }
    }
}
