use std::sync::Arc;

use lyze_hir::{BindingId, ExprId};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::heap::HeapOverlay;
use crate::ty::{TypeId, TypeStore};

use super::{InferCtx, MAX_LIFECYCLE_LITERALS};

pub(in crate::infer) const MAX_ACCESS_PATH_DEPTH: usize = 3;
pub(in crate::infer) const MAX_FLAG_IMPLICATIONS: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::infer) enum AccessRoot {
    This,
    Binding(BindingId),
    Global(Box<str>),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(in crate::infer) struct AccessPath {
    pub(in crate::infer) root: AccessRoot,
    pub(in crate::infer) props: Vec<Box<str>>,
}

impl AccessPath {
    pub(in crate::infer) fn binding(id: BindingId) -> Self {
        Self {
            root: AccessRoot::Binding(id),
            props: Vec::new(),
        }
    }

    pub(in crate::infer) fn member(root: AccessRoot, prop: Box<str>) -> Self {
        Self {
            root,
            props: vec![prop],
        }
    }

    pub(in crate::infer) fn starts_with(&self, prefix: &AccessPath) -> bool {
        self.root == prefix.root
            && self.props.len() >= prefix.props.len()
            && self
                .props
                .iter()
                .zip(prefix.props.iter())
                .all(|(a, b)| a == b)
    }

    pub(in crate::infer) fn is_strict_child_of(&self, prefix: &AccessPath) -> bool {
        self.props.len() > prefix.props.len() && self.starts_with(prefix)
    }

    pub(in crate::infer) fn extend(&self, prop: Box<str>) -> Option<Self> {
        if self.props.len() >= MAX_ACCESS_PATH_DEPTH {
            return None;
        }
        let mut props = self.props.clone();
        props.push(prop);
        Some(Self {
            root: self.root.clone(),
            props,
        })
    }

    pub(in crate::infer) fn as_binding(&self) -> Option<BindingId> {
        if self.props.is_empty()
            && let AccessRoot::Binding(id) = self.root
        {
            Some(id)
        } else {
            None
        }
    }

    pub(in crate::infer) fn root_binding(&self) -> Option<BindingId> {
        match self.root {
            AccessRoot::Binding(id) => Some(id),
            AccessRoot::This | AccessRoot::Global(_) => None,
        }
    }

    pub(in crate::infer) fn prop_suffix(&self) -> String {
        let mut out = String::new();
        for p in &self.props {
            out.push('.');
            out.push_str(p);
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct StoredPredicate {
    pub(super) expr_id: ExprId,
    pub(super) rev_stamps: Vec<(BindingId, u32)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct PathAlias {
    pub(super) alias_rev: u32,
    pub(super) target: AccessPath,
    pub(super) root_rev: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FlagImplication {
    pub(super) flag: BindingId,
    pub(super) flag_rev: u32,
    pub(super) polarity: bool,
    pub(super) str_eq: Option<Box<str>>,
    pub(super) target: BindingId,
    pub(super) target_rev: u32,
    pub(super) narrowed_ty: TypeId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct PathUpperBound {
    pub(super) var: BindingId,
    pub(super) var_rev: u32,
    pub(super) arr_path: AccessPath,
    pub(super) root_rev: u32,
}

#[derive(Clone, Debug)]
pub(super) struct FlowEnv {
    pub(super) bindings: Vec<TypeId>,
    pub(super) bind_rev: Vec<u32>,
    pub(super) this_rev: u32,
    pub(super) path_narrowings: FxHashMap<AccessPath, TypeId>,
    pub(super) path_aliases: FxHashMap<BindingId, PathAlias>,
    pub(super) path_upper_bounds: Vec<PathUpperBound>,
    pub(super) len_equiv: Vec<(AccessPath, AccessPath)>,
    pub(super) flag_implications: Vec<FlagImplication>,
    pub(super) predicate_aliases: FxHashMap<BindingId, StoredPredicate>,
    pub(super) regex_last_index_set: FxHashSet<BindingId>,
    pub(super) map_has_facts: FxHashSet<(AccessPath, super::narrow::map_has::MapKeyFact)>,
    pub(super) heap: Arc<HeapOverlay>,
    pub(super) terminated: bool,
    pub(super) super_initialized: Option<bool>,
}

impl FlowEnv {
    pub(super) fn same_flow_state(&self, other: &FlowEnv) -> bool {
        self.bindings == other.bindings
            && self.terminated == other.terminated
            && self.super_initialized == other.super_initialized
            && self.path_narrowings == other.path_narrowings
            && self.regex_last_index_set == other.regex_last_index_set
            && self.map_has_facts == other.map_has_facts
            && self.path_upper_bounds == other.path_upper_bounds
            && self.len_equiv == other.len_equiv
            && (Arc::ptr_eq(&self.heap, &other.heap) || self.heap == other.heap)
    }

    pub(super) fn new(binding_count: usize, init: TypeId) -> Self {
        Self {
            bindings: vec![init; binding_count],
            bind_rev: vec![0; binding_count],
            this_rev: 0,
            path_narrowings: FxHashMap::default(),
            path_aliases: FxHashMap::default(),
            path_upper_bounds: Vec::new(),
            len_equiv: Vec::new(),
            flag_implications: Vec::new(),
            predicate_aliases: FxHashMap::default(),
            regex_last_index_set: FxHashSet::default(),
            map_has_facts: FxHashSet::default(),
            heap: Arc::new(HeapOverlay::new(binding_count)),
            terminated: false,
            super_initialized: None,
        }
    }

    pub(super) fn heap_mut(&mut self) -> &mut HeapOverlay {
        Arc::make_mut(&mut self.heap)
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

    pub(super) fn get_root_rev(&self, root: &AccessRoot) -> u32 {
        match root {
            AccessRoot::This => self.this_rev,
            AccessRoot::Binding(id) => self.get_rev(*id),
            AccessRoot::Global(_) => 0,
        }
    }

    pub(super) fn bump_this_rev(&mut self) {
        self.this_rev = self.this_rev.wrapping_add(1);
    }

    pub(super) fn set_binding(&mut self, id: BindingId, ty: TypeId) {
        let idx = id.0 as usize;
        if let Some(slot) = self.bindings.get_mut(idx) {
            *slot = ty;
        }
        if let Some(rev) = self.bind_rev.get_mut(idx) {
            *rev = rev.wrapping_add(1);
        }
        self.invalidate_root(&AccessRoot::Binding(id));
        self.predicate_aliases.remove(&id);
        self.path_aliases.remove(&id);
        self.regex_last_index_set.remove(&id);
    }

    pub(super) fn narrow_binding(&mut self, id: BindingId, ty: TypeId) {
        if let Some(slot) = self.bindings.get_mut(id.0 as usize) {
            *slot = ty;
        }
    }

    pub(super) fn narrow_path(&mut self, path: AccessPath, ty: TypeId) {
        self.path_narrowings.insert(path, ty);
    }

    pub(super) fn get_path(&self, path: &AccessPath) -> Option<TypeId> {
        self.path_narrowings.get(path).copied()
    }

    pub(super) fn invalidate_path_prefix(&mut self, prefix: &AccessPath) {
        self.path_narrowings.retain(|k, _| !k.starts_with(prefix));
        self.path_upper_bounds
            .retain(|u| !u.arr_path.starts_with(prefix));
        self.len_equiv
            .retain(|(a, b)| !a.starts_with(prefix) && !b.starts_with(prefix));
        self.map_has_facts
            .retain(|(recv, _)| !recv.starts_with(prefix));
    }

    pub(super) fn invalidate_path_children(&mut self, prefix: &AccessPath) {
        self.path_narrowings
            .retain(|k, _| !k.is_strict_child_of(prefix));
        self.path_upper_bounds
            .retain(|u| !u.arr_path.starts_with(prefix));
        self.len_equiv
            .retain(|(a, b)| !a.starts_with(prefix) && !b.starts_with(prefix));
    }

    pub(super) fn invalidate_root(&mut self, root: &AccessRoot) {
        self.path_narrowings.retain(|k, _| &k.root != root);
        self.path_upper_bounds.retain(|u| &u.arr_path.root != root);
        self.len_equiv
            .retain(|(a, b)| &a.root != root && &b.root != root);
        self.map_has_facts
            .retain(|(recv, key)| &recv.root != root && !key.references_root(root));
    }

    pub(super) fn record_len_equiv(&mut self, a: AccessPath, b: AccessPath) {
        if a != b
            && !self
                .len_equiv
                .iter()
                .any(|(x, y)| (x == &a && y == &b) || (x == &b && y == &a))
        {
            self.len_equiv.push((a, b));
        }
    }

    pub(super) fn record_map_has(
        &mut self,
        recv: AccessPath,
        key: super::narrow::map_has::MapKeyFact,
    ) {
        self.map_has_facts.insert((recv, key));
    }

    pub(super) fn clear_map_has_for_recv(&mut self, recv: &AccessPath) {
        self.map_has_facts.retain(|(r, _)| r != recv);
    }

    pub(super) fn clear_map_has_for_key(
        &mut self,
        recv: &AccessPath,
        key: Option<&super::narrow::map_has::MapKeyFact>,
    ) {
        match key {
            Some(k) => {
                self.map_has_facts.retain(|(r, ek)| !(r == recv && ek == k));
            }
            None => {
                self.map_has_facts.retain(|(r, _)| r != recv);
            }
        }
    }

    pub(super) fn record_path_upper_bound(&mut self, var: BindingId, arr_path: AccessPath) {
        let var_rev = self.get_rev(var);
        let root_rev = self.get_root_rev(&arr_path.root);
        self.path_upper_bounds
            .retain(|u| !(u.var == var && u.arr_path == arr_path));
        self.path_upper_bounds.push(PathUpperBound {
            var,
            var_rev,
            arr_path,
            root_rev,
        });
    }

    pub(super) fn has_valid_path_upper_bound(
        &self,
        var: BindingId,
        var_rev: u32,
        arr_path: &AccessPath,
    ) -> bool {
        let root_rev = self.get_root_rev(&arr_path.root);
        self.path_upper_bounds.iter().any(|u| {
            u.var == var
                && u.var_rev == var_rev
                && &u.arr_path == arr_path
                && u.root_rev == root_rev
        })
    }

    pub(super) fn refresh_upper_bound_rev_for_decrement(
        &mut self,
        var: BindingId,
        old_rev: u32,
        new_rev: u32,
    ) {
        for u in &mut self.path_upper_bounds {
            if u.var == var && u.var_rev == old_rev {
                u.var_rev = new_rev;
            }
        }
        let mut updated_alloc = false;
        for edge in &self.heap.upper_bounds {
            if edge.var == var && edge.var_rev == old_rev {
                updated_alloc = true;
                break;
            }
        }
        if updated_alloc {
            for edge in &mut self.heap_mut().upper_bounds {
                if edge.var == var && edge.var_rev == old_rev {
                    edge.var_rev = new_rev;
                }
            }
        }
    }

    pub(super) fn record_path_alias(&mut self, alias: BindingId, target: AccessPath) {
        let alias_rev = self.get_rev(alias);
        let root_rev = self.get_root_rev(&target.root);
        self.path_aliases.insert(
            alias,
            PathAlias {
                alias_rev,
                target,
                root_rev,
            },
        );
    }

    pub(super) fn resolve_path_alias(&self, alias: BindingId) -> Option<AccessPath> {
        let entry = self.path_aliases.get(&alias)?;
        if self.get_rev(alias) != entry.alias_rev {
            return None;
        }
        if self.get_root_rev(&entry.target.root) != entry.root_rev {
            return None;
        }
        if let AccessRoot::Binding(next_b) = entry.target.root
            && next_b != alias
            && let Some(next_entry) = self.path_aliases.get(&next_b)
            && self.get_rev(next_b) == next_entry.alias_rev
            && self.get_root_rev(&next_entry.target.root) == next_entry.root_rev
            && next_entry.target.props.len() + entry.target.props.len() <= 3
        {
            let mut props = next_entry.target.props.clone();
            props.extend(entry.target.props.iter().cloned());
            return Some(AccessPath {
                root: next_entry.target.root.clone(),
                props,
            });
        }
        Some(entry.target.clone())
    }

    pub(super) fn alias_bindings_for_path(&self, target: &AccessPath) -> Vec<BindingId> {
        self.path_aliases
            .iter()
            .filter_map(|(&alias, entry)| {
                if &entry.target == target
                    && self.get_rev(alias) == entry.alias_rev
                    && self.get_root_rev(&entry.target.root) == entry.root_rev
                {
                    Some(alias)
                } else {
                    None
                }
            })
            .collect()
    }

    pub(super) fn record_flag_implication(&mut self, imp: FlagImplication) {
        if let Some(existing) = self.flag_implications.iter_mut().find(|e| {
            e.flag == imp.flag
                && e.polarity == imp.polarity
                && e.str_eq == imp.str_eq
                && e.target == imp.target
        }) {
            *existing = imp;
            return;
        }
        if self.flag_implications.len() >= MAX_FLAG_IMPLICATIONS {
            self.flag_implications.remove(0);
        }
        self.flag_implications.push(imp);
    }

    pub(super) fn fresh_flag_implications(
        &self,
        flag: BindingId,
        polarity: bool,
    ) -> Vec<(BindingId, TypeId)> {
        let f_rev = self.get_rev(flag);
        self.flag_implications
            .iter()
            .filter_map(|imp| {
                if imp.flag == flag
                    && imp.str_eq.is_none()
                    && imp.polarity == polarity
                    && imp.flag_rev == f_rev
                    && self.get_rev(imp.target) == imp.target_rev
                {
                    Some((imp.target, imp.narrowed_ty))
                } else {
                    None
                }
            })
            .collect()
    }

    pub(super) fn fresh_str_flag_implications(
        &self,
        flag: BindingId,
        lit: &str,
        polarity: bool,
    ) -> Vec<(BindingId, TypeId)> {
        let f_rev = self.get_rev(flag);
        self.flag_implications
            .iter()
            .filter_map(|imp| {
                if imp.flag == flag
                    && imp.str_eq.as_deref() == Some(lit)
                    && imp.polarity == polarity
                    && imp.flag_rev == f_rev
                    && self.get_rev(imp.target) == imp.target_rev
                {
                    Some((imp.target, imp.narrowed_ty))
                } else {
                    None
                }
            })
            .collect()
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
        let mut path_narrowings = FxHashMap::default();
        if !self.path_narrowings.is_empty() && !other.path_narrowings.is_empty() {
            for (k, &va) in &self.path_narrowings {
                if let Some(&vb) = other.path_narrowings.get(k) {
                    let joined = if va == vb { va } else { store.union([va, vb]) };
                    path_narrowings.insert(k.clone(), joined);
                }
            }
        }
        let mut path_aliases = FxHashMap::default();
        if !self.path_aliases.is_empty() && !other.path_aliases.is_empty() {
            for (k, pa) in &self.path_aliases {
                if let Some(pb) = other.path_aliases.get(k)
                    && pa == pb
                {
                    path_aliases.insert(*k, pa.clone());
                }
            }
        }
        let path_upper_bounds =
            if self.path_upper_bounds.is_empty() || other.path_upper_bounds.is_empty() {
                Vec::new()
            } else {
                self.path_upper_bounds
                    .iter()
                    .filter(|u| other.path_upper_bounds.contains(u))
                    .cloned()
                    .collect()
            };
        let mut flag_implications = Vec::new();
        if !self.flag_implications.is_empty() && !other.flag_implications.is_empty() {
            for imp in &self.flag_implications {
                if other.flag_implications.contains(imp) {
                    flag_implications.push(imp.clone());
                }
            }
        }
        let mut predicate_aliases = FxHashMap::default();
        if !self.predicate_aliases.is_empty() && !other.predicate_aliases.is_empty() {
            for (k, pa) in &self.predicate_aliases {
                if let Some(pb) = other.predicate_aliases.get(k)
                    && pa == pb
                {
                    predicate_aliases.insert(*k, pa.clone());
                }
            }
        }
        let regex_last_index_set: FxHashSet<BindingId> =
            if self.regex_last_index_set.is_empty() || other.regex_last_index_set.is_empty() {
                FxHashSet::default()
            } else {
                self.regex_last_index_set
                    .intersection(&other.regex_last_index_set)
                    .copied()
                    .collect()
            };
        let map_has_facts = if self.map_has_facts.is_empty() || other.map_has_facts.is_empty() {
            FxHashSet::default()
        } else {
            self.map_has_facts
                .intersection(&other.map_has_facts)
                .cloned()
                .collect()
        };
        let heap = if Arc::ptr_eq(&self.heap, &other.heap) {
            Arc::clone(&self.heap)
        } else {
            Arc::new(self.heap.join(&other.heap, store))
        };
        let super_initialized = match (self.super_initialized, other.super_initialized) {
            (Some(a), Some(b)) => Some(a && b),
            (Some(a), None) => Some(a),
            (None, Some(b)) => Some(b),
            (None, None) => None,
        };
        FlowEnv {
            bindings,
            bind_rev,
            this_rev: self.this_rev.max(other.this_rev),
            path_narrowings,
            path_aliases,
            path_upper_bounds,
            len_equiv: if self.len_equiv.is_empty() || other.len_equiv.is_empty() {
                Vec::new()
            } else {
                self.len_equiv
                    .iter()
                    .filter(|p| other.len_equiv.contains(p))
                    .cloned()
                    .collect()
            },
            flag_implications,
            predicate_aliases,
            regex_last_index_set,
            map_has_facts,
            heap,
            terminated,
            super_initialized,
        }
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn join_loop_backedge(&mut self, entry: &FlowEnv, back: &FlowEnv) -> FlowEnv {
        self.join_loop_backedge_mode(entry, back, true)
    }

    pub(super) fn join_loop_backedge_mode(
        &mut self,
        entry: &FlowEnv,
        back: &FlowEnv,
        use_thresholds: bool,
    ) -> FlowEnv {
        if back.terminated {
            return entry.clone();
        }
        let len = entry.bindings.len().min(back.bindings.len());
        let mut bindings = Vec::with_capacity(len);
        let mut bind_rev = Vec::with_capacity(len);
        for i in 0..len {
            let a = entry.bindings[i];
            let b = back.bindings[i];
            let joined = if a == b || b == TypeStore::NEVER {
                a
            } else if a == TypeStore::NEVER {
                b
            } else if let (Some(na), Some(nb)) =
                (self.store.as_num_domain(a), self.store.as_num_domain(b))
            {
                let thresholds = if use_thresholds {
                    self.loop_thresholds.as_slice()
                } else {
                    &[]
                };
                let widened_nd = na.widen_with_thresholds(&nb, thresholds);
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
        let mut path_narrowings = FxHashMap::default();
        if !entry.path_narrowings.is_empty() && !back.path_narrowings.is_empty() {
            for (k, &va) in &entry.path_narrowings {
                if let Some(&vb) = back.path_narrowings.get(k) {
                    let joined = if va == vb {
                        va
                    } else {
                        self.store.union([va, vb])
                    };
                    path_narrowings.insert(k.clone(), joined);
                }
            }
        }
        let mut path_aliases = FxHashMap::default();
        if !entry.path_aliases.is_empty() && !back.path_aliases.is_empty() {
            for (k, pa) in &entry.path_aliases {
                if let Some(pb) = back.path_aliases.get(k)
                    && pa == pb
                {
                    path_aliases.insert(*k, pa.clone());
                }
            }
        }
        let mut flag_implications = Vec::new();
        if !entry.flag_implications.is_empty() && !back.flag_implications.is_empty() {
            for imp in &entry.flag_implications {
                if back.flag_implications.contains(imp) {
                    flag_implications.push(imp.clone());
                }
            }
        }
        let mut predicate_aliases = FxHashMap::default();
        if !entry.predicate_aliases.is_empty() && !back.predicate_aliases.is_empty() {
            for (k, pa) in &entry.predicate_aliases {
                if let Some(pb) = back.predicate_aliases.get(k)
                    && pa == pb
                {
                    predicate_aliases.insert(*k, pa.clone());
                }
            }
        }
        let regex_last_index_set: FxHashSet<BindingId> =
            if entry.regex_last_index_set.is_empty() || back.regex_last_index_set.is_empty() {
                FxHashSet::default()
            } else {
                entry
                    .regex_last_index_set
                    .intersection(&back.regex_last_index_set)
                    .copied()
                    .collect()
            };
        let map_has_facts = if entry.map_has_facts.is_empty() || back.map_has_facts.is_empty() {
            FxHashSet::default()
        } else {
            entry
                .map_has_facts
                .intersection(&back.map_has_facts)
                .cloned()
                .collect()
        };
        let heap = if Arc::ptr_eq(&entry.heap, &back.heap) {
            Arc::clone(&entry.heap)
        } else {
            Arc::new(entry.heap.join_loop_backedge(
                &back.heap,
                &mut self.store,
                if use_thresholds {
                    self.loop_thresholds.as_slice()
                } else {
                    &[]
                },
            ))
        };
        let path_upper_bounds =
            if entry.path_upper_bounds.is_empty() || back.path_upper_bounds.is_empty() {
                Vec::new()
            } else {
                entry
                    .path_upper_bounds
                    .iter()
                    .filter_map(|u| {
                        let matched = back.path_upper_bounds.iter().find(|b| {
                            b.var == u.var && b.arr_path == u.arr_path && b.root_rev == u.root_rev
                        })?;
                        let mut kept = u.clone();
                        kept.var_rev = bind_rev
                            .get(u.var.0 as usize)
                            .copied()
                            .unwrap_or(matched.var_rev);
                        Some(kept)
                    })
                    .collect()
            };
        FlowEnv {
            bindings,
            bind_rev,
            this_rev: entry.this_rev.max(back.this_rev),
            path_narrowings,
            path_aliases,
            path_upper_bounds,
            len_equiv: if entry.len_equiv.is_empty() || back.len_equiv.is_empty() {
                Vec::new()
            } else {
                entry
                    .len_equiv
                    .iter()
                    .filter(|p| back.len_equiv.contains(p))
                    .cloned()
                    .collect()
            },
            flag_implications,
            predicate_aliases,
            regex_last_index_set,
            map_has_facts,
            heap,
            terminated: false,
            super_initialized: entry.super_initialized,
        }
    }
}
