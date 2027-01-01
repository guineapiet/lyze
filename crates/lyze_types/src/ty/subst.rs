use rustc_hash::FxHashMap;

use super::{FnSig, ParamTy, Ty, TypeId, TypeStore};

impl TypeStore {
    #[inline]
    pub fn contains_type_param(&self, id: TypeId) -> bool {
        self.has_type_param[id.0 as usize]
    }

    pub fn has_free_type_param(&self, id: TypeId) -> bool {
        if !self.contains_type_param(id) {
            return false;
        }
        let mut memo = FxHashMap::default();
        self.has_free_type_param_inner(id, 0, 0, &mut memo)
    }

    fn has_free_type_param_inner(
        &self,
        id: TypeId,
        depth: usize,
        bound_mask: u64,
        memo: &mut FxHashMap<(TypeId, u64), bool>,
    ) -> bool {
        if depth > 8 || !self.contains_type_param(id) {
            return false;
        }
        if let Some(&cached) = memo.get(&(id, bound_mask)) {
            return cached;
        }
        memo.insert((id, bound_mask), false);
        let res =
            match self.get(id) {
                Ty::TypeParam(i) => !(*i < 64 && (bound_mask & (1u64 << i)) != 0),
                Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
                    self.has_free_type_param_inner(*e, depth + 1, bound_mask, memo)
                }
                Ty::Map(k, v) => {
                    self.has_free_type_param_inner(*k, depth + 1, bound_mask, memo)
                        || self.has_free_type_param_inner(*v, depth + 1, bound_mask, memo)
                }
                Ty::Tuple(ts) | Ty::Union(ts) => ts
                    .iter()
                    .any(|&t| self.has_free_type_param_inner(t, depth + 1, bound_mask, memo)),
                Ty::Object(o) => {
                    if o.nominal.is_some_and(|n| {
                        self.is_stdlib_nominal(n) && self.nominal_name(n) != "ReadonlyArray"
                    }) {
                        false
                    } else {
                        o.properties.iter().any(|p| {
                            self.has_free_type_param_inner(p.ty, depth + 1, bound_mask, memo)
                        }) || o.string_index.is_some_and(|idx| {
                            self.has_free_type_param_inner(idx, depth + 1, bound_mask, memo)
                        }) || o.number_index.is_some_and(|idx| {
                            self.has_free_type_param_inner(idx, depth + 1, bound_mask, memo)
                        })
                    }
                }
                Ty::Callable(c) => {
                    let sig_has_free = |s: &FnSig, memo: &mut FxHashMap<(TypeId, u64), bool>| {
                        let inner_mask = if s.tp_count > 0 {
                            bound_mask | Self::tp_bound_mask(s.tp_base, s.tp_count)
                        } else {
                            bound_mask
                        };
                        s.params.iter().any(|p| {
                            self.has_free_type_param_inner(p.ty, depth + 1, inner_mask, memo)
                        }) || s.rest_param.is_some_and(|r| {
                            self.has_free_type_param_inner(r, depth + 1, inner_mask, memo)
                        }) || self.has_free_type_param_inner(s.ret, depth + 1, inner_mask, memo)
                            || s.this_ty.is_some_and(|t| {
                                self.has_free_type_param_inner(t, depth + 1, inner_mask, memo)
                            })
                            || s.type_predicate.and_then(|(_, t, _)| t).is_some_and(|t| {
                                self.has_free_type_param_inner(t, depth + 1, inner_mask, memo)
                            })
                    };
                    c.call_sigs.iter().any(|s| sig_has_free(s, memo))
                        || c.ctor_sigs.iter().any(|s| sig_has_free(s, memo))
                        || c.static_props.iter().any(|p| {
                            self.has_free_type_param_inner(p.ty, depth + 1, bound_mask, memo)
                        })
                        || c.prototype_ty.is_some_and(|p| {
                            self.has_free_type_param_inner(p, depth + 1, bound_mask, memo)
                        })
                }
                _ => false,
            };
        memo.insert((id, bound_mask), res);
        res
    }

    pub fn sig_has_type_param(&self, sig: &FnSig) -> bool {
        sig.params.iter().any(|p| self.contains_type_param(p.ty))
            || sig.rest_param.is_some_and(|r| self.contains_type_param(r))
            || self.contains_type_param(sig.ret)
            || sig.this_ty.is_some_and(|t| self.contains_type_param(t))
            || sig
                .type_predicate
                .and_then(|(_, t, _)| t)
                .is_some_and(|t| self.contains_type_param(t))
    }

    pub fn substitute_fn_sig(&mut self, sig: &FnSig, subst: &[Option<TypeId>]) -> FnSig {
        let mut memo = FxHashMap::default();
        self.substitute_fn_sig_inner(sig, subst, 0, 0, &mut memo)
    }

    pub fn unify_type_param(
        &mut self,
        pattern: TypeId,
        actual: TypeId,
        subst: &mut Vec<Option<TypeId>>,
    ) {
        self.unify_type_param_inner(pattern, actual, subst, 0, true);
    }

    pub fn unify_type_param_widen(
        &mut self,
        pattern: TypeId,
        actual: TypeId,
        subst: &mut Vec<Option<TypeId>>,
    ) {
        self.unify_type_param_inner(pattern, actual, subst, 0, false);
    }

    fn unify_type_param_inner(
        &mut self,
        pattern: TypeId,
        actual: TypeId,
        subst: &mut Vec<Option<TypeId>>,
        depth: usize,
        allow_literals: bool,
    ) {
        if depth > 8 {
            return;
        }
        match (self.get(pattern).clone(), self.get(actual).clone()) {
            (Ty::TypeParam(i), actual_ty) => {
                if matches!(actual_ty, Ty::Never) {
                    return;
                }
                let bound = if !allow_literals && depth == 0 {
                    match actual_ty {
                        Ty::NumberLiteral(_) => TypeStore::NUMBER,
                        Ty::StringLiteral(_) => TypeStore::STRING,
                        Ty::BoolLiteral(_) => TypeStore::BOOLEAN,
                        _ => actual,
                    }
                } else {
                    actual
                };
                let idx = i as usize;
                if subst.len() <= idx {
                    subst.resize(idx + 1, None);
                }
                subst[idx] = match subst[idx] {
                    None => Some(bound),
                    Some(prev) if prev == bound => Some(prev),
                    Some(prev) => {
                        if let Ty::TypeParam(prev_i) = self.get(prev).clone()
                            && prev_i != i
                            && !matches!(actual_ty, Ty::TypeParam(_))
                        {
                            let p_idx = prev_i as usize;
                            if subst.len() <= p_idx {
                                subst.resize(p_idx + 1, None);
                            }
                            subst[p_idx] = match subst[p_idx] {
                                None => Some(bound),
                                Some(pp) if pp == bound => Some(pp),
                                Some(pp) => Some(self.union([pp, bound])),
                            };
                            Some(prev)
                        } else if let Ty::TypeParam(act_i) = actual_ty
                            && act_i != i
                            && !matches!(self.get(prev), Ty::TypeParam(_))
                        {
                            let a_idx = act_i as usize;
                            if subst.len() <= a_idx {
                                subst.resize(a_idx + 1, None);
                            }
                            subst[a_idx] = match subst[a_idx] {
                                None => Some(prev),
                                Some(ap) if ap == prev => Some(ap),
                                Some(ap) => Some(self.union([ap, prev])),
                            };
                            Some(prev)
                        } else {
                            Some(self.union([prev, bound]))
                        }
                    }
                };
            }
            (Ty::Array(pe), Ty::Array(ae)) => {
                self.unify_type_param_inner(pe, ae, subst, depth + 1, allow_literals);
            }
            (Ty::Object(po), Ty::Object(ao))
                if po
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && ao
                        .nominal
                        .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let (Some(pe), Some(ae)) = (po.number_index, ao.number_index) =>
            {
                self.unify_type_param_inner(pe, ae, subst, depth + 1, allow_literals);
            }
            (Ty::Object(po), Ty::Array(ae))
                if po
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let Some(pe) = po.number_index =>
            {
                self.unify_type_param_inner(pe, ae, subst, depth + 1, allow_literals);
            }
            (Ty::Array(pe), Ty::Object(ao))
                if ao
                    .nominal
                    .is_some_and(|n| self.nominal_name(n) == "ReadonlyArray")
                    && let Some(ae) = ao.number_index =>
            {
                self.unify_type_param_inner(pe, ae, subst, depth + 1, allow_literals);
            }
            (Ty::Promise(pi), Ty::Promise(ai)) => {
                self.unify_type_param_inner(pi, ai, subst, depth + 1, allow_literals);
            }
            (Ty::Set(pe), Ty::Set(ae)) => {
                self.unify_type_param_inner(pe, ae, subst, depth + 1, allow_literals);
            }
            (Ty::Map(pk, pv), Ty::Map(ak, av)) => {
                self.unify_type_param_inner(pk, ak, subst, depth + 1, allow_literals);
                self.unify_type_param_inner(pv, av, subst, depth + 1, allow_literals);
            }
            (Ty::Tuple(ps), Ty::Tuple(acs)) => {
                for (p, a) in ps.into_iter().zip(acs) {
                    self.unify_type_param_inner(p, a, subst, depth + 1, allow_literals);
                }
            }
            (Ty::Tuple(ps), Ty::Array(ae)) => {
                for p in ps {
                    self.unify_type_param_inner(p, ae, subst, depth + 1, allow_literals);
                }
            }
            (Ty::Object(po), _)
                if po.nominal.is_none()
                    && let Some((pat_elem, false)) = self.extract_iterable_target_elem(&po)
                    && let Some(act_elem) = self.iterable_elem_ty(actual) =>
            {
                let clean_pat = match self.get(pat_elem) {
                    Ty::Union(ms) if ms.len() == 2 && ms.contains(&TypeStore::UNDEFINED) => ms
                        .iter()
                        .copied()
                        .find(|&m| m != TypeStore::UNDEFINED)
                        .unwrap_or(pat_elem),
                    _ => pat_elem,
                };
                self.unify_type_param_inner(clean_pat, act_elem, subst, depth + 1, allow_literals);
            }
            (Ty::Object(po), _)
                if po.nominal.is_none()
                    && let Some(pe) = po.number_index =>
            {
                let act_elem = match self.get(actual).clone() {
                    Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => {
                        Some(TypeStore::STRING)
                    }
                    Ty::Array(ae) => Some(ae),
                    Ty::Tuple(ts) => {
                        if ts.is_empty() {
                            None
                        } else {
                            Some(self.union(ts))
                        }
                    }
                    Ty::Object(ao) => ao.number_index.or_else(|| {
                        ao.nominal.and_then(|n| {
                            crate::ty::iter::typed_array_elem_ty_for_name_ro(self.nominal_name(n))
                        })
                    }),
                    _ => None,
                };
                if let Some(ae) = act_elem {
                    self.unify_type_param_inner(pe, ae, subst, depth + 1, allow_literals);
                }
            }
            (Ty::Object(po), Ty::Object(ao)) => {
                for pp in &po.properties {
                    if let Some(ap) = ao.properties.iter().find(|p| p.name == pp.name) {
                        self.unify_type_param_inner(pp.ty, ap.ty, subst, depth + 1, allow_literals);
                    }
                }
            }
            (Ty::Callable(pc), Ty::Callable(ac)) => {
                if let (Some(psig), Some(asig)) = (pc.call_sigs.first(), ac.call_sigs.first()) {
                    for (pp, ap) in psig.params.iter().zip(asig.params.iter()) {
                        self.unify_type_param_inner(pp.ty, ap.ty, subst, depth + 1, allow_literals);
                    }
                    self.unify_type_param_inner(
                        psig.ret,
                        asig.ret,
                        subst,
                        depth + 1,
                        allow_literals,
                    );
                }
                for pp in &pc.static_props {
                    if let Some(ap) = ac.static_props.iter().find(|p| p.name == pp.name) {
                        self.unify_type_param_inner(pp.ty, ap.ty, subst, depth + 1, allow_literals);
                    }
                }
            }
            (Ty::Union(pms), Ty::Union(ams)) => {
                let non_matching: Vec<TypeId> = ams
                    .iter()
                    .copied()
                    .filter(|&am| {
                        let am_ty = self.get(am);
                        !pms.iter()
                            .any(|&pm| !self.contains_type_param(pm) && self.get(pm) == am_ty)
                    })
                    .collect();
                for pm in pms {
                    if self.contains_type_param(pm) {
                        for &am in &non_matching {
                            self.unify_type_param_inner(pm, am, subst, depth + 1, allow_literals);
                        }
                    }
                }
            }
            (Ty::Union(pms), _) => {
                for pm in pms {
                    if self.contains_type_param(pm) {
                        self.unify_type_param_inner(pm, actual, subst, depth + 1, allow_literals);
                    }
                }
            }
            (_, Ty::Union(ams)) => {
                for am in ams {
                    if !matches!(self.get(am), Ty::Never) {
                        self.unify_type_param_inner(pattern, am, subst, depth + 1, allow_literals);
                    }
                }
            }
            _ => {}
        }
    }

    pub fn substitute_type_params(&mut self, id: TypeId, subst: &[Option<TypeId>]) -> TypeId {
        if !self.contains_type_param(id) {
            return id;
        }
        let mut memo = FxHashMap::default();
        self.substitute_type_params_inner(id, subst, 0, 0, &mut memo)
    }

    fn tp_bound_mask(base: u8, count: u8) -> u64 {
        let mut mask = 0u64;
        for offset in 0..count {
            let idx = base.saturating_add(offset);
            if idx < 64 {
                mask |= 1u64 << idx;
            }
        }
        mask
    }

    fn substitute_type_params_inner(
        &mut self,
        id: TypeId,
        subst: &[Option<TypeId>],
        depth: usize,
        bound_mask: u64,
        memo: &mut FxHashMap<(TypeId, u64), TypeId>,
    ) -> TypeId {
        if depth > 8 {
            return Self::DYNAMIC_UNRESOLVED;
        }
        if !self.contains_type_param(id) {
            return id;
        }
        if let Some(&cached) = memo.get(&(id, bound_mask)) {
            return cached;
        }
        memo.insert((id, bound_mask), id);
        let out = match self.get(id).clone() {
            Ty::TypeParam(i) => {
                if i < 64 && (bound_mask & (1u64 << i)) != 0 {
                    id
                } else {
                    subst
                        .get(i as usize)
                        .and_then(|v| *v)
                        .unwrap_or(Self::DYNAMIC_UNRESOLVED)
                }
            }
            Ty::Array(e) => {
                let ne = self.substitute_type_params_inner(e, subst, depth + 1, bound_mask, memo);
                self.array(ne)
            }
            Ty::Promise(e) => {
                let ne = self.substitute_type_params_inner(e, subst, depth + 1, bound_mask, memo);
                self.promise(ne)
            }
            Ty::Set(e) => {
                let ne = self.substitute_type_params_inner(e, subst, depth + 1, bound_mask, memo);
                self.intern(Ty::Set(ne))
            }
            Ty::Map(k, v) => {
                let nk = self.substitute_type_params_inner(k, subst, depth + 1, bound_mask, memo);
                let nv = self.substitute_type_params_inner(v, subst, depth + 1, bound_mask, memo);
                self.intern(Ty::Map(nk, nv))
            }
            Ty::Tuple(items) => {
                let next: Vec<TypeId> = items
                    .into_iter()
                    .map(|i| {
                        self.substitute_type_params_inner(i, subst, depth + 1, bound_mask, memo)
                    })
                    .collect();
                self.intern(Ty::Tuple(next))
            }
            Ty::Union(items) => {
                let next: Vec<TypeId> = items
                    .into_iter()
                    .map(|i| {
                        self.substitute_type_params_inner(i, subst, depth + 1, bound_mask, memo)
                    })
                    .collect();
                self.union(next)
            }
            Ty::Callable(mut c) => {
                let mut changed = false;
                let next_call: Vec<FnSig> = c
                    .call_sigs
                    .iter()
                    .map(|s| self.substitute_fn_sig_inner(s, subst, depth + 1, bound_mask, memo))
                    .collect();
                if next_call != c.call_sigs {
                    c.call_sigs = next_call;
                    changed = true;
                }
                let next_ctor: Vec<FnSig> = c
                    .ctor_sigs
                    .iter()
                    .map(|s| self.substitute_fn_sig_inner(s, subst, depth + 1, bound_mask, memo))
                    .collect();
                if next_ctor != c.ctor_sigs {
                    c.ctor_sigs = next_ctor;
                    changed = true;
                }
                for p in &mut c.static_props {
                    let np =
                        self.substitute_type_params_inner(p.ty, subst, depth + 1, bound_mask, memo);
                    if np != p.ty {
                        p.ty = np;
                        changed = true;
                    }
                }
                if let Some(proto) = c.prototype_ty {
                    let np = self.substitute_type_params_inner(
                        proto,
                        subst,
                        depth + 1,
                        bound_mask,
                        memo,
                    );
                    if np != proto {
                        c.prototype_ty = Some(np);
                        changed = true;
                    }
                }
                if changed {
                    self.intern(Ty::Callable(c))
                } else {
                    id
                }
            }
            Ty::Object(mut obj) => {
                if obj.nominal.is_some_and(|n| {
                    self.is_stdlib_nominal(n) && self.nominal_name(n) != "ReadonlyArray"
                }) {
                    return id;
                }
                let mut changed = false;
                for p in &mut obj.properties {
                    let np =
                        self.substitute_type_params_inner(p.ty, subst, depth + 1, bound_mask, memo);
                    if np != p.ty {
                        p.ty = np;
                        changed = true;
                    }
                }
                if let Some(idx) = obj.string_index {
                    let ni =
                        self.substitute_type_params_inner(idx, subst, depth + 1, bound_mask, memo);
                    if ni != idx {
                        obj.string_index = Some(ni);
                        changed = true;
                    }
                }
                if let Some(idx) = obj.number_index {
                    let ni =
                        self.substitute_type_params_inner(idx, subst, depth + 1, bound_mask, memo);
                    if ni != idx {
                        obj.number_index = Some(ni);
                        changed = true;
                    }
                }
                if changed {
                    self.intern(Ty::Object(obj))
                } else {
                    id
                }
            }
            _ => id,
        };
        memo.insert((id, bound_mask), out);
        out
    }

    fn substitute_fn_sig_inner(
        &mut self,
        sig: &FnSig,
        subst: &[Option<TypeId>],
        depth: usize,
        bound_mask: u64,
        memo: &mut FxHashMap<(TypeId, u64), TypeId>,
    ) -> FnSig {
        let inner_mask = if depth > 0 && sig.tp_count > 0 {
            bound_mask | Self::tp_bound_mask(sig.tp_base, sig.tp_count)
        } else {
            bound_mask
        };
        let params = sig
            .params
            .iter()
            .map(|p| ParamTy {
                name: p.name.clone(),
                ty: self.substitute_type_params_inner(p.ty, subst, depth, inner_mask, memo),
                optional: p.optional,
            })
            .collect();
        let rest_param = sig
            .rest_param
            .map(|r| self.substitute_type_params_inner(r, subst, depth, inner_mask, memo));
        let ret = self.substitute_type_params_inner(sig.ret, subst, depth, inner_mask, memo);
        let this_ty = sig
            .this_ty
            .map(|t| self.substitute_type_params_inner(t, subst, depth, inner_mask, memo));
        let summary = if depth > 0
            && let Some(sum) = sig.summary.as_deref()
        {
            let mut changed = false;
            let mut new_nodes = Vec::new();
            for (i, n) in sum.nodes.iter().enumerate() {
                if let crate::summary::SymNode::Const(exp_ty) = n
                    && let Some(replaced) = self.subst_exported_ty_params(exp_ty, subst, inner_mask)
                {
                    if !changed {
                        new_nodes = sum.nodes[..i].to_vec();
                        changed = true;
                    }
                    new_nodes.push(crate::summary::SymNode::Const(replaced));
                } else if changed {
                    new_nodes.push(n.clone());
                }
            }
            if changed {
                let mut cloned = sum.clone();
                cloned.nodes = new_nodes;
                Some(std::sync::Arc::new(cloned))
            } else {
                sig.summary.clone()
            }
        } else {
            sig.summary.clone()
        };
        FnSig {
            params,
            rest_param,
            ret,
            throws: sig.throws.clone(),
            ambient_throws: sig.ambient_throws.clone(),
            rejects: sig.rejects.clone(),
            summary,
            arity: sig.arity,
            call_kind: sig.call_kind,
            this_ty,
            returns_this: sig.returns_this,
            type_predicate: sig.type_predicate.map(|(idx, ty, asserts)| {
                (
                    idx,
                    ty.map(|t| {
                        self.substitute_type_params_inner(t, subst, depth, inner_mask, memo)
                    }),
                    asserts,
                )
            }),
            tp_base: if depth == 0 { 0 } else { sig.tp_base },
            tp_count: if depth == 0 { 0 } else { sig.tp_count },
        }
    }

    pub fn contextual_generic_param_hint(
        &mut self,
        pat: TypeId,
        subst: &[Option<TypeId>],
        depth: u8,
    ) -> Option<TypeId> {
        if depth > 4 {
            return None;
        }
        if !self.contains_type_param(pat) {
            return Some(pat);
        }
        match self.get(pat).clone() {
            Ty::TypeParam(idx) => {
                if let Some(Some(t)) = subst.get(idx as usize) {
                    Some(*t)
                } else if depth == 0 {
                    None
                } else {
                    Some(Self::UNKNOWN)
                }
            }
            Ty::Tuple(slots) => {
                let mapped: Vec<TypeId> = slots
                    .into_iter()
                    .map(|s| {
                        self.contextual_generic_param_hint(s, subst, depth + 1)
                            .unwrap_or(Self::UNKNOWN)
                    })
                    .collect();
                Some(self.intern(Ty::Tuple(mapped)))
            }
            Ty::Object(obj) if obj.nominal.is_none() => {
                if let Some((elem, is_async)) = self.extract_iterable_target_elem(&obj) {
                    let mapped = self
                        .contextual_generic_param_hint(elem, subst, depth + 1)
                        .unwrap_or(Self::UNKNOWN);
                    return Some(if is_async {
                        self.make_async_iterable(mapped)
                    } else {
                        self.make_iterable(mapped)
                    });
                }
                let mut obj = obj;
                for p in &mut obj.properties {
                    p.ty = self
                        .contextual_generic_param_hint(p.ty, subst, depth + 1)
                        .unwrap_or(Self::UNKNOWN);
                }
                Some(self.intern(Ty::Object(obj)))
            }
            Ty::Union(members) => {
                let mapped: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| {
                        self.contextual_generic_param_hint(m, subst, depth + 1)
                            .unwrap_or(Self::UNKNOWN)
                    })
                    .collect();
                Some(self.union(mapped))
            }
            _ => {
                if subst.is_empty() {
                    None
                } else {
                    Some(self.substitute_type_params(pat, subst))
                }
            }
        }
    }

    pub fn substitute_summary_const_type_params(
        &self,
        sum: &crate::summary::ExportedFnSummary,
        subst: &[Option<TypeId>],
    ) -> Option<crate::summary::ExportedFnSummary> {
        let mut changed = false;
        let mut new_nodes = Vec::new();
        for (i, n) in sum.nodes.iter().enumerate() {
            if let crate::summary::SymNode::Const(exp_ty) = n
                && let Some(replaced) = self.subst_exported_ty_params(exp_ty, subst, 0)
            {
                if !changed {
                    new_nodes = sum.nodes[..i].to_vec();
                    changed = true;
                }
                new_nodes.push(crate::summary::SymNode::Const(replaced));
            } else if changed {
                new_nodes.push(n.clone());
            }
        }
        if changed {
            let mut cloned = sum.clone();
            cloned.nodes = new_nodes;
            Some(cloned)
        } else {
            None
        }
    }

    fn subst_exported_ty_params(
        &self,
        ty: &super::ExportedTy,
        subst: &[Option<TypeId>],
        bound_mask: u64,
    ) -> Option<super::ExportedTy> {
        use super::ExportedTy;
        match ty {
            ExportedTy::TypeParam(idx) => {
                if *idx < 64 && (bound_mask & (1u64 << idx)) != 0 {
                    None
                } else {
                    let sub_ty = subst.get(*idx as usize).and_then(|v| *v)?;
                    Some(super::export_ty(self, sub_ty))
                }
            }
            ExportedTy::Array(e) => self
                .subst_exported_ty_params(e, subst, bound_mask)
                .map(|ne| ExportedTy::Array(Box::new(ne))),
            ExportedTy::Tuple(ts) => {
                let mut changed = false;
                let nts: Vec<ExportedTy> = ts
                    .iter()
                    .map(|t| {
                        if let Some(nt) = self.subst_exported_ty_params(t, subst, bound_mask) {
                            changed = true;
                            nt
                        } else {
                            t.clone()
                        }
                    })
                    .collect();
                if changed {
                    Some(ExportedTy::Tuple(nts))
                } else {
                    None
                }
            }
            ExportedTy::Object(o) => {
                let mut changed = false;
                let mut out = o.clone();
                for p in &mut out.properties {
                    if let Some(np) = self.subst_exported_ty_params(&p.ty, subst, bound_mask) {
                        p.ty = np;
                        changed = true;
                    }
                }
                if changed {
                    Some(ExportedTy::Object(out))
                } else {
                    None
                }
            }
            ExportedTy::Callable(c) => {
                let mut changed = false;
                let mut out = c.clone();
                for s in &mut out.call_sigs {
                    let inner_mask = if s.tp_count > 0 {
                        bound_mask | Self::tp_bound_mask(s.tp_base, s.tp_count)
                    } else {
                        bound_mask
                    };
                    for p in &mut s.params {
                        if let Some(np) = self.subst_exported_ty_params(&p.ty, subst, inner_mask) {
                            p.ty = np;
                            changed = true;
                        }
                    }
                    if let Some(r) = s.rest_param.as_deref_mut()
                        && let Some(nr) = self.subst_exported_ty_params(r, subst, inner_mask)
                    {
                        *r = nr;
                        changed = true;
                    }
                    if let Some(nr) = self.subst_exported_ty_params(&s.ret, subst, inner_mask) {
                        *s.ret = nr;
                        changed = true;
                    }
                }
                if changed {
                    Some(ExportedTy::Callable(out))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}
