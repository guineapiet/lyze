use super::{FnSig, ParamTy, Ty, TypeId, TypeStore};

impl TypeStore {
    #[inline]
    pub fn contains_type_param(&self, id: TypeId) -> bool {
        self.has_type_param[id.0 as usize]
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
        self.substitute_fn_sig_inner(sig, subst, 0)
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
                if matches!(actual_ty, Ty::Never | Ty::Unknown) {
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
                    Some(prev) => Some(self.union([prev, bound])),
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
        self.substitute_type_params_inner(id, subst, 0)
    }

    fn substitute_type_params_inner(
        &mut self,
        id: TypeId,
        subst: &[Option<TypeId>],
        depth: usize,
    ) -> TypeId {
        if depth > 12 {
            return Self::DYNAMIC_UNRESOLVED;
        }
        if !self.contains_type_param(id) {
            return id;
        }
        match self.get(id).clone() {
            Ty::TypeParam(i) => subst
                .get(i as usize)
                .and_then(|v| *v)
                .unwrap_or(Self::DYNAMIC_UNRESOLVED),
            Ty::Array(e) => {
                let ne = self.substitute_type_params_inner(e, subst, depth + 1);
                self.array(ne)
            }
            Ty::Promise(e) => {
                let ne = self.substitute_type_params_inner(e, subst, depth + 1);
                self.promise(ne)
            }
            Ty::Set(e) => {
                let ne = self.substitute_type_params_inner(e, subst, depth + 1);
                self.intern(Ty::Set(ne))
            }
            Ty::Map(k, v) => {
                let nk = self.substitute_type_params_inner(k, subst, depth + 1);
                let nv = self.substitute_type_params_inner(v, subst, depth + 1);
                self.intern(Ty::Map(nk, nv))
            }
            Ty::Tuple(items) => {
                let next: Vec<TypeId> = items
                    .into_iter()
                    .map(|i| self.substitute_type_params_inner(i, subst, depth + 1))
                    .collect();
                self.intern(Ty::Tuple(next))
            }
            Ty::Union(items) => {
                let next: Vec<TypeId> = items
                    .into_iter()
                    .map(|i| self.substitute_type_params_inner(i, subst, depth + 1))
                    .collect();
                self.union(next)
            }
            Ty::Callable(mut c) => {
                let mut changed = false;
                let next_call: Vec<FnSig> = c
                    .call_sigs
                    .iter()
                    .map(|s| self.substitute_fn_sig_inner(s, subst, depth + 1))
                    .collect();
                if next_call != c.call_sigs {
                    c.call_sigs = next_call;
                    changed = true;
                }
                let next_ctor: Vec<FnSig> = c
                    .ctor_sigs
                    .iter()
                    .map(|s| self.substitute_fn_sig_inner(s, subst, depth + 1))
                    .collect();
                if next_ctor != c.ctor_sigs {
                    c.ctor_sigs = next_ctor;
                    changed = true;
                }
                for p in &mut c.static_props {
                    let np = self.substitute_type_params_inner(p.ty, subst, depth + 1);
                    if np != p.ty {
                        p.ty = np;
                        changed = true;
                    }
                }
                if let Some(proto) = c.prototype_ty {
                    let np = self.substitute_type_params_inner(proto, subst, depth + 1);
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
                let mut changed = false;
                for p in &mut obj.properties {
                    let np = self.substitute_type_params_inner(p.ty, subst, depth + 1);
                    if np != p.ty {
                        p.ty = np;
                        changed = true;
                    }
                }
                if let Some(idx) = obj.string_index {
                    let ni = self.substitute_type_params_inner(idx, subst, depth + 1);
                    if ni != idx {
                        obj.string_index = Some(ni);
                        changed = true;
                    }
                }
                if let Some(idx) = obj.number_index {
                    let ni = self.substitute_type_params_inner(idx, subst, depth + 1);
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
        }
    }

    fn substitute_fn_sig_inner(
        &mut self,
        sig: &FnSig,
        subst: &[Option<TypeId>],
        depth: usize,
    ) -> FnSig {
        let params = sig
            .params
            .iter()
            .map(|p| ParamTy {
                name: p.name.clone(),
                ty: self.substitute_type_params_inner(p.ty, subst, depth),
                optional: p.optional,
            })
            .collect();
        let rest_param = sig
            .rest_param
            .map(|r| self.substitute_type_params_inner(r, subst, depth));
        let ret = self.substitute_type_params_inner(sig.ret, subst, depth);
        let this_ty = sig
            .this_ty
            .map(|t| self.substitute_type_params_inner(t, subst, depth));
        let summary = if ret != sig.ret {
            None
        } else {
            sig.summary.clone()
        };
        FnSig {
            params,
            rest_param,
            ret,
            throws: sig.throws.clone(),
            rejects: sig.rejects.clone(),
            summary,
            arity: sig.arity,
            call_kind: sig.call_kind,
            this_ty,
            returns_this: sig.returns_this,
            type_predicate: sig.type_predicate.map(|(idx, ty, asserts)| {
                (
                    idx,
                    ty.map(|t| self.substitute_type_params_inner(t, subst, depth)),
                    asserts,
                )
            }),
        }
    }
}
