use super::{FnSig, ParamTy, Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn contains_type_param(&self, id: TypeId) -> bool {
        self.contains_type_param_inner(id, 0)
    }

    fn contains_type_param_inner(&self, id: TypeId, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        match self.get(id) {
            Ty::TypeParam(_) => true,
            Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
                self.contains_type_param_inner(*e, depth + 1)
            }
            Ty::Map(k, v) => {
                self.contains_type_param_inner(*k, depth + 1)
                    || self.contains_type_param_inner(*v, depth + 1)
            }
            Ty::Tuple(items) | Ty::Union(items) => items
                .iter()
                .any(|&i| self.contains_type_param_inner(i, depth + 1)),
            Ty::Callable(c) => {
                c.call_sigs
                    .iter()
                    .any(|s| self.sig_has_type_param(s, depth + 1))
                    || c.ctor_sigs
                        .iter()
                        .any(|s| self.sig_has_type_param(s, depth + 1))
                    || c.static_props
                        .iter()
                        .any(|p| self.contains_type_param_inner(p.ty, depth + 1))
                    || c.prototype_ty
                        .is_some_and(|t| self.contains_type_param_inner(t, depth + 1))
            }
            Ty::Object(obj) => {
                obj.properties
                    .iter()
                    .any(|p| self.contains_type_param_inner(p.ty, depth + 1))
                    || obj
                        .string_index
                        .is_some_and(|i| self.contains_type_param_inner(i, depth + 1))
                    || obj
                        .number_index
                        .is_some_and(|i| self.contains_type_param_inner(i, depth + 1))
            }
            _ => false,
        }
    }

    pub fn sig_has_type_param(&self, sig: &FnSig, depth: usize) -> bool {
        if depth > 12 {
            return false;
        }
        sig.params
            .iter()
            .any(|p| self.contains_type_param_inner(p.ty, depth + 1))
            || sig
                .rest_param
                .is_some_and(|r| self.contains_type_param_inner(r, depth + 1))
            || self.contains_type_param_inner(sig.ret, depth + 1)
    }

    pub fn unify_type_param(
        &self,
        pattern: TypeId,
        actual: TypeId,
        subst: &mut Vec<Option<TypeId>>,
    ) {
        self.unify_type_param_inner(pattern, actual, subst, 0);
    }

    fn unify_type_param_inner(
        &self,
        pattern: TypeId,
        actual: TypeId,
        subst: &mut Vec<Option<TypeId>>,
        depth: usize,
    ) {
        if depth > 8 {
            return;
        }
        match (self.get(pattern), self.get(actual)) {
            (Ty::TypeParam(i), _) => {
                let idx = *i as usize;
                if subst.len() <= idx {
                    subst.resize(idx + 1, None);
                }
                if subst[idx].is_none() {
                    subst[idx] = Some(actual);
                }
            }
            (Ty::Array(pe), Ty::Array(ae)) => {
                self.unify_type_param_inner(*pe, *ae, subst, depth + 1);
            }
            (Ty::Promise(pi), Ty::Promise(ai)) => {
                self.unify_type_param_inner(*pi, *ai, subst, depth + 1);
            }
            (Ty::Set(pe), Ty::Set(ae)) => {
                self.unify_type_param_inner(*pe, *ae, subst, depth + 1);
            }
            (Ty::Map(pk, pv), Ty::Map(ak, av)) => {
                self.unify_type_param_inner(*pk, *ak, subst, depth + 1);
                self.unify_type_param_inner(*pv, *av, subst, depth + 1);
            }
            _ => {}
        }
    }

    pub fn substitute_type_params(&mut self, id: TypeId, subst: &[Option<TypeId>]) -> TypeId {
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
                    .map(|s| self.substitute_fn_sig(s, subst, depth + 1))
                    .collect();
                if next_call != c.call_sigs {
                    c.call_sigs = next_call;
                    changed = true;
                }
                let next_ctor: Vec<FnSig> = c
                    .ctor_sigs
                    .iter()
                    .map(|s| self.substitute_fn_sig(s, subst, depth + 1))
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

    fn substitute_fn_sig(&mut self, sig: &FnSig, subst: &[Option<TypeId>], depth: usize) -> FnSig {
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
        FnSig {
            params,
            rest_param,
            ret,
            throws: sig.throws.clone(),
            rejects: sig.rejects.clone(),
            summary: sig.summary.clone(),
            arity: sig.arity,
            call_kind: sig.call_kind,
            this_ty: sig.this_ty,
            returns_this: sig.returns_this,
        }
    }
}
