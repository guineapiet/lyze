use std::collections::HashSet;

use lyze_hir::Pattern;

use crate::builtins::lookup_member_on_type;
use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{Ty, TypeId, TypeStore};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        ty: TypeId,
        env: &mut FlowEnv,
    ) {
        match pattern {
            Pattern::Ident(b) => {
                self.define_binding_both(env, *b, ty);
            }
            Pattern::Object { props, rest } => {
                let mut excluded: HashSet<&str> = HashSet::new();
                for (key, sub_pat, default_expr) in props {
                    excluded.insert(key.as_ref());
                    let mut prop_ty = match self.store.get(ty).clone() {
                        Ty::Union(members) => {
                            let mut parts = Vec::new();
                            for m in members {
                                if let Some(pt) = lookup_member_on_type(&mut self.store, m, key) {
                                    parts.push(pt);
                                } else if !self.options.strict
                                    && matches!(self.store.get(m), Ty::Object(o) if o.open)
                                {
                                    parts.push(TypeStore::DYNAMIC_OPEN_PROP);
                                } else if matches!(self.store.get(m), Ty::Undefined | Ty::Null) {
                                    parts.push(TypeStore::UNDEFINED);
                                }
                            }
                            if parts.is_empty() {
                                TypeStore::UNKNOWN
                            } else {
                                self.store.union(parts)
                            }
                        }
                        _ => lookup_member_on_type(&mut self.store, ty, key).unwrap_or_else(|| {
                            if !self.options.strict
                                && matches!(self.store.get(ty), Ty::Object(o) if o.open)
                            {
                                TypeStore::DYNAMIC_OPEN_PROP
                            } else {
                                TypeStore::UNKNOWN
                            }
                        }),
                    };
                    if let Some(def) = default_expr {
                        let def_ty = self.infer_expr(*def, env, None);
                        let stripped = self.store.remove_undefined(prop_ty);
                        let widened_def = self.store.widen_union_literals(def_ty);
                        prop_ty = self.store.union([stripped, widened_def]);
                    }
                    self.bind_pattern(sub_pat, prop_ty, env);
                }
                if let Some(rest_pat) = rest {
                    let rest_ty = match self.store.get(ty).clone() {
                        Ty::Object(obj) => {
                            let rem = obj
                                .properties
                                .into_iter()
                                .filter(|p| !excluded.contains(p.name.as_ref()))
                                .collect();
                            self.store.object_full(rem, obj.string_index, None)
                        }
                        Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
                        _ => self
                            .store
                            .object_full(vec![], Some(TypeStore::UNKNOWN), None),
                    };
                    self.bind_pattern(rest_pat, rest_ty, env);
                }
            }
            Pattern::Array { elements, rest } => {
                for (i, (sub_pat_opt, default_expr)) in elements.iter().enumerate() {
                    let mut elem_ty = self.extract_array_pattern_elem(ty, i);
                    if let Some(def) = default_expr {
                        let def_ty = self.infer_expr(*def, env, None);
                        let stripped = self.store.remove_undefined(elem_ty);
                        let widened_def = self.store.widen_union_literals(def_ty);
                        elem_ty = self.store.union([stripped, widened_def]);
                    }
                    if let Some(sub_pat) = sub_pat_opt {
                        self.bind_pattern(sub_pat, elem_ty, env);
                    }
                }
                if let Some(rest_pat) = rest {
                    let rest_elem = self.extract_array_pattern_rest_elem(ty, elements.len());
                    let rest_arr = self.store.array(rest_elem);
                    self.bind_pattern(rest_pat, rest_arr, env);
                }
            }
            Pattern::Other => {}
        }
    }

    fn extract_array_pattern_elem(&mut self, ty: TypeId, idx: usize) -> TypeId {
        match self.store.get(ty).clone() {
            Ty::Tuple(elems) => elems.get(idx).copied().unwrap_or(TypeStore::UNDEFINED),
            Ty::Array(e) | Ty::Set(e) => e,
            Ty::Object(o) if let Some(n_idx) = o.number_index => n_idx,
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => TypeStore::STRING,
            Ty::Union(members) => {
                let mapped: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| self.extract_array_pattern_elem(m, idx))
                    .collect();
                self.store.union(mapped)
            }
            Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
            _ => self
                .store
                .iterable_elem_ty(ty)
                .unwrap_or(TypeStore::UNKNOWN),
        }
    }

    fn extract_array_pattern_rest_elem(&mut self, ty: TypeId, skip_n: usize) -> TypeId {
        match self.store.get(ty).clone() {
            Ty::Tuple(elems) => {
                let tail: Vec<TypeId> = elems.into_iter().skip(skip_n).collect();
                if tail.is_empty() {
                    TypeStore::NEVER
                } else {
                    self.store.union(tail)
                }
            }
            Ty::Array(e) | Ty::Set(e) => e,
            Ty::Object(o) if let Some(n_idx) = o.number_index => n_idx,
            Ty::String | Ty::StringLiteral(_) | Ty::RefinedString(_) => TypeStore::STRING,
            Ty::Union(members) => {
                let mapped: Vec<TypeId> = members
                    .into_iter()
                    .map(|m| self.extract_array_pattern_rest_elem(m, skip_n))
                    .collect();
                self.store.union(mapped)
            }
            Ty::Any | Ty::Dynamic(_) | Ty::Error => ty,
            _ => self
                .store
                .iterable_elem_ty(ty)
                .unwrap_or(TypeStore::UNKNOWN),
        }
    }
}
