use std::collections::HashSet;

use super::{Ty, TypeId, TypeStore};

const TAINT_MAX_DEPTH: u32 = 16;

impl TypeStore {
    pub fn contains_epistemic_taint(&self, id: TypeId) -> bool {
        let mut visited = HashSet::new();
        self.contains_taint_inner(id, false, 0, &mut visited)
    }

    pub fn contains_explicit_any(&self, id: TypeId) -> bool {
        let mut visited = HashSet::new();
        self.contains_taint_inner(id, true, 0, &mut visited)
    }

    pub fn contains_dynamic_param(&self, id: TypeId) -> bool {
        let mut visited = HashSet::new();
        self.contains_dyn_param_inner(id, 0, &mut visited)
    }

    fn contains_dyn_param_inner(
        &self,
        id: TypeId,
        depth: u32,
        visited: &mut HashSet<TypeId>,
    ) -> bool {
        if depth > TAINT_MAX_DEPTH || !visited.insert(id) {
            return false;
        }
        match self.get(id) {
            Ty::Dynamic(super::DynamicReason::UnannotatedParam) => true,
            Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
                self.contains_dyn_param_inner(*e, depth + 1, visited)
            }
            Ty::Map(k, v) => {
                self.contains_dyn_param_inner(*k, depth + 1, visited)
                    || self.contains_dyn_param_inner(*v, depth + 1, visited)
            }
            Ty::Tuple(ts) | Ty::Union(ts) => ts
                .iter()
                .any(|&t| self.contains_dyn_param_inner(t, depth + 1, visited)),
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal
                    && self.is_stdlib_nominal(nom)
                {
                    if self.nominal_name(nom) == "ReadonlyArray" {
                        return obj.number_index.is_some_and(|idx| {
                            self.contains_dyn_param_inner(idx, depth + 1, visited)
                        });
                    }
                    return false;
                }
                obj.properties
                    .iter()
                    .any(|p| self.contains_dyn_param_inner(p.ty, depth + 1, visited))
                    || obj
                        .string_index
                        .is_some_and(|idx| self.contains_dyn_param_inner(idx, depth + 1, visited))
                    || obj
                        .number_index
                        .is_some_and(|idx| self.contains_dyn_param_inner(idx, depth + 1, visited))
            }
            Ty::Callable(c) => c.call_sigs.iter().chain(c.ctor_sigs.iter()).any(|sig| {
                self.contains_dyn_param_inner(sig.ret, depth + 1, visited)
                    || sig
                        .params
                        .iter()
                        .any(|p| self.contains_dyn_param_inner(p.ty, depth + 1, visited))
                    || sig
                        .rest_param
                        .is_some_and(|r| self.contains_dyn_param_inner(r, depth + 1, visited))
            }),
            _ => false,
        }
    }

    fn contains_taint_inner(
        &self,
        id: TypeId,
        any_only: bool,
        depth: u32,
        visited: &mut HashSet<TypeId>,
    ) -> bool {
        if depth > TAINT_MAX_DEPTH {
            return false;
        }
        if !visited.insert(id) {
            return false;
        }
        match self.get(id) {
            Ty::Any => true,
            Ty::Dynamic(_) => !any_only,
            Ty::Array(e) | Ty::Promise(e) | Ty::Set(e) => {
                self.contains_taint_inner(*e, any_only, depth + 1, visited)
            }
            Ty::Map(k, v) => {
                self.contains_taint_inner(*k, any_only, depth + 1, visited)
                    || self.contains_taint_inner(*v, any_only, depth + 1, visited)
            }
            Ty::Tuple(ts) | Ty::Union(ts) => ts
                .iter()
                .any(|&t| self.contains_taint_inner(t, any_only, depth + 1, visited)),
            Ty::Object(obj) => {
                if let Some(nom) = obj.nominal {
                    if self.is_stdlib_nominal(nom) {
                        if self.nominal_name(nom) == "ReadonlyArray" {
                            return obj.number_index.is_some_and(|idx| {
                                self.contains_taint_inner(idx, any_only, depth + 1, visited)
                            });
                        }
                        return false;
                    }
                    obj.properties.iter().any(|p| {
                        !matches!(self.get(p.ty), Ty::Callable(_))
                            && self.contains_taint_inner(p.ty, any_only, depth + 1, visited)
                    }) || obj.string_index.is_some_and(|idx| {
                        self.contains_taint_inner(idx, any_only, depth + 1, visited)
                    }) || obj.number_index.is_some_and(|idx| {
                        self.contains_taint_inner(idx, any_only, depth + 1, visited)
                    })
                } else {
                    obj.properties
                        .iter()
                        .any(|p| self.contains_taint_inner(p.ty, any_only, depth + 1, visited))
                        || obj.string_index.is_some_and(|idx| {
                            self.contains_taint_inner(idx, any_only, depth + 1, visited)
                        })
                        || obj.number_index.is_some_and(|idx| {
                            self.contains_taint_inner(idx, any_only, depth + 1, visited)
                        })
                }
            }
            Ty::Callable(c) => c.call_sigs.iter().chain(c.ctor_sigs.iter()).any(|sig| {
                self.contains_taint_inner(sig.ret, any_only, depth + 1, visited)
                    || sig
                        .params
                        .iter()
                        .any(|p| self.contains_taint_inner(p.ty, any_only, depth + 1, visited))
                    || sig
                        .rest_param
                        .is_some_and(|r| self.contains_taint_inner(r, true, depth + 1, visited))
            }),
            Ty::Number
            | Ty::String
            | Ty::Boolean
            | Ty::BigInt
            | Ty::Symbol
            | Ty::Null
            | Ty::Undefined
            | Ty::Void
            | Ty::Never
            | Ty::Unknown
            | Ty::Error
            | Ty::NumberLiteral(_)
            | Ty::StringLiteral(_)
            | Ty::BoolLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::RefinedString(_)
            | Ty::RefinedBigInt(_)
            | Ty::RefinedSymbol(_)
            | Ty::TypeParam(_) => false,
        }
    }
}
