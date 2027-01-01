use rustc_hash::{FxHashMap, FxHashSet};

use super::{FnSig, Ty, TypeId, TypeStore};

impl TypeStore {
    pub(super) fn is_fn_assignable(
        &self,
        src: &FnSig,
        dst: &FnSig,
        visited: &mut FxHashSet<(TypeId, TypeId)>,
        depth: usize,
    ) -> bool {
        let required_src = src.params.iter().take_while(|p| !p.optional).count();
        if required_src > dst.params.len() && dst.rest_param.is_none() {
            return false;
        }
        if self.sig_has_type_param(src) {
            let mut tp_map: FxHashMap<u8, TypeId> = FxHashMap::default();
            let mut dst_tps: FxHashSet<u8> = FxHashSet::default();
            let mut tp_seen: FxHashSet<TypeId> = FxHashSet::default();
            for dp in &dst.params {
                self.collect_type_params_into(dp.ty, &mut dst_tps, &mut tp_seen, 0);
            }
            if let Some(dr) = dst.rest_param {
                self.collect_type_params_into(dr, &mut dst_tps, &mut tp_seen, 0);
            }
            self.collect_type_params_into(dst.ret, &mut dst_tps, &mut tp_seen, 0);
            let mut match_seen: FxHashSet<(TypeId, TypeId)> = FxHashSet::default();
            for (i, sp) in src.params.iter().enumerate() {
                if let Some(dp) = dst.params.get(i) {
                    self.match_type_params_readonly(
                        sp.ty,
                        dp.ty,
                        &dst_tps,
                        &mut tp_map,
                        &mut match_seen,
                        0,
                    );
                } else if let Some(dr) = dst.rest_param {
                    self.match_type_params_readonly(
                        sp.ty,
                        dr,
                        &dst_tps,
                        &mut tp_map,
                        &mut match_seen,
                        0,
                    );
                }
            }
            if let Some(sr) = src.rest_param {
                for dp in dst.params.iter().skip(src.params.len()) {
                    self.match_type_params_readonly(
                        sr,
                        dp.ty,
                        &dst_tps,
                        &mut tp_map,
                        &mut match_seen,
                        0,
                    );
                }
                if let Some(dr) = dst.rest_param {
                    self.match_type_params_readonly(
                        sr,
                        dr,
                        &dst_tps,
                        &mut tp_map,
                        &mut match_seen,
                        0,
                    );
                }
            }
            if !tp_map.is_empty() {
                for (i, sp) in src.params.iter().enumerate() {
                    if let Some(dp) = dst.params.get(i) {
                        let ok = if sp.optional {
                            self.is_assignable_inner(dp.ty, Self::UNDEFINED, visited, depth + 1)
                                || self.is_dst_assignable_to_mapped_src(
                                    dp.ty,
                                    sp.ty,
                                    &tp_map,
                                    visited,
                                    depth + 1,
                                )
                        } else {
                            self.is_dst_assignable_to_mapped_src(
                                dp.ty,
                                sp.ty,
                                &tp_map,
                                visited,
                                depth + 1,
                            )
                        };
                        if !ok {
                            return false;
                        }
                    } else if let Some(dr) = dst.rest_param {
                        let ok = if sp.optional {
                            self.is_assignable_inner(dr, Self::UNDEFINED, visited, depth + 1)
                                || self.is_dst_assignable_to_mapped_src(
                                    dr,
                                    sp.ty,
                                    &tp_map,
                                    visited,
                                    depth + 1,
                                )
                        } else {
                            self.is_dst_assignable_to_mapped_src(
                                dr,
                                sp.ty,
                                &tp_map,
                                visited,
                                depth + 1,
                            )
                        };
                        if !ok {
                            return false;
                        }
                    }
                }
                if let Some(sr) = src.rest_param {
                    for dp in dst.params.iter().skip(src.params.len()) {
                        let ok = if dp.optional {
                            self.is_assignable_inner(dp.ty, Self::UNDEFINED, visited, depth + 1)
                                || self.is_dst_assignable_to_mapped_src(
                                    dp.ty,
                                    sr,
                                    &tp_map,
                                    visited,
                                    depth + 1,
                                )
                        } else {
                            self.is_dst_assignable_to_mapped_src(
                                dp.ty,
                                sr,
                                &tp_map,
                                visited,
                                depth + 1,
                            )
                        };
                        if !ok {
                            return false;
                        }
                    }
                    if let Some(dr) = dst.rest_param
                        && !self.is_dst_assignable_to_mapped_src(
                            dr,
                            sr,
                            &tp_map,
                            visited,
                            depth + 1,
                        )
                    {
                        return false;
                    }
                }
                if !matches!(self.get(dst.ret), Ty::Void)
                    && !self.is_assignable_with_tp_map(
                        src.ret,
                        dst.ret,
                        &tp_map,
                        visited,
                        depth + 1,
                    )
                {
                    return false;
                }
                return true;
            }
        }
        if !matches!(self.get(dst.ret), Ty::Void)
            && !self.is_assignable_inner(src.ret, dst.ret, visited, depth)
        {
            return false;
        }
        for (i, sp) in src.params.iter().enumerate() {
            if let Some(dp) = dst.params.get(i) {
                let ok = if sp.optional {
                    self.is_assignable_to_optional(dp.ty, sp.ty)
                } else {
                    self.is_assignable_inner(dp.ty, sp.ty, visited, depth)
                };
                if !ok {
                    return false;
                }
            } else if let Some(dr) = dst.rest_param {
                let ok = if sp.optional {
                    self.is_assignable_to_optional(dr, sp.ty)
                } else {
                    self.is_assignable_inner(dr, sp.ty, visited, depth)
                };
                if !ok {
                    return false;
                }
            }
        }
        if let Some(sr) = src.rest_param
            && !self.is_gradual(sr)
            && !matches!(self.get(sr), Ty::Unknown)
        {
            for dp in dst.params.iter().skip(src.params.len()) {
                let ok = if dp.optional {
                    self.is_assignable_to_optional(dp.ty, sr)
                } else {
                    self.is_assignable_inner(dp.ty, sr, visited, depth + 1)
                };
                if !ok {
                    return false;
                }
            }
            if let Some(dr) = dst.rest_param
                && !self.is_assignable_inner(dr, sr, visited, depth + 1)
            {
                return false;
            }
        }
        true
    }
}
