use lyze_hir::Pattern;

use crate::ty::{Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};
use super::param_demands::{ParamDemandEntry, PatternStep};

impl<'a> InferCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_array_pattern_demand_entries(
        &mut self,
        param_idx: usize,
        elements: &[(Option<Pattern>, Option<lyze_hir::ExprId>)],
        rest: Option<&Pattern>,
        steps: &[PatternStep],
        parent_opt: bool,
        fn_env: &mut FlowEnv,
        out: &mut Vec<ParamDemandEntry>,
    ) {
        for (idx, (pat_opt, default)) in elements.iter().enumerate() {
            let Some(pat) = pat_opt else {
                continue;
            };
            let mut next_steps = steps.to_vec();
            next_steps.push(PatternStep::ArrayElem(idx));
            let is_opt = parent_opt || default.is_some();
            match pat {
                Pattern::Ident(b) => {
                    if !self.jsdoc_map.get(b).is_some_and(|j| j.type_ann.is_some()) {
                        let cur_ty = fn_env.get_binding(*b);
                        let concrete_default = if default.is_some()
                            && !self.store.is_gradual(cur_ty)
                            && !matches!(
                                self.store.get(cur_ty),
                                Ty::Unknown | Ty::Never | Ty::Null | Ty::Undefined | Ty::Error
                            )
                            && !matches!(self.store.get(cur_ty), Ty::Array(e) if *e == TypeStore::DYNAMIC_UNRESOLVED)
                        {
                            Some(cur_ty)
                        } else {
                            None
                        };
                        if concrete_default.is_none() {
                            fn_env.set_binding(*b, TypeStore::DYNAMIC_PARAM);
                        }
                        out.push(ParamDemandEntry {
                            param_idx,
                            binding: *b,
                            initial_rev: fn_env.get_rev(*b),
                            demanded_ty: concrete_default,
                            narrowed_flow_ty: None,
                            pattern_prefix: Vec::new(),
                            pattern_steps: next_steps,
                            pattern_optional: is_opt,
                            is_rest: false,
                            default_expr: *default,
                            has_unguarded_dynamic_use: false,
                        });
                    }
                }
                Pattern::Object {
                    props: sub_props, ..
                } => {
                    self.collect_pattern_demand_entries(
                        param_idx,
                        sub_props,
                        &[],
                        &next_steps,
                        is_opt,
                        fn_env,
                        out,
                    );
                }
                Pattern::Array {
                    elements: sub_elems,
                    rest: sub_rest,
                } => {
                    self.collect_array_pattern_demand_entries(
                        param_idx,
                        sub_elems,
                        sub_rest.as_deref(),
                        &next_steps,
                        is_opt,
                        fn_env,
                        out,
                    );
                }
                _ => {}
            }
        }
        if let Some(Pattern::Ident(b)) = rest
            && !self.jsdoc_map.get(b).is_some_and(|j| j.type_ann.is_some())
        {
            let mut next_steps = steps.to_vec();
            next_steps.push(PatternStep::ArrayRest(elements.len()));
            let rest_arr_ty = self.store.array(TypeStore::DYNAMIC_PARAM);
            fn_env.set_binding(*b, rest_arr_ty);
            out.push(ParamDemandEntry {
                param_idx,
                binding: *b,
                initial_rev: fn_env.get_rev(*b),
                demanded_ty: None,
                narrowed_flow_ty: None,
                pattern_prefix: Vec::new(),
                pattern_steps: next_steps,
                pattern_optional: parent_opt,
                is_rest: true,
                default_expr: None,
                has_unguarded_dynamic_use: false,
            });
        }
    }

    pub(super) fn wrap_pattern_steps(
        &mut self,
        steps: &[PatternStep],
        leaf_ty: TypeId,
        leaf_opt: bool,
    ) -> TypeId {
        let mut cur = leaf_ty;
        let mut first = true;
        for step in steps.iter().rev() {
            match step {
                PatternStep::Prop(key, step_opt) => {
                    let opt = *step_opt || (first && leaf_opt);
                    let prop_ty = if opt {
                        self.store.union([cur, TypeStore::UNDEFINED])
                    } else {
                        cur
                    };
                    let prop = crate::ty::PropTy {
                        name: key.clone(),
                        ty: prop_ty,
                        optional: opt,
                        readonly: false,
                        visibility: crate::ty::PropVisibility::Public,
                    };
                    cur = self.store.open_object(vec![prop], None, None);
                }
                PatternStep::ArrayElem(_) => {
                    cur = self.store.make_iterable(cur);
                }
                PatternStep::ArrayRest(skip) => {
                    let elem = match self.store.get(cur) {
                        Ty::Array(e) => *e,
                        _ => cur,
                    };
                    let iter_ty = self.store.make_iterable(elem);
                    if *skip > 0 && *skip <= 4 {
                        let mut tup = vec![TypeStore::UNKNOWN; *skip];
                        tup.push(elem);
                        let tup_ty = self.store.intern(Ty::Tuple(tup));
                        cur = self.store.union([iter_ty, tup_ty]);
                    } else {
                        cur = iter_ty;
                    }
                }
            }
            first = false;
        }
        cur
    }
}
