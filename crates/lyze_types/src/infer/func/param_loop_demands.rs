use lyze_hir::{BindingId, ExprId, Pattern};

use crate::ty::{Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};
use super::param_demands::{ParamDemandEntry, ParamDemandFrame, PatternStep};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn begin_for_of_param_demand(
        &mut self,
        right: ExprId,
        binding: Option<BindingId>,
        pattern: Option<&Pattern>,
        is_await: bool,
        env: &mut FlowEnv,
    ) -> Option<BindingId> {
        if !self.is_unconditional_entry_flow() {
            return None;
        }
        let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[right.0 as usize] else {
            return None;
        };
        let param_b = self.hir.references[ref_id.0 as usize].resolved?;
        if self.reassigned_bindings.contains(&param_b) {
            return None;
        }
        let is_tracked_param = self.param_demand_stack.last().is_some_and(|frame| {
            frame.entries.iter().any(|e| {
                e.binding == param_b && !e.is_rest && env.get_rev(param_b) == e.initial_rev
            })
        });
        if !is_tracked_param {
            return None;
        }
        let base_iter = if is_await {
            let ai = self.store.make_async_iterable(TypeStore::UNKNOWN);
            let si = self.store.make_iterable(TypeStore::UNKNOWN);
            self.store.union([ai, si])
        } else {
            self.store.make_iterable(TypeStore::UNKNOWN)
        };
        self.record_demanded_ty_for_binding(param_b, base_iter, env);

        let mut entries = Vec::new();
        if let Some(b) = binding {
            if !self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some()) {
                env.set_binding(b, TypeStore::DYNAMIC_PARAM);
                entries.push(ParamDemandEntry {
                    param_idx: 0,
                    binding: b,
                    initial_rev: env.get_rev(b),
                    demanded_ty: None,
                    narrowed_flow_ty: None,
                    pattern_prefix: Vec::new(),
                    pattern_steps: Vec::new(),
                    pattern_optional: false,
                    is_rest: false,
                    default_expr: None,
                    has_unguarded_dynamic_use: false,
                });
            }
        } else if let Some(pat) = pattern {
            match pat {
                Pattern::Ident(b) => {
                    if !self.jsdoc_map.get(b).is_some_and(|j| j.type_ann.is_some()) {
                        env.set_binding(*b, TypeStore::DYNAMIC_PARAM);
                        entries.push(ParamDemandEntry {
                            param_idx: 0,
                            binding: *b,
                            initial_rev: env.get_rev(*b),
                            demanded_ty: None,
                            narrowed_flow_ty: None,
                            pattern_prefix: Vec::new(),
                            pattern_steps: Vec::new(),
                            pattern_optional: false,
                            is_rest: false,
                            default_expr: None,
                            has_unguarded_dynamic_use: false,
                        });
                    }
                }
                Pattern::Object { props, .. } => {
                    self.collect_pattern_demand_entries(
                        0,
                        props,
                        &[],
                        &[],
                        false,
                        env,
                        &mut entries,
                    );
                }
                Pattern::Array { elements, rest } => {
                    self.collect_array_pattern_demand_entries(
                        0,
                        elements,
                        rest.as_deref(),
                        &[],
                        false,
                        env,
                        &mut entries,
                    );
                }
                _ => {}
            }
        }
        if entries.is_empty() {
            return None;
        }
        self.param_demand_stack.push(ParamDemandFrame {
            entries,
            base_demands: Vec::new(),
            write_mark: self.write_log.len(),
            parent_unconditional: false,
            forwarded_sig: None,
            nullish_early_return: None,
        });
        Some(param_b)
    }

    pub(in crate::infer) fn finish_for_of_param_demand(
        &mut self,
        param_b: BindingId,
        is_await: bool,
        env: &mut FlowEnv,
    ) {
        let Some(frame) = self.param_demand_stack.pop() else {
            return;
        };
        let mut elem_demand: Option<TypeId> = None;
        for entry in frame.entries {
            let Some(mut d_ty) = entry.demanded_ty else {
                continue;
            };
            if matches!(self.store.get(d_ty), Ty::Unknown) || self.store.is_gradual(d_ty) {
                continue;
            }
            if !entry.pattern_steps.is_empty() {
                d_ty = self.wrap_pattern_steps(&entry.pattern_steps, d_ty, entry.pattern_optional);
            } else if !entry.pattern_prefix.is_empty() {
                let steps: Vec<PatternStep> = entry
                    .pattern_prefix
                    .iter()
                    .map(|k| PatternStep::Prop(k.clone(), false))
                    .collect();
                d_ty = self.wrap_pattern_steps(&steps, d_ty, entry.pattern_optional);
            }
            elem_demand = Some(match elem_demand {
                None => d_ty,
                Some(prev) => {
                    let m = self.store.meet(prev, d_ty);
                    if m == TypeStore::NEVER { prev } else { m }
                }
            });
        }
        if let Some(elem_d) = elem_demand {
            let iter_d = if is_await {
                let ai = self.store.make_async_iterable(elem_d);
                let si = self.store.make_iterable(elem_d);
                self.store.union([ai, si])
            } else {
                self.store.make_iterable(elem_d)
            };
            self.record_demanded_ty_for_binding(param_b, iter_d, env);
        }
    }
}
