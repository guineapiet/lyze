use lyze_hir::{BindingId, CallArg, FunctionData, Pattern};

use crate::summary::{ExportedFnSummary, GuardAtom, SymNode};
use crate::ty::{FnSig, ParamTy, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::infer) enum PatternStep {
    Prop(Box<str>, bool),
    ArrayElem(usize),
    ArrayRest(usize),
}

#[derive(Clone, Debug)]
pub(crate) struct ParamDemandEntry {
    pub(in crate::infer) param_idx: usize,
    pub(in crate::infer) binding: BindingId,
    pub(in crate::infer) initial_rev: u32,
    pub(in crate::infer) demanded_ty: Option<TypeId>,
    pub(in crate::infer) narrowed_flow_ty: Option<TypeId>,
    pub(in crate::infer) pattern_prefix: Vec<Box<str>>,
    pub(in crate::infer) pattern_steps: Vec<PatternStep>,
    pub(in crate::infer) pattern_optional: bool,
    pub(in crate::infer) is_rest: bool,
    pub(in crate::infer) default_expr: Option<lyze_hir::ExprId>,
    pub(in crate::infer) has_unguarded_dynamic_use: bool,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ParamDemandFrame {
    pub(in crate::infer) entries: Vec<ParamDemandEntry>,
    pub(in crate::infer) base_demands: Vec<(usize, TypeId)>,
    pub(in crate::infer) write_mark: usize,
    pub(in crate::infer) parent_unconditional: bool,
    pub(in crate::infer) forwarded_sig: Option<FnSig>,
}

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn push_param_demand_frame(
        &mut self,
        func: &FunctionData,
        params: &[ParamTy],
        rest_param: Option<TypeId>,
        fn_env: &mut FlowEnv,
        parent_unconditional: bool,
    ) {
        let mut entries = Vec::new();
        let mut base_demands = Vec::new();
        let mut non_rest_idx = 0usize;
        for p in &func.params {
            if p.is_rest {
                if rest_param == Some(TypeStore::DYNAMIC_PARAM)
                    && let Some(b) = p.binding
                {
                    entries.push(ParamDemandEntry {
                        param_idx: non_rest_idx,
                        binding: b,
                        initial_rev: fn_env.get_rev(b),
                        demanded_ty: None,
                        narrowed_flow_ty: None,
                        pattern_prefix: Vec::new(),
                        pattern_steps: Vec::new(),
                        pattern_optional: false,
                        is_rest: true,
                        default_expr: None,
                        has_unguarded_dynamic_use: false,
                    });
                }
                continue;
            }
            let i = non_rest_idx;
            non_rest_idx += 1;
            let Some(p_ty) = params.get(i) else {
                continue;
            };
            let is_empty_open_obj = matches!(
                self.store.get(p_ty.ty),
                Ty::Object(o) if o.open && o.nominal.is_none() && o.properties.is_empty()
            );
            let is_dynamic_destruct = p.binding.is_none()
                && matches!(
                    &p.pattern,
                    Some(Pattern::Object { .. } | Pattern::Array { .. })
                )
                && (p_ty.ty == TypeStore::DYNAMIC_PARAM || is_empty_open_obj);
            if p_ty.ty != TypeStore::DYNAMIC_PARAM && !is_dynamic_destruct {
                continue;
            }
            if let Some(b) = p.binding {
                entries.push(ParamDemandEntry {
                    param_idx: i,
                    binding: b,
                    initial_rev: fn_env.get_rev(b),
                    demanded_ty: None,
                    narrowed_flow_ty: None,
                    pattern_prefix: Vec::new(),
                    pattern_steps: Vec::new(),
                    pattern_optional: false,
                    is_rest: false,
                    default_expr: None,
                    has_unguarded_dynamic_use: false,
                });
            } else if let Some(Pattern::Object { props, .. }) = &p.pattern {
                let empty_open = self.store.open_object(Vec::new(), None, None);
                base_demands.push((i, empty_open));
                self.collect_pattern_demand_entries(
                    i,
                    props,
                    &[],
                    &[],
                    false,
                    fn_env,
                    &mut entries,
                );
            } else if let Some(Pattern::Array { elements, rest }) = &p.pattern {
                let iter_unknown = self.store.make_iterable(TypeStore::UNKNOWN);
                base_demands.push((i, iter_unknown));
                self.collect_array_pattern_demand_entries(
                    i,
                    elements,
                    rest.as_deref(),
                    &[],
                    false,
                    fn_env,
                    &mut entries,
                );
            }
        }
        self.param_demand_stack.push(ParamDemandFrame {
            entries,
            base_demands,
            write_mark: self.write_log.len(),
            parent_unconditional,
            forwarded_sig: None,
        });
        self.chain_demand_stack
            .push(super::ChainDemandFrame::default());
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_pattern_demand_entries(
        &mut self,
        param_idx: usize,
        props: &[(Box<str>, Pattern, Option<lyze_hir::ExprId>)],
        prefix: &[Box<str>],
        steps: &[PatternStep],
        parent_opt: bool,
        fn_env: &mut FlowEnv,
        out: &mut Vec<ParamDemandEntry>,
    ) {
        for (key, pat, default) in props {
            let mut next_prefix = prefix.to_vec();
            next_prefix.push(key.clone());
            let mut next_steps = steps.to_vec();
            let is_opt = parent_opt || default.is_some();
            next_steps.push(PatternStep::Prop(key.clone(), is_opt));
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
                            pattern_prefix: next_prefix,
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
                        &next_prefix,
                        &next_steps,
                        is_opt,
                        fn_env,
                        out,
                    );
                }
                Pattern::Array { elements, rest } => {
                    self.collect_array_pattern_demand_entries(
                        param_idx,
                        elements,
                        rest.as_deref(),
                        &next_steps,
                        is_opt,
                        fn_env,
                        out,
                    );
                }
                _ => {}
            }
        }
    }

    pub(in crate::infer) fn is_unconditional_entry_flow(&self) -> bool {
        !self.suppress_diagnostics
            && self.cond_eval_depth == 0
            && self.in_try_catch_depth == 0
            && self.return_stack.last().is_some_and(Vec::is_empty)
            && self
                .param_demand_stack
                .iter()
                .rev()
                .take(2)
                .any(|f| !f.entries.is_empty())
    }

    pub(in crate::infer) fn normalize_demanded_param_ty(
        &mut self,
        ty: TypeId,
        is_opt: bool,
    ) -> TypeId {
        let norm = self.normalize_demanded_ty_inner(ty);
        if is_opt {
            self.store.union([norm, TypeStore::UNDEFINED])
        } else {
            norm
        }
    }

    fn normalize_demanded_ty_inner(&mut self, ty: TypeId) -> TypeId {
        match self.store.get(ty).clone() {
            Ty::RefinedNumber(_) => TypeStore::NUMBER,
            Ty::RefinedString(_) => TypeStore::STRING,
            Ty::RefinedBigInt(_) => TypeStore::BIGINT,
            Ty::RefinedSymbol(_) => TypeStore::SYMBOL,
            Ty::Object(mut obj) if obj.nominal.is_none() && !obj.open => {
                obj.open = true;
                self.store.intern(Ty::Object(obj))
            }
            Ty::Union(members) => {
                let mut changed = false;
                let mut out = Vec::with_capacity(members.len());
                for m in members {
                    let nm = self.normalize_demanded_ty_inner(m);
                    if nm != m {
                        changed = true;
                    }
                    out.push(nm);
                }
                if changed { self.store.union(out) } else { ty }
            }
            _ => ty,
        }
    }

    fn is_final_narrowable_primitive(&self, ty: TypeId) -> bool {
        match self.store.get(ty) {
            Ty::Number
            | Ty::String
            | Ty::Boolean
            | Ty::BigInt
            | Ty::Symbol
            | Ty::NumberLiteral(_)
            | Ty::StringLiteral(_)
            | Ty::BoolLiteral(_)
            | Ty::RefinedNumber(_)
            | Ty::RefinedString(_)
            | Ty::RefinedBigInt(_)
            | Ty::RefinedSymbol(_) => true,
            Ty::Union(members) => {
                !members.is_empty()
                    && members
                        .iter()
                        .all(|&m| self.is_final_narrowable_primitive(m))
            }
            _ => false,
        }
    }

    pub(super) fn record_demanded_ty_for_binding(
        &mut self,
        b: BindingId,
        norm_ty: TypeId,
        env: &mut FlowEnv,
    ) {
        let Some(frame_idx) = self.param_demand_stack.len().checked_sub(1) else {
            return;
        };
        let (target_frame_idx, entry_idx) = if let Some(ei) = self.param_demand_stack[frame_idx]
            .entries
            .iter()
            .position(|e| e.binding == b)
        {
            (frame_idx, ei)
        } else if frame_idx > 0
            && self.param_demand_stack[frame_idx].parent_unconditional
            && !self.reassigned_bindings.contains(&b)
            && let Some(ei) = self.param_demand_stack[frame_idx - 1]
                .entries
                .iter()
                .position(|e| e.binding == b)
        {
            (frame_idx - 1, ei)
        } else {
            return;
        };
        let entry = &self.param_demand_stack[target_frame_idx].entries[entry_idx];
        if env.get_rev(b) != entry.initial_rev {
            return;
        }
        let cur_ty = env.get_binding(b);
        if !entry.is_rest
            && cur_ty != TypeStore::DYNAMIC_PARAM
            && entry.narrowed_flow_ty != Some(cur_ty)
        {
            return;
        }
        let prev = entry.demanded_ty;
        let next_ty = match prev {
            None => norm_ty,
            Some(p) => {
                let m = self.store.meet(p, norm_ty);
                if m == TypeStore::NEVER { p } else { m }
            }
        };
        let should_narrow = self.is_final_narrowable_primitive(next_ty);
        if let Some(frame_mut) = self.param_demand_stack.get_mut(target_frame_idx) {
            let entry_mut = &mut frame_mut.entries[entry_idx];
            entry_mut.demanded_ty = Some(next_ty);
            if should_narrow {
                entry_mut.narrowed_flow_ty = Some(next_ty);
            }
        }
        if should_narrow {
            env.narrow_binding(b, next_ty);
        }
    }

    pub(in crate::infer) fn is_valid_demanded_param_ty(&self, ty: TypeId) -> bool {
        !self.store.contains_type_param(ty)
            && !self.store.is_gradual(ty)
            && !matches!(
                self.store.get(ty),
                Ty::Unknown | Ty::Void | Ty::Never | Ty::Error
            )
    }

    pub(in crate::infer) fn record_call_param_demands(
        &mut self,
        orig_sig: &FnSig,
        inst_sig: &FnSig,
        args: &[CallArg],
        env: &mut FlowEnv,
    ) {
        if !self.is_unconditional_entry_flow() {
            return;
        }
        let all_valid_params = inst_sig
            .params
            .iter()
            .all(|p| self.is_valid_demanded_param_ty(p.ty))
            && (!inst_sig.params.is_empty() || inst_sig.rest_param.is_some());
        if all_valid_params
            && args.len() == 1
            && args[0].is_spread()
            && let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[args[0].expr_id().0 as usize]
            && let Some(b) = self.hir.references[ref_id.0 as usize].resolved
            && !self.reassigned_bindings.contains(&b)
            && let Some(frame) = self.param_demand_stack.last_mut()
            && frame
                .entries
                .iter()
                .any(|e| e.is_rest && e.binding == b && env.get_rev(b) == e.initial_rev)
        {
            if frame.forwarded_sig.is_none() {
                frame.forwarded_sig = Some(inst_sig.clone());
            }
            return;
        }
        for (k, arg) in args.iter().enumerate() {
            if arg.is_spread() {
                continue;
            }
            let Some((b, chain)) = self.extract_non_optional_param_chain(arg.expr_id(), env) else {
                continue;
            };
            let (orig_ty, is_opt) = if let Some(p) = orig_sig.params.get(k) {
                (p.ty, p.optional)
            } else if let Some(rest) = orig_sig.rest_param {
                (rest, false)
            } else {
                continue;
            };
            let inst_ty = if let Some(p) = inst_sig.params.get(k) {
                p.ty
            } else if let Some(rest) = inst_sig.rest_param {
                rest
            } else {
                continue;
            };
            if !self.is_valid_demanded_param_ty(orig_ty)
                || !self.is_valid_demanded_param_ty(inst_ty)
            {
                if let Ty::Callable(c) = self.store.get(orig_ty).clone()
                    && c.call_sigs.len() == 1
                    && c.call_sigs[0].params.len() <= 8
                    && c.call_sigs[0].rest_param.is_none()
                    && orig_sig.summary.as_ref().is_some_and(|s| {
                        s.params.get(k).is_some_and(|pc| {
                            pc.callback != crate::summary::CallbackTemporal::NotCalled
                        })
                    })
                {
                    let mut sig = c.call_sigs[0].clone();
                    for p in &mut sig.params {
                        if self.store.contains_type_param(p.ty) || self.store.is_gradual(p.ty) {
                            p.ty = TypeStore::NEVER;
                        }
                    }
                    if self.store.contains_type_param(sig.ret) || self.store.is_gradual(sig.ret) {
                        sig.ret = TypeStore::UNKNOWN;
                    }
                    sig.summary = None;
                    let erased = self.store.function(sig);
                    let wrapped = self.wrap_chain_demand(&chain, erased, is_opt);
                    self.record_demanded_ty_for_binding(b, wrapped, env);
                } else if let Ty::Object(mut obj) = self.store.get(orig_ty).clone()
                    && obj.nominal.is_none()
                    && !obj.properties.is_empty()
                {
                    for p in &mut obj.properties {
                        if self.store.contains_type_param(p.ty) || self.store.is_gradual(p.ty) {
                            p.ty = TypeStore::UNKNOWN;
                        }
                    }
                    let erased = self.store.intern(Ty::Object(obj));
                    let wrapped = self.wrap_chain_demand(&chain, erased, is_opt);
                    self.record_demanded_ty_for_binding(b, wrapped, env);
                }
                continue;
            }
            let norm_ty = self.normalize_demanded_param_ty(inst_ty, false);
            let wrapped = self.wrap_chain_demand(&chain, norm_ty, is_opt);
            self.record_demanded_ty_for_binding(b, wrapped, env);
        }
    }

    pub(in crate::infer) fn record_overload_param_demands(
        &mut self,
        sigs: &[FnSig],
        args: &[CallArg],
        arg_tys: &[TypeId],
        env: &mut FlowEnv,
    ) {
        if !self.is_unconditional_entry_flow() {
            return;
        }
        for (k, arg) in args.iter().enumerate() {
            if arg.is_spread() {
                continue;
            }
            let Some((b, chain)) = self.extract_non_optional_param_chain(arg.expr_id(), env) else {
                continue;
            };
            let compatible: Vec<&FnSig> = sigs
                .iter()
                .filter(|s| {
                    let min_req = s.params.iter().take_while(|p| !p.optional).count();
                    if args.len() < min_req {
                        return false;
                    }
                    if s.rest_param.is_none() && args.len() > s.params.len() {
                        return false;
                    }
                    for (j, &at) in arg_tys.iter().enumerate() {
                        if j == k
                            || self.store.is_gradual(at)
                            || matches!(self.store.get(at), Ty::Unknown)
                        {
                            continue;
                        }
                        let (p_ty, p_opt) = if let Some(p) = s.params.get(j) {
                            (p.ty, p.optional)
                        } else if let Some(rest) = s.rest_param {
                            (rest, false)
                        } else {
                            return false;
                        };
                        let ok = if p_opt {
                            self.store.is_assignable_to_optional(at, p_ty)
                        } else {
                            self.store.is_assignable(at, p_ty)
                        };
                        if !ok {
                            return false;
                        }
                    }
                    true
                })
                .collect();
            if compatible.is_empty() {
                continue;
            }
            let mut union_tys = Vec::with_capacity(compatible.len());
            let mut all_valid = true;
            for s in compatible {
                let (p_ty, p_opt) = if let Some(p) = s.params.get(k) {
                    (p.ty, p.optional)
                } else if let Some(rest) = s.rest_param {
                    (rest, false)
                } else {
                    all_valid = false;
                    break;
                };
                if !self.is_valid_demanded_param_ty(p_ty) {
                    all_valid = false;
                    break;
                }
                union_tys.push(self.normalize_demanded_param_ty(p_ty, p_opt));
            }
            if !all_valid || union_tys.is_empty() {
                continue;
            }
            let norm_ty = if union_tys.len() == 1 {
                union_tys[0]
            } else {
                self.store.union(union_tys)
            };
            let wrapped = self.wrap_chain_demand(&chain, norm_ty, false);
            self.record_demanded_ty_for_binding(b, wrapped, env);
        }
    }

    pub(in crate::infer) fn extract_guard_base_param_ty(
        &mut self,
        summary: &ExportedFnSummary,
        param_idx: usize,
    ) -> Option<TypeId> {
        if summary.post_guard.0 < 2 {
            return None;
        }
        let mut result: Option<TypeId> = None;
        for (atom, negated) in summary.bdd.extract_signed_conjuncts(summary.post_guard) {
            let Some(SymNode::Param(pidx)) = summary.nodes.get(atom.primary_sym().0 as usize)
            else {
                continue;
            };
            if *pidx as usize != param_idx {
                continue;
            }
            let ty = match atom {
                GuardAtom::TypeOf { tag, .. } if !negated => match tag.as_ref() {
                    "string" => Some(TypeStore::STRING),
                    "number" => Some(TypeStore::NUMBER),
                    "boolean" => Some(TypeStore::BOOLEAN),
                    "bigint" => Some(TypeStore::BIGINT),
                    "symbol" => Some(TypeStore::SYMBOL),
                    "undefined" => Some(TypeStore::UNDEFINED),
                    "function" => Some(crate::stdlib_bridge::ensure_stdlib_nominal(
                        &mut self.store,
                        "Function",
                    )),
                    _ => None,
                },
                GuardAtom::InNumDomain { .. } if !negated => Some(TypeStore::NUMBER),
                GuardAtom::InStrDomain { .. } | GuardAtom::InStringSet { .. } if !negated => {
                    Some(TypeStore::STRING)
                }
                GuardAtom::InBigIntDomain { .. } if !negated => Some(TypeStore::BIGINT),
                GuardAtom::InstanceOf { nominal_name, .. } if !negated => {
                    if nominal_name.as_ref() == "Array" {
                        Some(self.store.array(TypeStore::DYNAMIC_UNRESOLVED))
                    } else {
                        self.store
                            .module_nominal_instance_by_name(&nominal_name)
                            .or_else(|| {
                                self.store
                                    .stdlib_nominal_by_name(&nominal_name)
                                    .and_then(|n| self.store.nominal_instance_ty(n))
                            })
                    }
                }
                _ => None,
            };
            if let Some(t) = ty {
                result = Some(match result {
                    None => t,
                    Some(prev) => {
                        let m = self.store.meet(prev, t);
                        if m == TypeStore::NEVER { prev } else { m }
                    }
                });
            }
        }
        result
    }

    pub(in crate::infer) fn mark_unguarded_dynamic_param_use(
        &mut self,
        expr_id: lyze_hir::ExprId,
        env: &FlowEnv,
    ) {
        let lyze_hir::Expr::Ident { ref_id } = self.hir.exprs[expr_id.0 as usize] else {
            return;
        };
        let Some(b) = self.hir.references[ref_id.0 as usize].resolved else {
            return;
        };
        if env.get_binding(b) != TypeStore::DYNAMIC_PARAM {
            return;
        }
        let Some(frame) = self.param_demand_stack.last_mut() else {
            return;
        };
        if let Some(entry) = frame.entries.iter_mut().find(|e| e.binding == b) {
            entry.has_unguarded_dynamic_use = true;
        }
    }

    pub(in crate::infer) fn apply_param_demands_on_exit(
        &mut self,
        params: &mut Vec<ParamTy>,
        rest_param: &mut Option<TypeId>,
        summary: Option<&ExportedFnSummary>,
    ) -> Vec<ParamDemandEntry> {
        let Some(mut frame) = self.param_demand_stack.pop() else {
            let _ = self.chain_demand_stack.pop();
            return Vec::new();
        };
        self.fold_chain_and_eq_into_entries(&mut frame.entries);
        let saved_entries = frame.entries.clone();
        if params.is_empty()
            && *rest_param == Some(TypeStore::DYNAMIC_PARAM)
            && let Some(fwd) = frame.forwarded_sig
        {
            *params = fwd.params;
            *rest_param = fwd.rest_param;
            return saved_entries;
        }
        let mut per_param: rustc_hash::FxHashMap<usize, TypeId> = rustc_hash::FxHashMap::default();
        for (pidx, base_ty) in frame.base_demands {
            per_param
                .entry(pidx)
                .and_modify(|prev| {
                    let m = self.store.meet(*prev, base_ty);
                    if m != TypeStore::NEVER {
                        *prev = m;
                    }
                })
                .or_insert(base_ty);
        }
        for entry in frame.entries {
            if entry.is_rest && entry.pattern_steps.is_empty() {
                if *rest_param == Some(TypeStore::DYNAMIC_PARAM)
                    && let Some(d) = entry.demanded_ty
                {
                    *rest_param = Some(d);
                }
                continue;
            }
            let Some(mut d_ty) = entry.demanded_ty else {
                continue;
            };
            if let Some(def_eid) = entry.default_expr {
                let def_ty = self
                    .expr_types
                    .get(def_eid.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                self.hydrate_structural_members(def_ty, d_ty);
                let cert_rejected =
                    self.check_certified_downcast(def_eid, def_ty, d_ty, "parameter default");
                if !cert_rejected
                    && !self.store.is_gradual(def_ty)
                    && !matches!(self.store.get(def_ty), Ty::Unknown)
                    && !self.store.is_assignable(def_ty, d_ty)
                {
                    let msg = format!(
                        "Type `{}` is not assignable to parameter type `{}`",
                        self.store.display_concise(def_ty),
                        self.store.display_concise(d_ty)
                    );
                    self.emit(super::super::TypeDiagCode::TypeMismatch, def_eid, msg, None);
                }
            }
            if !entry.pattern_steps.is_empty() {
                d_ty = self.wrap_pattern_steps(&entry.pattern_steps, d_ty, entry.pattern_optional);
            } else if !entry.pattern_prefix.is_empty() {
                d_ty = self.wrap_chain_demand(&entry.pattern_prefix, d_ty, entry.pattern_optional);
            }
            if entry.pattern_prefix.is_empty() && entry.pattern_steps.is_empty() {
                let b = entry.binding;
                let idx = b.0 as usize;
                let effective_init = d_ty;
                if let Some(slot) = self.init_binding_types.get_mut(idx) {
                    *slot = effective_init;
                }
                if !self.reassigned_bindings.contains(&b) {
                    if let Some(slot) = self.base_binding_types.get_mut(idx) {
                        *slot = effective_init;
                    }
                } else {
                    let mut tys = vec![effective_init];
                    for w in self.write_log.iter().skip(frame.write_mark) {
                        if w.binding == b && w.ty != TypeStore::DYNAMIC_PARAM {
                            tys.push(w.ty);
                        }
                    }
                    let merged = self.store.union(tys);
                    if let Some(slot) = self.base_binding_types.get_mut(idx) {
                        *slot = merged;
                    }
                }
            }
            per_param
                .entry(entry.param_idx)
                .and_modify(|prev| {
                    let m = self.store.meet(*prev, d_ty);
                    if m != TypeStore::NEVER {
                        *prev = m;
                    }
                })
                .or_insert(d_ty);
        }
        for (i, param) in params.iter_mut().enumerate() {
            let is_open_empty = matches!(
                self.store.get(param.ty),
                Ty::Object(o) if o.open && o.nominal.is_none() && o.properties.is_empty()
            );
            if param.ty != TypeStore::DYNAMIC_PARAM && !is_open_empty {
                continue;
            }
            let guard_ty = summary.and_then(|s| self.extract_guard_base_param_ty(s, i));
            let demanded_ty = per_param.get(&i).copied();
            let combined = match (guard_ty, demanded_ty) {
                (Some(g), Some(d)) => {
                    let m = self.store.meet(g, d);
                    if m == TypeStore::NEVER { g } else { m }
                }
                (Some(g), None) => g,
                (None, Some(d)) => d,
                (None, None) => continue,
            };
            let has_undef = self.store.is_assignable(TypeStore::UNDEFINED, combined);
            if param.optional || has_undef {
                param.optional = true;
                let stripped = self.store.remove_undefined(combined);
                param.ty = if stripped == TypeStore::NEVER {
                    combined
                } else {
                    stripped
                };
            } else {
                param.ty = combined;
            }
        }
        saved_entries
    }
}
