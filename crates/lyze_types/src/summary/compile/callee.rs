use lyze_hir::{CallArg, Expr, ExprId};

use crate::domain::NumDomain;
use crate::ty::ExportedTy;

use super::super::ir::{
    BddArena, CallbackTemporal, GuardId, ParamMutation, SymId, SymNode, ThrowKind,
};
use super::SummaryCompiler;

#[allow(clippy::too_many_arguments)]
pub fn compile_fn_summary(
    hir: &lyze_hir::HirUnit,
    store: &crate::ty::TypeStore,
    expr_types: &[crate::ty::TypeId],
    known_summaries: &rustc_hash::FxHashMap<
        lyze_hir::BindingId,
        Option<std::sync::Arc<super::super::ir::ExportedFnSummary>>,
    >,
    external_summaries: &rustc_hash::FxHashSet<lyze_hir::BindingId>,
    existing_throw_messages: &std::collections::HashMap<Box<str>, Box<str>>,
    fn_name: &str,
    func: &lyze_hir::FunctionData,
    jsdoc_throws: &[crate::ty::TypeId],
) -> super::CompiledSummary {
    let empty = rustc_hash::FxHashMap::default();
    super::compile_fn_summary_with_outer_tps(
        hir,
        store,
        expr_types,
        known_summaries,
        external_summaries,
        existing_throw_messages,
        fn_name,
        func,
        jsdoc_throws,
        &empty,
    )
}

impl<'a> SummaryCompiler<'a> {
    pub(super) fn bind_param_pattern_syms(
        nodes: &mut Vec<SymNode>,
        node_map: &mut rustc_hash::FxHashMap<SymNode, SymId>,
        local_syms: &mut rustc_hash::FxHashMap<lyze_hir::BindingId, SymId>,
        pat: &lyze_hir::Pattern,
        parent_sid: SymId,
        depth: u8,
    ) {
        if depth > 4 || nodes.len() >= 120 {
            return;
        }
        match pat {
            lyze_hir::Pattern::Ident(b) => {
                local_syms.insert(*b, parent_sid);
            }
            lyze_hir::Pattern::Object { props, .. } => {
                for (key, value, default) in props {
                    if default.is_some() {
                        continue;
                    }
                    let node = SymNode::Prop {
                        base: parent_sid,
                        key: key.clone(),
                    };
                    let sid = if let Some(&existing) = node_map.get(&node) {
                        existing
                    } else {
                        let id = SymId(nodes.len() as u16);
                        nodes.push(node.clone());
                        node_map.insert(node, id);
                        id
                    };
                    Self::bind_param_pattern_syms(
                        nodes,
                        node_map,
                        local_syms,
                        value,
                        sid,
                        depth + 1,
                    );
                }
            }
            lyze_hir::Pattern::Array { elements, .. } => {
                for (idx, (pat_opt, default)) in elements.iter().enumerate() {
                    let Some(elem_pat) = pat_opt else {
                        continue;
                    };
                    if default.is_some() {
                        continue;
                    }
                    let node = SymNode::Prop {
                        base: parent_sid,
                        key: idx.to_string().into(),
                    };
                    let sid = if let Some(&existing) = node_map.get(&node) {
                        existing
                    } else {
                        let id = SymId(nodes.len() as u16);
                        nodes.push(node.clone());
                        node_map.insert(node, id);
                        id
                    };
                    Self::bind_param_pattern_syms(
                        nodes,
                        node_map,
                        local_syms,
                        elem_pat,
                        sid,
                        depth + 1,
                    );
                }
            }
            lyze_hir::Pattern::Other => {}
        }
    }

    pub(super) fn compile_function_expr(
        &mut self,
        expr_id: ExprId,
        path_guard: GuardId,
    ) -> (SymId, GuardId) {
        if self.nodes.len() < 48
            && let Some(&ty_id) = self.expr_types.get(expr_id.0 as usize)
            && let crate::ty::Ty::Callable(c) = self.store.get(ty_id)
            && c.call_sigs.len() == 1
            && c.ctor_sigs.is_empty()
            && c.static_props.is_empty()
            && c.call_sigs[0].params.len() <= 8
            && !self.store.contains_epistemic_taint(ty_id)
        {
            let mut exported = crate::ty::export_ty(self.store, ty_id);
            if let ExportedTy::Callable(ref mut ec) = exported {
                for s in &mut ec.call_sigs {
                    s.summary = None;
                }
                return (self.intern_const(exported), path_guard);
            }
        }
        self.has_opaque_return = true;
        (self.intern_const(ExportedTy::Unknown), path_guard)
    }

    pub(super) fn compile_object_expr(
        &mut self,
        props: &[lyze_hir::ObjectProp],
        path_guard: GuardId,
    ) -> (SymId, GuardId) {
        if props.len() > 16
            || self.nodes.len() >= 64
            || !props
                .iter()
                .all(|p| matches!(p, lyze_hir::ObjectProp::Prop { .. }))
        {
            return (self.intern_const(ExportedTy::Unknown), path_guard);
        }
        let mut cur_g = path_guard;
        let mut fields = Vec::with_capacity(props.len());
        for p in props {
            if let lyze_hir::ObjectProp::Prop { key, value } = p {
                let (val_sym, next_g) = self.compile_expr(*value, cur_g);
                let is_lossy = matches!(
                    self.nodes.get(val_sym.0 as usize),
                    Some(SymNode::Const(ExportedTy::Unknown))
                ) || matches!(
                    self.nodes.get(val_sym.0 as usize),
                    Some(SymNode::Const(ExportedTy::Array(elem)))
                        if matches!(elem.as_ref(), ExportedTy::Never)
                );
                if is_lossy {
                    return (self.intern_const(ExportedTy::Unknown), path_guard);
                }
                fields.push((key.clone(), val_sym));
                cur_g = next_g;
            }
        }
        (self.intern_node(SymNode::Object(fields)), cur_g)
    }

    pub(super) fn compile_tuple_expr(
        &mut self,
        items: &[lyze_hir::ArrayItem],
        path_guard: GuardId,
    ) -> (SymId, GuardId) {
        if items.is_empty()
            || items.len() > 16
            || self.nodes.len() >= 64
            || !items
                .iter()
                .all(|i| matches!(i, lyze_hir::ArrayItem::Expr(_)))
        {
            return (self.intern_const(ExportedTy::Unknown), path_guard);
        }
        let mut cur_g = path_guard;
        let mut elems = Vec::with_capacity(items.len());
        for item in items {
            if let lyze_hir::ArrayItem::Expr(e) = item {
                let (val_sym, next_g) = self.compile_expr(*e, cur_g);
                let is_lossy = matches!(
                    self.nodes.get(val_sym.0 as usize),
                    Some(SymNode::Const(ExportedTy::Unknown))
                );
                if is_lossy {
                    return (self.intern_const(ExportedTy::Unknown), path_guard);
                }
                elems.push(val_sym);
                cur_g = next_g;
            }
        }
        (self.intern_node(SymNode::Tuple(elems)), cur_g)
    }

    pub(super) fn sym_depends_on_input(&self, sym: SymId) -> bool {
        let mut stack = vec![(sym, 0u8)];
        let mut seen = Vec::new();
        while let Some((cur, depth)) = stack.pop() {
            if depth > 16 || seen.contains(&cur) {
                continue;
            }
            seen.push(cur);
            let Some(node) = self.nodes.get(cur.0 as usize) else {
                continue;
            };
            match node {
                SymNode::Param(_) | SymNode::This => return true,
                SymNode::Prop { base, .. } => stack.push((*base, depth + 1)),
                SymNode::Unary { arg, .. } => stack.push((*arg, depth + 1)),
                SymNode::Binary { lhs, rhs, .. } => {
                    stack.push((*lhs, depth + 1));
                    stack.push((*rhs, depth + 1));
                }
                SymNode::Object(fields) => {
                    for (_, s) in fields {
                        stack.push((*s, depth + 1));
                    }
                }
                SymNode::Tuple(elems) => {
                    for &s in elems {
                        stack.push((s, depth + 1));
                    }
                }
                SymNode::Phi(branches) => {
                    for (_, s) in branches {
                        stack.push((*s, depth + 1));
                    }
                }
                SymNode::CallMethod { receiver, args, .. } => {
                    stack.push((*receiver, depth + 1));
                    for &a in args {
                        stack.push((a, depth + 1));
                    }
                }
                SymNode::CallCallee { args, .. } => {
                    for &a in args {
                        stack.push((a, depth + 1));
                    }
                }
                SymNode::Const(_) => {}
            }
        }
        false
    }

    pub(super) fn compile_call_expr(
        &mut self,
        callee: ExprId,
        args: &[CallArg],
        path_guard: GuardId,
    ) -> (SymId, GuardId) {
        let hir = self.hir;
        if let Expr::Member { object, prop, .. } = &hir.exprs[callee.0 as usize] {
            if let Expr::Ident { ref_id } = &hir.exprs[object.0 as usize] {
                let name = hir.references[ref_id.0 as usize].name.as_ref();
                if name == "console" {
                    return (self.intern_const(ExportedTy::Undefined), path_guard);
                }
                if name == "Math"
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && prop.as_ref() == "random"
                {
                    return (
                        self.intern_const(ExportedTy::RefinedNumber(NumDomain::unit_open_hi())),
                        path_guard,
                    );
                }
                if name == "Math"
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && let Some(res) = self.try_compile_math_minmax(prop, args, path_guard)
                {
                    return res;
                }
                if name == "Date"
                    && hir.references[ref_id.0 as usize].resolved.is_none()
                    && prop.as_ref() == "now"
                {
                    return (
                        self.intern_const(ExportedTy::RefinedNumber(NumDomain::closed(
                            0.0,
                            8_640_000_000_000_000.0,
                            true,
                            crate::domain::NanState::Absent,
                        ))),
                        path_guard,
                    );
                }
            }
            let (recv, mut cur_guard) = self.compile_expr(*object, path_guard);
            let mut arg_syms = Vec::with_capacity(args.len());
            for &a in args {
                let (s, next_g) = self.compile_expr(a.expr_id(), cur_guard);
                arg_syms.push(s);
                cur_guard = next_g;
            }
            if let Some(pidx) = self.sym_param_index(recv) {
                self.contracts[pidx].calls_methods = true;
                match prop.as_ref() {
                    "push" | "unshift" if !args.is_empty() => {
                        for (&a, &s) in args.iter().zip(arg_syms.iter()) {
                            if a.is_spread() {
                                let fb = self
                                    .expr_types
                                    .get(a.expr_id().0 as usize)
                                    .and_then(|&t| match self.store.get(t) {
                                        crate::ty::Ty::Array(e) | crate::ty::Ty::Set(e) => Some(*e),
                                        _ => None,
                                    })
                                    .map(|e| crate::ty::export_ty_nominal_ref(self.store, e))
                                    .unwrap_or(ExportedTy::Unknown);
                                self.record_param_spread_elem_write(pidx as u8, Some(s), fb);
                            } else {
                                let d_ty = self.resolve_widen_delta_ty(s, a.expr_id());
                                self.record_param_elem_write(pidx as u8, Some(s), d_ty);
                            }
                        }
                    }
                    "push" | "unshift" => {
                        self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                            ParamMutation::ReadOnly => ParamMutation::LengthGrowOnly,
                            other => other,
                        };
                    }
                    "splice" if args.len() > 2 => {
                        for (&a, &s) in args[2..].iter().zip(arg_syms[2..].iter()) {
                            let d_ty = self.resolve_widen_delta_ty(s, a.expr_id());
                            self.record_param_elem_write(pidx as u8, Some(s), d_ty);
                        }
                    }
                    "fill" | "add" if !args.is_empty() => {
                        let d_ty = self.resolve_widen_delta_ty(arg_syms[0], args[0].expr_id());
                        self.record_param_elem_write(pidx as u8, Some(arg_syms[0]), d_ty);
                    }
                    "set" | "getOrInsert" if args.len() >= 2 => {
                        let k_ty = self.resolve_widen_delta_ty(arg_syms[0], args[0].expr_id());
                        let v_ty = self.resolve_widen_delta_ty(arg_syms[1], args[1].expr_id());
                        self.record_param_map_entry_write(
                            pidx as u8,
                            Some(arg_syms[0]),
                            Some(arg_syms[1]),
                            k_ty,
                            v_ty,
                        );
                    }
                    "pop" | "shift" | "splice" | "sort" | "reverse" => {
                        self.contracts[pidx].mutation = match self.contracts[pidx].mutation {
                            ParamMutation::ElemWrite => ParamMutation::ElemWrite,
                            _ => ParamMutation::MayMutate,
                        };
                    }
                    _ => {}
                }
            }
            if matches!(prop.as_ref(), "take" | "drop")
                && let Some(&limit_sym) = arg_syms.first()
            {
                let zero_sym = self.intern_const(ExportedTy::NumberLiteral(0.0_f64.to_bits()));
                let is_neg = self.bdd.atom(super::super::ir::GuardAtom::RelCmp {
                    mask: crate::domain::CmpMask::lt(),
                    lhs: limit_sym,
                    rhs: zero_sym,
                });
                let is_nan = self.bdd.atom(super::super::ir::GuardAtom::InNumDomain {
                    sym: limit_sym,
                    domain: NumDomain::explicit_nan(),
                });
                let bad_limit = self.bdd.or(is_neg, is_nan);
                let throw_guard = self.bdd.and(cur_guard, bad_limit);
                if !self.bdd.is_false(throw_guard) {
                    self.push_throw(
                        throw_guard,
                        super::super::ir::ErrShape::Nominal("RangeError".into()),
                        ThrowKind::DomainFailure,
                    );
                    let ok_limit = self.bdd.not(bad_limit);
                    cur_guard = self.bdd.and(cur_guard, ok_limit);
                }
            }
            if matches!(
                prop.as_ref(),
                "startsWith" | "endsWith" | "includes" | "trim" | "test"
            ) || (self.sym_depends_on_input(recv) && self.nodes.len() < 128)
            {
                return (
                    self.intern_node(SymNode::CallMethod {
                        receiver: recv,
                        method: prop.clone(),
                        args: arg_syms,
                    }),
                    cur_guard,
                );
            }
            self.has_opaque_return = true;
            return (self.intern_const(ExportedTy::Unknown), cur_guard);
        }

        if let Expr::Ident { ref_id } = &hir.exprs[callee.0 as usize]
            && hir.references[ref_id.0 as usize].resolved.is_none()
            && hir.references[ref_id.0 as usize].name.as_ref() == "BigInt"
        {
            let mut cur_guard = path_guard;
            for &a in args {
                let (_, next_g) = self.compile_expr(a.expr_id(), cur_guard);
                cur_guard = next_g;
            }
            return (self.intern_const(ExportedTy::BigInt), cur_guard);
        }

        let mut cur_guard = path_guard;
        let mut arg_syms = Vec::with_capacity(args.len());
        for &a in args {
            let (s, next_g) = self.compile_expr(a.expr_id(), cur_guard);
            arg_syms.push(s);
            cur_guard = next_g;
        }

        if let Expr::Ident { ref_id } = hir.exprs[callee.0 as usize]
            && let Some(b) = hir.references[ref_id.0 as usize].resolved
        {
            if let Some(&pidx) = self.param_bindings.get(&b) {
                self.contracts[pidx as usize].callback =
                    match self.contracts[pidx as usize].callback {
                        CallbackTemporal::NotCalled => CallbackTemporal::SyncOnce,
                        CallbackTemporal::SyncOnce => CallbackTemporal::SyncMany,
                        other => other,
                    };
                return (
                    self.intern_node(SymNode::CallCallee {
                        summary_ref: None,
                        callee_param: Some(pidx),
                        args: arg_syms,
                    }),
                    cur_guard,
                );
            }
            if let Some(Some(callee_sum)) = self.known_summaries.get(&b).cloned() {
                for (callee_pidx, c_contract) in callee_sum.params.iter().enumerate() {
                    let Some(&arg_sym) = arg_syms.get(callee_pidx) else {
                        continue;
                    };
                    let Some(caller_pidx) = self.sym_param_index(arg_sym) else {
                        continue;
                    };
                    if c_contract.mutation == ParamMutation::ElemWrite {
                        self.contracts[caller_pidx].mutation = ParamMutation::ElemWrite;
                    } else if c_contract.mutation != ParamMutation::ReadOnly
                        && self.contracts[caller_pidx].mutation == ParamMutation::ReadOnly
                    {
                        self.contracts[caller_pidx].mutation = c_contract.mutation;
                    }
                    for w in &callee_sum.param_elem_writes {
                        match w {
                            super::super::ir::ParamElemWrite::SpreadElem {
                                param,
                                sym,
                                fallback,
                            } if *param as usize == callee_pidx => {
                                let remapped = sym.map(|s| {
                                    self.import_callee_sym(&callee_sum.nodes, s, &arg_syms, 0)
                                });
                                self.record_param_spread_elem_write(
                                    caller_pidx as u8,
                                    remapped,
                                    fallback.clone(),
                                );
                            }
                            super::super::ir::ParamElemWrite::Elem {
                                param,
                                sym,
                                fallback,
                            } if *param as usize == callee_pidx => {
                                let remapped = sym.map(|s| {
                                    self.import_callee_sym(&callee_sum.nodes, s, &arg_syms, 0)
                                });
                                self.record_param_elem_write(
                                    caller_pidx as u8,
                                    remapped,
                                    fallback.clone(),
                                );
                            }
                            super::super::ir::ParamElemWrite::MapEntry {
                                param,
                                key_sym,
                                val_sym,
                                key_fallback,
                                val_fallback,
                            } if *param as usize == callee_pidx => {
                                let rk = key_sym.map(|s| {
                                    self.import_callee_sym(&callee_sum.nodes, s, &arg_syms, 0)
                                });
                                let rv = val_sym.map(|s| {
                                    self.import_callee_sym(&callee_sum.nodes, s, &arg_syms, 0)
                                });
                                self.record_param_map_entry_write(
                                    caller_pidx as u8,
                                    rk,
                                    rv,
                                    key_fallback.clone(),
                                    val_fallback.clone(),
                                );
                            }
                            _ => {}
                        }
                    }
                    for (cp, prop, d_ty) in &callee_sum.param_field_deltas {
                        if *cp as usize == callee_pidx {
                            self.record_param_field_delta(
                                caller_pidx as u8,
                                prop.clone(),
                                d_ty.clone(),
                            );
                        }
                    }
                }
                let callee_name = self.hir.bindings[b.0 as usize].name.as_ref();
                for gt in &callee_sum.throws {
                    let remapped_g = self.import_callee_guard(
                        &callee_sum.nodes,
                        &callee_sum.bdd,
                        gt.guard,
                        &arg_syms,
                    );
                    let combined = self.bdd.and(cur_guard, remapped_g);
                    let kind =
                        if self.in_typeof_branch && gt.err_shape.display_name() == "TypeError" {
                            ThrowKind::GuardCheck
                        } else {
                            gt.kind
                        };
                    self.push_throw(combined, gt.err_shape.clone(), kind);
                    if !self.bdd.is_false(combined) {
                        let key = format!("{callee_name}::{}", gt.err_shape.display_name());
                        if let Some(msg) = self.existing_throw_messages.get(key.as_str()) {
                            self.record_throw_message(gt.err_shape.display_name(), msg);
                        }
                    }
                }
                let remapped_ret = self.import_callee_guard(
                    &callee_sum.nodes,
                    &callee_sum.bdd,
                    callee_sum.can_return,
                    &arg_syms,
                );
                let post_guard = self.bdd.and(cur_guard, remapped_ret);
                if self.external_summaries.contains(&b) {
                    self.has_opaque_return = true;
                    return (self.intern_const(ExportedTy::Unknown), post_guard);
                }
                return (
                    self.intern_node(SymNode::CallCallee {
                        summary_ref: Some(callee_sum),
                        callee_param: None,
                        args: arg_syms,
                    }),
                    post_guard,
                );
            }
        }

        self.has_opaque_return = true;
        (self.intern_const(ExportedTy::Unknown), cur_guard)
    }

    pub(super) fn import_callee_guard(
        &mut self,
        callee_nodes: &[SymNode],
        callee_bdd: &BddArena,
        g: GuardId,
        arg_syms: &[SymId],
    ) -> GuardId {
        if g == GuardId::FALSE {
            return GuardId::FALSE;
        }
        if g == GuardId::TRUE {
            return GuardId::TRUE;
        }
        let Some(node) = callee_bdd.node(g).cloned() else {
            return GuardId::TRUE;
        };
        let Some(atom) = callee_bdd.atoms.get(node.atom_idx as usize).cloned() else {
            return GuardId::TRUE;
        };
        let remapped = atom.remap_syms(|s| self.import_callee_sym(callee_nodes, s, arg_syms, 0));
        let a_id = self.bdd.atom(remapped);
        let na_id = self.bdd.not(a_id);
        let hi = self.import_callee_guard(callee_nodes, callee_bdd, node.high, arg_syms);
        let lo = self.import_callee_guard(callee_nodes, callee_bdd, node.low, arg_syms);
        let t = self.bdd.and(a_id, hi);
        let f = self.bdd.and(na_id, lo);
        self.bdd.or(t, f)
    }

    fn import_callee_sym(
        &mut self,
        callee_nodes: &[SymNode],
        s: SymId,
        arg_syms: &[SymId],
        depth: u8,
    ) -> SymId {
        if depth > 6 {
            return self.intern_const(ExportedTy::Unknown);
        }
        match callee_nodes.get(s.0 as usize) {
            Some(SymNode::Param(pidx)) => arg_syms
                .get(*pidx as usize)
                .copied()
                .unwrap_or_else(|| self.intern_const(ExportedTy::Undefined)),
            Some(SymNode::Const(exp)) => self.intern_const(exp.clone()),
            Some(SymNode::Prop { base, key }) => {
                let base_id = *base;
                let key = key.clone();
                let nb = self.import_callee_sym(callee_nodes, base_id, arg_syms, depth + 1);
                self.intern_node(SymNode::Prop { base: nb, key })
            }
            Some(SymNode::Unary { op, arg }) => {
                let op = *op;
                let arg_id = *arg;
                let na = self.import_callee_sym(callee_nodes, arg_id, arg_syms, depth + 1);
                self.intern_node(SymNode::Unary { op, arg: na })
            }
            Some(SymNode::Binary { op, lhs, rhs }) => {
                let op = *op;
                let lhs_id = *lhs;
                let rhs_id = *rhs;
                let nl = self.import_callee_sym(callee_nodes, lhs_id, arg_syms, depth + 1);
                let nr = self.import_callee_sym(callee_nodes, rhs_id, arg_syms, depth + 1);
                self.intern_node(SymNode::Binary {
                    op,
                    lhs: nl,
                    rhs: nr,
                })
            }
            _ => self.intern_const(ExportedTy::Unknown),
        }
    }
}
