use lyze_hir::{BindingId, Expr, ExprId};

use crate::summary::{ParamElemWrite, ParamMutation, eval_summary_sym};
use crate::ty::{FnSig, Ty, TypeId, TypeStore, import_ty};

use crate::infer::{FlowEnv, InferCtx, TypeDiagCode};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn widening_eligible_unannotated_array(
        &self,
        arg_expr: ExprId,
        env: &FlowEnv,
    ) -> Option<(BindingId, TypeId)> {
        if self.options.certified {
            return None;
        }
        let Expr::Ident { ref_id } = self.hir.exprs[arg_expr.0 as usize] else {
            return None;
        };
        let b = self.hir.references[ref_id.0 as usize].resolved?;
        if !self.unannotated_arr_lit_bindings.contains(&b)
            || self.annotated_var_types.contains_key(&b)
            || self.jsdoc_map.get(&b).is_some_and(|j| j.type_ann.is_some())
            || env
                .heap
                .binding_alloc(b)
                .is_some_and(|alloc| env.heap.is_frozen(alloc))
        {
            return None;
        }
        let Ty::Array(cur_elem) = self.store.get(env.get_binding(b)) else {
            return None;
        };
        Some((b, *cur_elem))
    }

    pub(in crate::infer) fn written_elem_ty_for_param(
        &mut self,
        sig: &FnSig,
        param_idx: usize,
        expected_param_ty: TypeId,
        arg_tys: &[TypeId],
    ) -> Option<TypeId> {
        let summary = sig.summary.as_deref()?;
        let is_elem_write = summary
            .params
            .get(param_idx)
            .is_some_and(|c| c.mutation == ParamMutation::ElemWrite);
        if !is_elem_write {
            return None;
        }
        let mut collected = Vec::new();
        for w in &summary.param_elem_writes {
            if let ParamElemWrite::Elem {
                param,
                sym,
                fallback,
            } = w
                && *param as usize == param_idx
            {
                let mut picked = None;
                if let Some(s) = sym {
                    let ev = eval_summary_sym(&mut self.store, summary, *s, arg_tys);
                    if !matches!(self.store.get(ev), Ty::Unknown | Ty::Never)
                        && !self.store.is_gradual(ev)
                    {
                        picked = Some(self.store.widen_union_literals(ev));
                    }
                }
                if picked.is_none() {
                    let fb = import_ty(&mut self.store, fallback);
                    if !matches!(self.store.get(fb), Ty::Unknown | Ty::Never)
                        && !self.store.is_gradual(fb)
                    {
                        picked = Some(self.store.widen_union_literals(fb));
                    }
                }
                if let Some(t) = picked {
                    collected.push(t);
                }
            } else if let ParamElemWrite::SpreadElem {
                param,
                sym,
                fallback,
            } = w
                && *param as usize == param_idx
            {
                let mut picked = None;
                if let Some(s) = sym {
                    let ev = eval_summary_sym(&mut self.store, summary, *s, arg_tys);
                    if let Some(elem) = self.store.iterable_elem_ty(ev)
                        && !matches!(self.store.get(elem), Ty::Unknown | Ty::Never)
                        && !self.store.is_gradual(elem)
                    {
                        picked = Some(self.store.widen_union_literals(elem));
                    }
                }
                if picked.is_none() {
                    let fb = import_ty(&mut self.store, fallback);
                    if !matches!(self.store.get(fb), Ty::Unknown | Ty::Never)
                        && !self.store.is_gradual(fb)
                    {
                        picked = Some(self.store.widen_union_literals(fb));
                    }
                }
                if let Some(t) = picked {
                    collected.push(t);
                }
            }
        }
        if !collected.is_empty() {
            return Some(self.store.union(collected));
        }
        match self.store.get(expected_param_ty) {
            Ty::Array(dst_elem) | Ty::Set(dst_elem) => Some(*dst_elem),
            Ty::Map(dk, dv) => Some(self.store.intern(Ty::Tuple(vec![*dk, *dv]))),
            _ => Some(TypeStore::UNKNOWN),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_mutable_container_invariance(
        &mut self,
        arg_expr: ExprId,
        at: TypeId,
        exp: TypeId,
        sig: &FnSig,
        param_idx: usize,
        arg_tys: &[TypeId],
    ) {
        match (self.store.get(at).clone(), self.store.get(exp).clone()) {
            (Ty::Array(_), _) | (Ty::Set(_), _) | (Ty::Tuple(_), _) => {
                let src_elem = match self.store.get(at).clone() {
                    Ty::Array(e) | Ty::Set(e) => e,
                    Ty::Tuple(ts) => {
                        if ts.is_empty() {
                            return;
                        }
                        let widened: Vec<TypeId> = ts
                            .into_iter()
                            .map(|t| self.store.widen_union_literals(t))
                            .collect();
                        self.store.union(widened)
                    }
                    _ => return,
                };
                let Some(written_elem) =
                    self.written_elem_ty_for_param(sig, param_idx, exp, arg_tys)
                else {
                    return;
                };
                let check_elem = if matches!(self.store.get(written_elem), Ty::Unknown) {
                    match self.store.get(exp) {
                        Ty::Array(de) | Ty::Set(de) => *de,
                        _ => written_elem,
                    }
                } else {
                    written_elem
                };
                if !self.store.is_gradual(src_elem)
                    && !matches!(self.store.get(src_elem), Ty::Unknown)
                    && !self.store.is_gradual(check_elem)
                    && !matches!(self.store.get(check_elem), Ty::Unknown)
                    && !self.store.is_assignable(check_elem, src_elem)
                {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        arg_expr,
                        format!(
                            "Cannot pass `{}` to mutating parameter of type `{}` because element type `{}` is not assignable to `{}`",
                            self.store.display_concise(at),
                            self.store.display_concise(exp),
                            self.store.display_concise(check_elem),
                            self.store.display_concise(src_elem)
                        ),
                        None,
                    );
                }
            }
            (Ty::Map(sk, sv), Ty::Map(dk, dv)) => {
                let Some(summary) = sig.summary.as_deref() else {
                    return;
                };
                let is_elem_write = summary
                    .params
                    .get(param_idx)
                    .is_some_and(|c| c.mutation == ParamMutation::ElemWrite);
                if !is_elem_write {
                    return;
                }
                let mut written_keys = Vec::new();
                let mut written_vals = Vec::new();
                for w in &summary.param_elem_writes {
                    if let ParamElemWrite::MapEntry {
                        param,
                        key_sym,
                        val_sym,
                        key_fallback,
                        val_fallback,
                    } = w
                        && *param as usize == param_idx
                    {
                        let wk = key_sym
                            .map(|s| eval_summary_sym(&mut self.store, summary, s, arg_tys))
                            .filter(|&t| {
                                !matches!(self.store.get(t), Ty::Unknown | Ty::Never)
                                    && !self.store.is_gradual(t)
                            })
                            .unwrap_or_else(|| import_ty(&mut self.store, key_fallback));
                        let wv = val_sym
                            .map(|s| eval_summary_sym(&mut self.store, summary, s, arg_tys))
                            .filter(|&t| {
                                !matches!(self.store.get(t), Ty::Unknown | Ty::Never)
                                    && !self.store.is_gradual(t)
                            })
                            .unwrap_or_else(|| import_ty(&mut self.store, val_fallback));
                        written_keys.push(self.store.widen_union_literals(wk));
                        written_vals.push(self.store.widen_union_literals(wv));
                    }
                }
                let (check_k, check_v) = if !written_keys.is_empty() || !written_vals.is_empty() {
                    let ck = if written_keys.is_empty() {
                        dk
                    } else {
                        self.store.union(written_keys)
                    };
                    let cv = if written_vals.is_empty() {
                        dv
                    } else {
                        self.store.union(written_vals)
                    };
                    (ck, cv)
                } else {
                    (dk, dv)
                };
                let ok_k = self.store.is_gradual(sk)
                    || matches!(self.store.get(sk), Ty::Unknown)
                    || self.store.is_gradual(check_k)
                    || matches!(self.store.get(check_k), Ty::Unknown)
                    || self.store.is_assignable(check_k, sk);
                let ok_v = self.store.is_gradual(sv)
                    || matches!(self.store.get(sv), Ty::Unknown)
                    || self.store.is_gradual(check_v)
                    || matches!(self.store.get(check_v), Ty::Unknown)
                    || self.store.is_assignable(check_v, sv);
                if !ok_k || !ok_v {
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        arg_expr,
                        format!(
                            "Cannot pass `{}` to mutating parameter of type `{}`",
                            self.store.display_concise(at),
                            self.store.display_concise(exp)
                        ),
                        None,
                    );
                }
            }
            _ => {}
        }
    }
}
