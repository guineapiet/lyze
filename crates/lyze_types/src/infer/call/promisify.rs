use lyze_hir::{CallArg, Expr, ExprId};

use crate::ty::{CallableTy, FnSig, ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};

impl<'a> InferCtx<'a> {
    pub(super) fn try_infer_util_promisify(
        &mut self,
        callee: ExprId,
        args: &[CallArg],
        env: &mut FlowEnv,
    ) -> Option<TypeId> {
        if args.len() != 1 || args[0].is_spread() {
            return None;
        }
        let is_promisify_name = match &self.hir.exprs[callee.0 as usize] {
            Expr::Ident { ref_id } => {
                let r = &self.hir.references[ref_id.0 as usize];
                r.name.as_ref() == "promisify"
                    && r.resolved.is_some_and(|b| {
                        self.hir.bindings[b.0 as usize].kind == lyze_hir::BindingKind::Import
                    })
            }
            Expr::Member { prop, .. } => prop.as_ref() == "promisify",
            _ => false,
        };
        if !is_promisify_name {
            return None;
        }
        let callee_ty = self.infer_expr(callee, env, None);
        let is_node_promisify = matches!(
            self.store.get(callee_ty),
            Ty::Callable(c) if c.call_sigs.len() >= 2
        );
        if !is_node_promisify {
            return None;
        }
        let arg0 = args[0].expr_id();
        let arg_ty = self.infer_expr(arg0, env, None);
        let Ty::Callable(c) = self.store.get(arg_ty).clone() else {
            return None;
        };
        let mut out_sigs: Vec<FnSig> = Vec::new();
        for sig in &c.call_sigs {
            if let Some(psig) = promisify_fn_sig(&mut self.store, sig)
                && !out_sigs.iter().any(|existing| {
                    existing.params.len() == psig.params.len()
                        && existing.rest_param == psig.rest_param
                        && existing.ret == psig.ret
                        && existing
                            .params
                            .iter()
                            .zip(psig.params.iter())
                            .all(|(a, b)| a.ty == b.ty && a.optional == b.optional)
                })
            {
                out_sigs.push(psig);
            }
        }
        if out_sigs.is_empty() {
            return None;
        }
        Some(self.store.callable(CallableTy {
            call_sigs: out_sigs,
            ctor_sigs: Vec::new(),
            is_abstract_ctor: false,
            static_props: Vec::new(),
            prototype_ty: None,
            nominal: None,
            open: false,
        }))
    }
}

fn promisify_fn_sig(store: &mut TypeStore, sig: &FnSig) -> Option<FnSig> {
    let last = sig.params.last()?;
    let cb_ty = store.remove_nullish(last.ty);
    let Ty::Callable(cb_callable) = store.get(cb_ty).clone() else {
        return None;
    };
    let cb_sig = cb_callable.call_sigs.first()?;
    let inner_ret = if cb_sig.params.len() <= 1 {
        TypeStore::VOID
    } else if cb_sig.params.len() == 2 {
        cb_sig.params[1].ty
    } else if cb_sig.params.len() == 3
        && matches!(cb_sig.params[1].name.as_ref(), "stdout")
        && matches!(cb_sig.params[2].name.as_ref(), "stderr")
    {
        store.object(vec![
            PropTy {
                name: "stdout".into(),
                ty: cb_sig.params[1].ty,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
            PropTy {
                name: "stderr".into(),
                ty: cb_sig.params[2].ty,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
        ])
    } else {
        cb_sig.params[1].ty
    };
    let ret = store.promise(inner_ret);
    let params: Vec<ParamTy> = sig.params[..sig.params.len() - 1].to_vec();
    let mut out = FnSig::simple(params, sig.rest_param, ret);
    out.tp_base = sig.tp_base;
    out.tp_count = sig.tp_count;
    Some(out)
}
