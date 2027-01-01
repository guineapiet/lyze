use crate::summary::{ThrowState, eval_fn_summary};
use crate::ty::{DynamicReason, Ty, TypeId, TypeStore};

use super::InferCtx;

impl<'a> InferCtx<'a> {
    pub(super) fn eagerly_infer_fn_idents_in_literal(
        &mut self,
        expr_id: lyze_hir::ExprId,
        env: &mut super::FlowEnv,
    ) {
        self.eagerly_infer_fn_idents_depth(expr_id, env, 0);
    }

    fn eagerly_infer_fn_idents_depth(
        &mut self,
        expr_id: lyze_hir::ExprId,
        env: &mut super::FlowEnv,
        depth: u8,
    ) {
        if depth > 2 {
            return;
        }
        match self.hir.exprs[expr_id.0 as usize].clone() {
            lyze_hir::Expr::Ident { ref_id } => {
                if let Some(b) = self.hir.references[ref_id.0 as usize].resolved
                    && self.can_eagerly_infer_frame_fn(b)
                {
                    self.infer_frame_fn_decl(b, env, false);
                }
            }
            lyze_hir::Expr::Array(items) => {
                for item in items {
                    if let lyze_hir::ArrayItem::Expr(e) = item {
                        self.eagerly_infer_fn_idents_depth(e, env, depth + 1);
                    }
                }
            }
            lyze_hir::Expr::Object(props) => {
                for p in props {
                    if let lyze_hir::ObjectProp::Prop { value, .. } = p {
                        self.eagerly_infer_fn_idents_depth(value, env, depth + 1);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn is_assignable_with_summary(
        &mut self,
        src_ty: TypeId,
        dst_ty: TypeId,
    ) -> Result<bool, TypeId> {
        self.is_assignable_with_summary_depth(src_ty, dst_ty, 0)
    }

    fn is_assignable_with_summary_depth(
        &mut self,
        src_ty: TypeId,
        dst_ty: TypeId,
        depth: u8,
    ) -> Result<bool, TypeId> {
        if src_ty == dst_ty {
            return Ok(true);
        }
        if depth > 6 {
            return Ok(self.store.is_assignable(src_ty, dst_ty));
        }
        if let Ty::Union(src_members) = self.store.get(src_ty).clone() {
            for sm in src_members {
                match self.is_assignable_with_summary_depth(sm, dst_ty, depth + 1) {
                    Ok(true) => {}
                    Ok(false) => return Ok(false),
                    Err(refined) => return Err(refined),
                }
            }
            return Ok(true);
        }
        if let Ty::Union(members) = self.store.get(dst_ty).clone() {
            let mut first_err = None;
            for m in members {
                match self.is_assignable_with_summary_depth(src_ty, m, depth + 1) {
                    Ok(true) => return Ok(true),
                    Ok(false) => {}
                    Err(refined) => {
                        if first_err.is_none() {
                            first_err = Some(refined);
                        }
                    }
                }
            }
            if let Some(refined) = first_err {
                return Err(refined);
            }
            return Ok(self.store.is_assignable(src_ty, dst_ty));
        }
        if let (Ty::Object(so), Ty::Object(do_)) = (
            self.store.get(src_ty).clone(),
            self.store.get(dst_ty).clone(),
        ) && so.nominal.is_none()
            && do_.nominal.is_none()
        {
            if !self.store.is_assignable(src_ty, dst_ty) {
                return Ok(false);
            }
            for dp in &do_.properties {
                if let Some(sp) = so.properties.iter().find(|p| p.name == dp.name) {
                    match self.is_assignable_with_summary_depth(sp.ty, dp.ty, depth + 1) {
                        Ok(true) => {}
                        Ok(false) => return Ok(false),
                        Err(refined) => return Err(refined),
                    }
                }
            }
            return Ok(true);
        }
        if let (Ty::Array(se), Ty::Array(de)) = (
            self.store.get(src_ty).clone(),
            self.store.get(dst_ty).clone(),
        ) {
            return self.is_assignable_with_summary_depth(se, de, depth + 1);
        }
        if let (Ty::Tuple(sa), Ty::Tuple(da)) = (
            self.store.get(src_ty).clone(),
            self.store.get(dst_ty).clone(),
        ) && sa.len() == da.len()
        {
            for (se, de) in sa.into_iter().zip(da) {
                match self.is_assignable_with_summary_depth(se, de, depth + 1) {
                    Ok(true) => {}
                    Ok(false) => return Ok(false),
                    Err(refined) => return Err(refined),
                }
            }
            return Ok(true);
        }
        if let (Ty::Callable(sc), Ty::Callable(dc)) = (
            self.store.get(src_ty).clone(),
            self.store.get(dst_ty).clone(),
        ) && sc.call_sigs.len() == 1
            && dc.call_sigs.len() == 1
        {
            let ssig = &sc.call_sigs[0];
            let dsig = &dc.call_sigs[0];
            let is_unconstrained_ret = |ty: TypeId| {
                matches!(
                    self.store.get(ty),
                    Ty::Unknown | Ty::Dynamic(DynamicReason::UnannotatedParam) | Ty::TypeParam(_)
                )
            };
            let sret_is_unconstrained = match self.store.get(ssig.ret) {
                Ty::Promise(inner) => is_unconstrained_ret(*inner),
                _ => is_unconstrained_ret(ssig.ret),
            };
            if sret_is_unconstrained
                && let Some(summary) = ssig.summary.as_deref()
                && !matches!(
                    self.store.get(dsig.ret),
                    Ty::Void | Ty::Unknown | Ty::Any | Ty::Dynamic(_)
                )
                && !self.store.contains_type_param(dsig.ret)
                && !dsig.params.iter().any(|p| {
                    self.store.is_gradual(p.ty)
                        || matches!(self.store.get(p.ty), Ty::Unknown)
                        || self.store.contains_type_param(p.ty)
                })
            {
                for (sp, dp) in ssig.params.iter().zip(dsig.params.iter()) {
                    if !self.store.is_gradual(sp.ty)
                        && !matches!(self.store.get(sp.ty), Ty::Unknown)
                        && !self.store.contains_type_param(sp.ty)
                        && !self.store.is_assignable(dp.ty, sp.ty)
                    {
                        return Ok(false);
                    }
                }
                let d_arg_tys: Vec<TypeId> = dsig.params.iter().map(|p| p.ty).collect();
                let eval_res = eval_fn_summary(&mut self.store, summary, &d_arg_tys, 0);
                if !eval_res.violations.is_empty() {
                    return Ok(false);
                }
                if matches!(eval_res.throw_state, ThrowState::Always(_)) {
                    let mut refined = ssig.clone();
                    refined.params = dsig.params.clone();
                    refined.ret = TypeStore::NEVER;
                    let refined_ty = self.store.function(refined);
                    return Err(refined_ty);
                }
                if !matches!(self.store.get(eval_res.ret), Ty::Unknown) {
                    if self.store.is_assignable(eval_res.ret, dsig.ret) {
                        return Ok(true);
                    }
                    let mut refined = ssig.clone();
                    refined.params = dsig.params.clone();
                    refined.ret = eval_res.ret;
                    let refined_ty = self.store.function(refined);
                    return Err(refined_ty);
                }
            }
        }
        Ok(self.store.is_assignable(src_ty, dst_ty))
    }
}
