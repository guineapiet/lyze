use std::collections::BTreeMap;

use lyze_hir::{JsDocInfo, TypeExpr};
use rustc_hash::FxHashMap;

use crate::ty::{ArityMode, FnCallKind, FnSig, NominalId, ParamTy, TypeId, TypeStore};

use super::super::InferCtx;
use super::PropEntry;

fn type_expr_has_utility(expr: &TypeExpr) -> bool {
    match expr {
        TypeExpr::Partial(_)
        | TypeExpr::Required(_)
        | TypeExpr::Readonly(_)
        | TypeExpr::Pick(_, _)
        | TypeExpr::Omit(_, _) => true,
        TypeExpr::Array(inner)
        | TypeExpr::Promise(inner)
        | TypeExpr::Set(inner)
        | TypeExpr::KeyOf(inner) => type_expr_has_utility(inner),
        TypeExpr::Union(items) | TypeExpr::Intersection(items) | TypeExpr::Tuple(items) => {
            items.iter().any(type_expr_has_utility)
        }
        TypeExpr::Map(k, v) | TypeExpr::Record(k, v) => {
            type_expr_has_utility(k) || type_expr_has_utility(v)
        }
        TypeExpr::Object {
            props,
            index_sig,
            ctor_sig,
        } => {
            props.iter().any(|p| type_expr_has_utility(&p.ty))
                || index_sig.as_ref().is_some_and(|v| type_expr_has_utility(v))
                || ctor_sig.as_ref().is_some_and(|sig| {
                    sig.params.iter().any(|p| type_expr_has_utility(&p.ty))
                        || type_expr_has_utility(&sig.ret)
                })
        }
        TypeExpr::Named { args, .. } | TypeExpr::Import { args, .. } => {
            args.iter().any(type_expr_has_utility)
        }
        TypeExpr::Function(sig) => {
            sig.params.iter().any(|p| type_expr_has_utility(&p.ty))
                || type_expr_has_utility(&sig.ret)
        }
        _ => false,
    }
}

fn jsdoc_has_utility(jsdoc: &JsDocInfo) -> bool {
    jsdoc
        .params
        .iter()
        .any(|p| p.ty.as_ref().is_some_and(type_expr_has_utility))
        || jsdoc.returns.as_ref().is_some_and(type_expr_has_utility)
}

impl<'a> InferCtx<'a> {
    pub(super) fn specialize_inherited_utility_methods(
        &mut self,
        nom: NominalId,
        parent_nom: Option<NominalId>,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        let Some(p_nom) = parent_nom else {
            return;
        };
        let Some(subst) = self.store.nominal_super_type_args(nom).map(|s| s.to_vec()) else {
            return;
        };
        let Some((base_templates, method_jsdocs)) = self.class_method_jsdocs.get(&p_nom).cloned()
        else {
            return;
        };
        if base_templates.is_empty() || subst.is_empty() {
            return;
        }
        let mut scope = FxHashMap::default();
        for (i, tname) in base_templates.iter().enumerate() {
            if let Some(Some(concrete_ty)) = subst.get(i) {
                scope.insert(tname.clone(), *concrete_ty);
            }
        }
        if scope.is_empty() {
            return;
        }
        self.local_type_stack.push(scope);
        for (mname, jsdoc) in method_jsdocs {
            if !jsdoc_has_utility(&jsdoc) {
                continue;
            }
            let Some(entry) = instance_props.get_mut(&mname) else {
                continue;
            };
            let existing_sig = match self.store.get(entry.ty) {
                crate::ty::Ty::Callable(c) => c.call_sigs.first().cloned(),
                _ => None,
            };
            let params: Vec<ParamTy> = jsdoc
                .params
                .iter()
                .enumerate()
                .map(|(idx, p)| {
                    let fallback = existing_sig
                        .as_ref()
                        .and_then(|s| s.params.get(idx))
                        .map(|ep| ep.ty)
                        .unwrap_or(TypeStore::UNKNOWN);
                    let ty =
                        p.ty.as_ref()
                            .map(|te| self.eval_type(te))
                            .unwrap_or(fallback);
                    let optional = p.optional
                        || existing_sig
                            .as_ref()
                            .and_then(|s| s.params.get(idx))
                            .is_some_and(|ep| ep.optional);
                    ParamTy {
                        name: p.name.clone(),
                        ty,
                        optional,
                    }
                })
                .collect();
            let ret: TypeId = jsdoc
                .returns
                .as_ref()
                .map(|te| self.eval_type(te))
                .or_else(|| existing_sig.as_ref().map(|s| s.ret))
                .unwrap_or(TypeStore::UNKNOWN);
            let mut sig = FnSig::simple(
                params,
                existing_sig.as_ref().and_then(|s| s.rest_param),
                ret,
            );
            if let Some(es) = existing_sig {
                sig.throws = es.throws;
                sig.rejects = es.rejects;
                sig.arity = es.arity;
                sig.call_kind = es.call_kind;
                sig.this_ty = es.this_ty;
                sig.returns_this = es.returns_this;
            } else {
                sig.arity = ArityMode::Declared;
                sig.call_kind = FnCallKind::Function;
            }
            entry.ty = self.store.function(sig);
        }
        self.local_type_stack.pop();
    }
}
