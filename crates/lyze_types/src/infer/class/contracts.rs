use std::collections::{BTreeMap, HashSet};

use lyze_hir::{ClassData, ClassMethod, ClassMethodKind, ExprId, Stmt, StmtId, TypeExpr};

use crate::infer::{InferCtx, TypeDiagCode};
use crate::ty::{NominalContractMeta, NominalId, Ty, TypeId, TypeStore};

use super::PropEntry;

fn is_single_throw_body(hir: &lyze_hir::HirUnit, body: &[StmtId]) -> bool {
    if body.len() != 1 {
        return false;
    }
    matches!(hir.stmts[body[0].0 as usize], Stmt::Throw(_))
}

fn is_explicit_void_return(ret: &TypeExpr) -> bool {
    match ret {
        TypeExpr::Void => true,
        TypeExpr::Promise(inner) => matches!(inner.as_ref(), TypeExpr::Void),
        _ => false,
    }
}

fn collect_return_exprs(hir: &lyze_hir::HirUnit, stmts: &[StmtId], out: &mut Vec<ExprId>) {
    for &sid in stmts {
        match &hir.stmts[sid.0 as usize] {
            Stmt::Return(Some(eid)) => out.push(*eid),
            Stmt::Block(inner) => collect_return_exprs(hir, inner, out),
            Stmt::If {
                consequent,
                alternate,
                ..
            } => {
                collect_return_exprs(hir, &[*consequent], out);
                if let Some(alt) = alternate {
                    collect_return_exprs(hir, &[*alt], out);
                }
            }
            Stmt::For { body, .. }
            | Stmt::ForIn { body, .. }
            | Stmt::ForOf { body, .. }
            | Stmt::While { body, .. }
            | Stmt::DoWhile { body, .. }
            | Stmt::Labeled { body, .. } => {
                collect_return_exprs(hir, &[*body], out);
            }
            Stmt::Try {
                block,
                catch_body,
                finally_body,
                ..
            } => {
                collect_return_exprs(hir, block, out);
                if let Some(cb) = catch_body {
                    collect_return_exprs(hir, cb, out);
                }
                if let Some(fb) = finally_body {
                    collect_return_exprs(hir, fb, out);
                }
            }
            Stmt::Switch { cases, .. } => {
                for c in cases {
                    collect_return_exprs(hir, &c.stmts, out);
                }
            }
            _ => {}
        }
    }
}

fn is_concrete_non_void(store: &TypeStore, ty: TypeId) -> bool {
    !matches!(
        store.get(ty),
        Ty::Void | Ty::Undefined | Ty::Never | Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Error
    )
}

impl<'a> InferCtx<'a> {
    pub(super) fn record_and_check_class_contracts(
        &mut self,
        class: &ClassData,
        class_name: &str,
        is_abstract: bool,
        nom: NominalId,
        parent_nom: Option<NominalId>,
        instance_props: &BTreeMap<Box<str>, PropEntry>,
    ) {
        let mut abstract_methods = Vec::new();
        let mut explicit_void_methods = Vec::new();
        for method in class.methods.iter().filter(|m| !m.is_static) {
            if method.kind == ClassMethodKind::Set {
                continue;
            }
            let m_jsdoc = method.jsdoc.as_ref();
            let marked_abstract = m_jsdoc.is_some_and(|j| j.is_abstract);
            if is_abstract
                && (marked_abstract || is_single_throw_body(self.hir, &method.func.body))
                && !abstract_methods.contains(&method.name)
            {
                abstract_methods.push(method.name.clone());
            }
            if m_jsdoc
                .and_then(|j| j.returns.as_ref())
                .is_some_and(is_explicit_void_return)
                && !explicit_void_methods.contains(&method.name)
            {
                explicit_void_methods.push(method.name.clone());
            }
        }
        self.store.set_nominal_contracts(
            nom,
            NominalContractMeta {
                abstract_methods,
                explicit_void_methods,
            },
        );

        let Some(p_nom) = parent_nom else {
            return;
        };
        if !self.options.interface_only {
            if !is_abstract {
                self.check_missing_abstract_methods(class, class_name, p_nom);
            }
            self.check_override_methods(class, class_name, p_nom, instance_props);
        }
    }

    fn check_missing_abstract_methods(
        &mut self,
        class: &ClassData,
        class_name: &str,
        parent_nom: NominalId,
    ) {
        let mut implemented: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| !m.is_static && m.jsdoc.as_ref().is_none_or(|j| !j.is_abstract))
            .map(|m| m.name.clone())
            .collect();
        let mut missing: Vec<(Box<str>, Box<str>)> = Vec::new();
        let mut cur = Some(parent_nom);
        let mut steps = 0usize;
        while let Some(pid) = cur {
            let owner_name: Box<str> = self.store.nominal_name(pid).into();
            let declared_abs: HashSet<Box<str>> = self
                .store
                .nominal_contracts(pid)
                .map(|c| c.abstract_methods.iter().cloned().collect())
                .unwrap_or_default();
            for m_name in &declared_abs {
                if !implemented.contains(m_name)
                    && !missing.iter().any(|(existing, _)| existing == m_name)
                {
                    missing.push((m_name.clone(), owner_name.clone()));
                }
            }
            if let Some(p_inst) = self.store.nominal_instance_ty(pid)
                && let Ty::Object(p_obj) = self.store.get(p_inst)
            {
                for prop in &p_obj.properties {
                    if !declared_abs.contains(&prop.name) {
                        implemented.insert(prop.name.clone());
                    }
                }
            }
            cur = self.store.nominal_parent(pid);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        let anchor = class.super_class.unwrap_or(ExprId(0));
        for (method_name, owner_name) in missing {
            self.emit(
                TypeDiagCode::TypeMismatch,
                anchor,
                format!(
                    "Non-abstract class `{class_name}` does not implement inherited abstract method `{method_name}` from `{owner_name}`"
                ),
                Some(format!(
                    "Implement `{method_name}()` on `{class_name}` or mark `{class_name}` with `@abstract`"
                )),
            );
        }
    }

    fn check_override_methods(
        &mut self,
        class: &ClassData,
        _class_name: &str,
        parent_nom: NominalId,
        instance_props: &BTreeMap<Box<str>, PropEntry>,
    ) {
        let base_name: Box<str> = self.store.nominal_name(parent_nom).into();
        for method in class.methods.iter().filter(|m| !m.is_static) {
            if !method.jsdoc.as_ref().is_some_and(|j| j.is_override) {
                continue;
            }
            let Some((owner_nom, base_prop_ty)) = self.find_base_method(parent_nom, &method.name)
            else {
                let anchor = class.super_class.unwrap_or(ExprId(0));
                self.emit(
                    TypeDiagCode::PropertyNotFound,
                    anchor,
                    format!(
                        "Method `{}` marked `@override` does not override any method in base class `{base_name}`",
                        method.name
                    ),
                    None,
                );
                continue;
            };
            self.check_override_signature(method, owner_nom, base_prop_ty, instance_props, class);
        }
    }

    fn find_base_method(
        &mut self,
        parent_nom: NominalId,
        name: &str,
    ) -> Option<(NominalId, TypeId)> {
        let mut cur = Some(parent_nom);
        let mut steps = 0usize;
        while let Some(pid) = cur {
            let _ = self.store.hydrate_nominal(pid);
            if let Some(p_inst) = self.store.nominal_instance_ty(pid)
                && let Ty::Object(p_obj) = self.store.get(p_inst)
                && let Some(prop) = p_obj.properties.iter().find(|p| p.name.as_ref() == name)
            {
                return Some((pid, prop.ty));
            }
            cur = self.store.nominal_parent(pid);
            steps += 1;
            if steps > 32 {
                break;
            }
        }
        None
    }

    fn check_override_signature(
        &mut self,
        method: &ClassMethod,
        owner_nom: NominalId,
        base_prop_ty: TypeId,
        instance_props: &BTreeMap<Box<str>, PropEntry>,
        class: &ClassData,
    ) {
        if method.kind != ClassMethodKind::Method {
            return;
        }
        let owner_name = self.store.nominal_name(owner_nom).to_string();
        let base_explicit_void = self
            .store
            .nominal_contracts(owner_nom)
            .is_some_and(|c| c.explicit_void_methods.contains(&method.name));
        let base_sig = match self.store.get(base_prop_ty).clone() {
            Ty::Callable(c) => c.call_sigs.first().cloned(),
            _ => None,
        };
        let Some(base_sig) = base_sig else {
            return;
        };
        let is_base_void = base_explicit_void || matches!(self.store.get(base_sig.ret), Ty::Void);
        if is_base_void {
            let mut ret_exprs = Vec::new();
            collect_return_exprs(self.hir, &method.func.body, &mut ret_exprs);
            for re in ret_exprs {
                let rty = self
                    .expr_types
                    .get(re.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                if is_concrete_non_void(&self.store, rty) {
                    let rdisp = self.store.display(rty);
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        re,
                        format!(
                            "Type '{rdisp}' is not assignable to base method `{owner_name}.{}` return type 'void'",
                            method.name
                        ),
                        None,
                    );
                }
            }
            return;
        }
        if let Some(sub_entry) = instance_props.get(&method.name)
            && let Ty::Callable(sub_c) = self.store.get(sub_entry.ty)
            && let Some(sub_sig) = sub_c.call_sigs.first().cloned()
        {
            let sub_ret = sub_sig.ret;
            let base_ret = base_sig.ret;
            if !matches!(
                self.store.get(base_ret),
                Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::TypeParam(_)
            ) && !matches!(
                self.store.get(sub_ret),
                Ty::Unknown | Ty::Any | Ty::Dynamic(_) | Ty::Never
            ) && !self.store.is_assignable(sub_ret, base_ret)
            {
                let mut ret_exprs = Vec::new();
                collect_return_exprs(self.hir, &method.func.body, &mut ret_exprs);
                let anchor = ret_exprs
                    .first()
                    .copied()
                    .or(class.super_class)
                    .unwrap_or(ExprId(0));
                let sub_disp = self.store.display(sub_ret);
                let base_disp = self.store.display(base_ret);
                self.emit(
                    TypeDiagCode::TypeMismatch,
                    anchor,
                    format!(
                        "Override method `{}` return type '{sub_disp}' is not assignable to base method `{owner_name}.{}` return type '{base_disp}'",
                        method.name, method.name
                    ),
                    None,
                );
            }
            if base_sig.rest_param.is_none() {
                let sub_required = sub_sig.params.iter().filter(|p| !p.optional).count();
                let base_total = base_sig.params.len();
                if sub_required > base_total {
                    let anchor = class.super_class.unwrap_or(ExprId(0));
                    self.emit(
                        TypeDiagCode::TypeMismatch,
                        anchor,
                        format!(
                            "Override method `{}` requires {sub_required} argument(s), but base method `{owner_name}.{}` only supplies {base_total}",
                            method.name, method.name
                        ),
                        None,
                    );
                }
            }
        }
    }
}
