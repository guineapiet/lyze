use std::collections::{BTreeMap, HashSet};

use lyze_hir::{ClassData, ClassMethodKind};

use crate::ty::{NominalId, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};
use super::{PropEntry, prop_visibility};

impl<'a> InferCtx<'a> {
    pub(super) fn finalize_placeholder_null_fields(
        &mut self,
        class: &ClassData,
        placeholder_null_fields: &HashSet<Box<str>>,
        annotated_fields: &HashSet<Box<str>>,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        if self.options.interface_only || placeholder_null_fields.is_empty() {
            return;
        }
        let mut method_writes: BTreeMap<Box<str>, Vec<TypeId>> = BTreeMap::new();
        for method in class.methods.iter().filter(|m| !m.is_static) {
            self.collect_this_writes_in_stmts(&method.func.body, &mut method_writes);
        }
        for prop_name in placeholder_null_fields {
            if annotated_fields.contains(prop_name) {
                continue;
            }
            let Some(written_tys) = method_writes.get(prop_name) else {
                continue;
            };
            let non_null_tys: Vec<TypeId> = written_tys
                .iter()
                .copied()
                .filter(|&t| t != TypeStore::UNKNOWN && !self.store.is_nullable(t))
                .collect();
            if non_null_tys.is_empty() {
                continue;
            }
            let merged_non_null = self.store.union(non_null_tys);
            if let Some(entry) = instance_props.get_mut(prop_name) {
                entry.ty = self.store.union([entry.ty, merged_non_null]);
            }
        }
    }

    pub(super) fn infer_class_static_methods(
        &mut self,
        class: &ClassData,
        nom: NominalId,
        parent_nom: Option<NominalId>,
        method_env: &FlowEnv,
        static_setter_names: &HashSet<Box<str>>,
        static_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        for method in class.methods.iter().filter(|m| m.is_static) {
            let m_jsdoc = method.jsdoc.as_ref();
            if self.options.interface_only
                && method.kind == ClassMethodKind::Method
                && m_jsdoc.is_some_and(|j| j.returns.is_some())
            {
                let stub_sig = self.make_placeholder_fn_sig(&method.func, m_jsdoc);
                let stub_ty = self.store.function(stub_sig);
                static_props.insert(
                    method.name.clone(),
                    PropEntry {
                        ty: stub_ty,
                        optional: false,
                        readonly: m_jsdoc.is_some_and(|j| j.readonly),
                        visibility: prop_visibility(&method.name, m_jsdoc),
                    },
                );
                continue;
            }
            self.current_class_nominal.push(nom);
            let m_fn_ty = self.infer_method(&method.func, method_env, m_jsdoc);
            let m_fn_ty = if method.kind == ClassMethodKind::Method {
                self.inherit_parent_method_optionality(parent_nom, &method.name, m_fn_ty)
            } else {
                m_fn_ty
            };
            self.current_class_nominal.pop();
            let prop_ty = match method.kind {
                ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                    Ty::Callable(c) => c
                        .call_sigs
                        .first()
                        .map(|s| s.ret)
                        .unwrap_or_else(|| self.placeholder_ty()),
                    _ => self.placeholder_ty(),
                },
                ClassMethodKind::Set => {
                    continue;
                }
                ClassMethodKind::Method => m_fn_ty,
            };
            static_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: prop_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || (method.kind == ClassMethodKind::Get
                            && !static_setter_names.contains(&method.name)),
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }
    }

    pub(super) fn infer_class_static_blocks(
        &mut self,
        class: &ClassData,
        nom: NominalId,
        ctor_ty: TypeId,
        method_env: &FlowEnv,
    ) {
        if self.options.interface_only || class.static_blocks.is_empty() {
            return;
        }
        let mut sb_env = method_env.clone();
        if let Some(b) = class.name {
            sb_env.set_binding(b, ctor_ty);
        }
        self.this_stack.push(ctor_ty);
        self.current_class_nominal.push(nom);
        for stmts in &class.static_blocks {
            self.infer_stmt_list(stmts, &mut sb_env);
        }
        self.current_class_nominal.pop();
        self.this_stack.pop();
    }
}
