use std::collections::{BTreeMap, HashSet};

use lyze_hir::{ClassData, ClassMethodKind, FunctionData};

use crate::infer::{FlowEnv, InferCtx};
use crate::ty::{ArityMode, CallableTy, FnCallKind, FnSig, PropTy, TypeStore};

use super::{PropEntry, prop_visibility};

impl<'a> InferCtx<'a> {
    pub(in crate::infer) fn predeclare_class_skeleton(
        &mut self,
        class: &ClassData,
        env: &mut FlowEnv,
    ) {
        let Some(b) = class.name else {
            return;
        };
        let name = self.hir.bindings[b.0 as usize].name.clone();
        let is_abstract = self.jsdoc_map.get(&b).is_some_and(|j| j.is_abstract);
        let (parent_nom, _) = self.resolve_superclass(class.super_class, env);
        let nom = self.alloc_module_nominal(name, parent_nom);

        let mut props: BTreeMap<Box<str>, PropEntry> = BTreeMap::new();
        let setter_names: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| !m.is_static && m.kind == ClassMethodKind::Set)
            .map(|m| m.name.clone())
            .collect();

        for field in class.fields.iter().filter(|f| !f.is_static) {
            let f_jsdoc = field.jsdoc.as_ref();
            let ty = f_jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr))
                .unwrap_or_else(|| self.placeholder_ty());
            props.insert(
                field.name.clone(),
                PropEntry {
                    ty,
                    optional: false,
                    readonly: f_jsdoc.is_some_and(|j| j.readonly),
                    visibility: prop_visibility(&field.name, f_jsdoc),
                },
            );
        }

        for method in class.methods.iter().filter(|m| !m.is_static) {
            if method.kind == ClassMethodKind::Set {
                continue;
            }
            let m_jsdoc = method.jsdoc.as_ref();
            let mut stub_sig = self.make_placeholder_fn_sig(&method.func, m_jsdoc);
            if !self.options.strict
                && m_jsdoc.is_none_or(|j| j.params.is_empty())
                && stub_sig.rest_param.is_none()
            {
                for p in &mut stub_sig.params {
                    p.optional = true;
                }
                if stub_sig.params.is_empty() {
                    stub_sig.rest_param = Some(TypeStore::DYNAMIC_UNRESOLVED);
                }
            }
            let stub_ty = match method.kind {
                ClassMethodKind::Get => stub_sig.ret,
                ClassMethodKind::Set => continue,
                ClassMethodKind::Method => self.store.function(stub_sig),
            };
            let is_readonly = m_jsdoc.is_some_and(|j| j.readonly)
                || (method.kind == ClassMethodKind::Get && !setter_names.contains(&method.name));
            props.insert(
                method.name.clone(),
                PropEntry {
                    ty: stub_ty,
                    optional: false,
                    readonly: is_readonly,
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }

        if let Some(ctor) = &class.constructor {
            self.harvest_this_props_in_stmts(&ctor.body, &mut props);
        }
        for method in class.methods.iter().filter(|m| !m.is_static) {
            self.harvest_this_props_in_stmts(&method.func.body, &mut props);
        }

        let prop_vec: Vec<PropTy> = props
            .into_iter()
            .map(|(k, v)| PropTy {
                name: k,
                ty: v.ty,
                optional: v.optional,
                readonly: v.readonly,
                visibility: v.visibility,
            })
            .collect();
        let inst_base = self.store.object_full(prop_vec, None, Some(nom));
        let inst = if !self.options.strict {
            self.store.set_object_open(inst_base, true)
        } else {
            inst_base
        };
        self.store.set_nominal_instance_ty(nom, inst);
        self.class_instances.insert(b, inst);
        let mut ctor_sig = FnSig::simple(vec![], None, inst);
        ctor_sig.arity = ArityMode::PlainJs;
        ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
        let ctor = self.store.callable(CallableTy {
            call_sigs: Vec::new(),
            ctor_sigs: vec![ctor_sig],
            is_abstract_ctor: is_abstract,
            static_props: Vec::new(),
            prototype_ty: Some(inst),
            nominal: Some(nom),
            open: !self.options.strict,
        });
        self.class_ctors.insert(b, ctor);
        self.define_binding_both(env, b, ctor);
    }

    pub(in crate::infer) fn harvest_fn_this_props(&mut self, func: &FunctionData) -> Vec<Box<str>> {
        let mut map = BTreeMap::new();
        self.harvest_this_props_in_stmts(&func.body, &mut map);
        map.into_keys().collect()
    }
}
