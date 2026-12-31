mod contracts;
mod ctor;
mod harvest;
mod inherit;
mod methods;
mod skeleton;
mod statics;
mod writes;

use std::collections::{BTreeMap, HashSet};

use lyze_hir::{ClassData, ClassMethodKind, JsDocInfo};

use crate::ty::{FnCallKind, FnSig, NominalId, PropTy, PropVisibility, Ty, TypeId, TypeStore};

use super::{FlowEnv, InferCtx};

#[derive(Clone, Debug)]
pub(super) struct PropEntry {
    pub(super) ty: TypeId,
    pub(super) optional: bool,
    pub(super) readonly: bool,
    pub(super) visibility: PropVisibility,
}

impl PropEntry {
    pub(super) fn plain(ty: TypeId) -> Self {
        Self {
            ty,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }
    }

    fn merge_from(&mut self, other: PropEntry, store: &mut TypeStore) {
        self.ty = if self.ty == other.ty {
            self.ty
        } else if matches!(self.ty, TypeStore::UNKNOWN) {
            other.ty
        } else if matches!(other.ty, TypeStore::UNKNOWN) {
            self.ty
        } else {
            store.union([self.ty, other.ty])
        };
        self.optional = self.optional && other.optional;
        self.readonly = self.readonly || other.readonly;
        if other.visibility > self.visibility {
            self.visibility = other.visibility;
        }
    }
}

pub(super) fn prop_visibility(name: &str, jsdoc: Option<&JsDocInfo>) -> PropVisibility {
    if name.starts_with('#') {
        PropVisibility::HardPrivate
    } else if jsdoc.is_some_and(|j| j.is_private) {
        PropVisibility::JsDocPrivate
    } else {
        PropVisibility::Public
    }
}

fn build_object_from_entries(
    store: &mut TypeStore,
    entries: &BTreeMap<Box<str>, PropEntry>,
    nominal: Option<NominalId>,
    open: bool,
) -> TypeId {
    let props: Vec<PropTy> = entries
        .iter()
        .map(|(k, v)| PropTy {
            name: k.clone(),
            ty: v.ty,
            optional: v.optional,
            readonly: v.readonly,
            visibility: v.visibility,
        })
        .collect();
    let id = store.object_full(props, None, nominal);
    if open {
        store.set_object_open(id, true)
    } else {
        id
    }
}

impl<'a> InferCtx<'a> {
    pub(super) fn infer_class(&mut self, class: &ClassData, env: &mut FlowEnv) -> TypeId {
        let name = class
            .name
            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
            .unwrap_or_else(|| "AnonymousClass".into());
        let is_abstract = class
            .name
            .and_then(|b| self.jsdoc_map.get(&b))
            .is_some_and(|j| j.is_abstract);
        let (class_templates, class_template_defs, class_extends_ty) = class
            .name
            .and_then(|b| self.jsdoc_map.get(&b))
            .map(|j| {
                (
                    j.templates.clone(),
                    j.template_defs.clone(),
                    j.extends_ty.clone(),
                )
            })
            .unwrap_or_default();
        self.push_template_scope_with_defs(&class_templates, &class_template_defs);

        let (parent_nom, super_ctor_ty) = self.resolve_superclass(class.super_class, env);

        let nom = if let Some(b) = class.name
            && let Some(&inst) = self.class_instances.get(&b)
            && let Ty::Object(obj) = self.store.get(inst)
            && let Some(existing) = obj.nominal
        {
            if parent_nom.is_some() {
                self.store.set_nominal_parent(existing, parent_nom);
            }
            existing
        } else {
            self.alloc_module_nominal(name, parent_nom)
        };

        if let Some(ext_ty) = &class_extends_ty {
            let raw_args: Option<&[lyze_hir::TypeExpr]> = match ext_ty {
                lyze_hir::TypeExpr::Named { args, .. }
                | lyze_hir::TypeExpr::Import { args, .. }
                    if !args.is_empty() =>
                {
                    Some(args.as_slice())
                }
                _ => None,
            };
            if let Some(args) = raw_args {
                let eval_args: Vec<Option<TypeId>> =
                    args.iter().map(|a| Some(self.eval_type(a))).collect();
                self.store.set_nominal_super_type_args(nom, eval_args);
            }
        }

        let mut instance_props: BTreeMap<Box<str>, PropEntry> = BTreeMap::new();
        let mut static_props: BTreeMap<Box<str>, PropEntry> = BTreeMap::new();

        if let Some(p_nom) = parent_nom {
            let mut chain: Vec<(NominalId, Option<Vec<Option<TypeId>>>)> = Vec::new();
            let mut cur_subst: Option<Vec<Option<TypeId>>> =
                self.store.nominal_super_type_args(nom).map(|a| a.to_vec());
            let mut cur = Some(p_nom);
            let mut steps = 0usize;
            while let Some(pid) = cur {
                chain.push((pid, cur_subst.clone()));
                cur_subst = self.store.nominal_super_type_args(pid).map(|a| a.to_vec());
                cur = self.store.nominal_parent(pid);
                steps += 1;
                if steps > 32 {
                    break;
                }
            }
            for (pid, opt_subst) in chain.into_iter().rev() {
                if let Some(p_inst) = self.store.nominal_instance_ty(pid)
                    && let Ty::Object(p_obj) = self.store.get(p_inst).clone()
                {
                    for p in &p_obj.properties {
                        let ty = if let Some(ref subst) = opt_subst {
                            self.store.substitute_type_params(p.ty, subst)
                        } else {
                            p.ty
                        };
                        instance_props.insert(
                            p.name.clone(),
                            PropEntry {
                                ty,
                                optional: p.optional,
                                readonly: p.readonly,
                                visibility: p.visibility,
                            },
                        );
                    }
                }
            }
            self.specialize_inherited_utility_methods(nom, parent_nom, &mut instance_props);
        }

        let mut literal_init_fields: BTreeMap<Box<str>, TypeId> = BTreeMap::new();
        let mut annotated_fields: HashSet<Box<str>> = HashSet::new();
        let mut annotated_nullable_fields: HashSet<Box<str>> = HashSet::new();
        let mut placeholder_null_fields: HashSet<Box<str>> = HashSet::new();
        let mut uninit_declared_fields: HashSet<Box<str>> = HashSet::new();
        for field in &class.fields {
            let f_jsdoc = field.jsdoc.as_ref();
            let ann_ty = f_jsdoc
                .and_then(|j| j.type_ann.as_ref())
                .map(|expr| self.eval_type(expr));
            if let Some(a) = ann_ty
                && !field.is_static
            {
                annotated_fields.insert(field.name.clone());
                if self.store.is_nullable(a) {
                    annotated_nullable_fields.insert(field.name.clone());
                }
            }
            let field_ty = if let Some(init) = field.init {
                let raw = self.infer_expr(init, env, ann_ty);
                if !field.is_static && field.name.starts_with('#') {
                    literal_init_fields.insert(field.name.clone(), raw);
                }
                if !field.is_static
                    && ann_ty.is_none()
                    && matches!(self.store.get(raw), Ty::Null | Ty::Undefined)
                {
                    placeholder_null_fields.insert(field.name.clone());
                }
                if let Some(a) = ann_ty {
                    a
                } else if matches!(self.store.get(raw), Ty::Array(e) if *e == TypeStore::NEVER) {
                    if !field.is_static {
                        self.empty_arr_fields.insert((nom, field.name.clone()));
                    }
                    self.store.array(TypeStore::DYNAMIC_UNRESOLVED)
                } else {
                    self.store.widen_union_literals(raw)
                }
            } else {
                if !field.is_static && ann_ty.is_none() {
                    placeholder_null_fields.insert(field.name.clone());
                    uninit_declared_fields.insert(field.name.clone());
                }
                ann_ty.unwrap_or(TypeStore::UNDEFINED)
            };
            let entry = PropEntry {
                ty: field_ty,
                optional: false,
                readonly: f_jsdoc.is_some_and(|j| j.readonly),
                visibility: prop_visibility(&field.name, f_jsdoc),
            };
            if field.is_static {
                static_props.insert(field.name.clone(), entry);
            } else {
                instance_props.insert(field.name.clone(), entry);
            }
        }
        if let Some(b) = class.name
            && !literal_init_fields.is_empty()
        {
            if let Some(ctor) = &class.constructor {
                let mut ctor_writes = BTreeMap::new();
                self.harvest_this_props_in_stmts(&ctor.body, &mut ctor_writes);
                literal_init_fields.retain(|k, _| !ctor_writes.contains_key(k));
            }
            if !literal_init_fields.is_empty() {
                self.class_init_fields.insert(b, literal_init_fields);
            }
        }

        let instance_setter_names: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| !m.is_static && m.kind == ClassMethodKind::Set)
            .map(|m| m.name.clone())
            .collect();
        let static_setter_names: HashSet<Box<str>> = class
            .methods
            .iter()
            .filter(|m| m.is_static && m.kind == ClassMethodKind::Set)
            .map(|m| m.name.clone())
            .collect();
        let parent_writable_names: HashSet<Box<str>> = instance_props
            .iter()
            .filter(|(_, entry)| !entry.readonly)
            .map(|(name, _)| name.clone())
            .collect();

        for method in class.methods.iter().filter(|m| !m.is_static) {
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
            let has_setter_in_chain = instance_setter_names.contains(&method.name)
                || parent_writable_names.contains(&method.name);
            instance_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: stub_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || (method.kind == ClassMethodKind::Get && !has_setter_in_chain),
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }

        if let Some(ctor) = &class.constructor {
            self.harvest_this_props_in_stmts(&ctor.body, &mut instance_props);
        }
        for method in class.methods.iter().filter(|m| !m.is_static) {
            self.harvest_this_props_in_stmts(&method.func.body, &mut instance_props);
        }

        let phase1_inst =
            build_object_from_entries(&mut self.store, &instance_props, Some(nom), true);
        self.store.set_nominal_instance_ty(nom, phase1_inst);
        if let Some(b) = class.name {
            self.class_instances.insert(b, phase1_inst);
        }

        let mut bound_own_methods: HashSet<Box<str>> = HashSet::new();
        let mut bound_method_aliases: Vec<(Box<str>, Box<str>)> = Vec::new();
        let (ctor_params, ctor_rest, ctor_arity, ctor_throws, ctor_summary) = self
            .infer_class_constructor(
                class,
                env,
                nom,
                parent_nom,
                super_ctor_ty,
                phase1_inst,
                &mut instance_props,
                &mut annotated_fields,
                &mut annotated_nullable_fields,
                &mut placeholder_null_fields,
                &mut uninit_declared_fields,
                &mut bound_own_methods,
                &mut bound_method_aliases,
            );

        for fname in &placeholder_null_fields {
            self.store.mark_nullable_lifecycle_field(nom, fname.clone());
        }

        let current_inst =
            build_object_from_entries(&mut self.store, &instance_props, Some(nom), true);
        self.store.set_nominal_instance_ty(nom, current_inst);

        let mut method_env = env.clone();
        if let Some(b) = class.name {
            self.class_instances.insert(b, current_inst);
            let mut prelim_ctor_sig = FnSig::simple(ctor_params.clone(), ctor_rest, current_inst);
            prelim_ctor_sig.arity = ctor_arity;
            prelim_ctor_sig.throws = ctor_throws.clone();
            prelim_ctor_sig.summary = ctor_summary.clone();
            prelim_ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
            let prelim_ctor_ty = self.build_ctor_ty(&static_props, prelim_ctor_sig);
            self.class_ctors.insert(b, prelim_ctor_ty);
            method_env.set_binding(b, prelim_ctor_ty);
        }

        self.infer_class_instance_methods(
            class,
            nom,
            parent_nom,
            &method_env,
            &instance_setter_names,
            &parent_writable_names,
            &annotated_fields,
            &annotated_nullable_fields,
            &placeholder_null_fields,
            &bound_own_methods,
            &mut instance_props,
        );

        for (field_name, method_name) in bound_method_aliases {
            if let Some(m_ty) = instance_props.get(&method_name).map(|e| e.ty)
                && let Ty::Callable(mut c) = self.store.get(m_ty).clone()
            {
                for sig in &mut c.call_sigs {
                    sig.this_ty = None;
                }
                let bound_ty = self.store.callable(c);
                if let Some(f_entry) = instance_props.get_mut(&field_name) {
                    f_entry.ty = bound_ty;
                }
            }
            self.specialize_inherited_utility_methods(nom, parent_nom, &mut instance_props);
        }

        self.finalize_placeholder_null_fields(
            class,
            &placeholder_null_fields,
            &annotated_fields,
            &mut instance_props,
        );

        let has_unknown_super = class.super_class.is_some() && parent_nom.is_none();
        let has_dynamic_writes = self.class_has_dynamic_this_writes(class) || has_unknown_super;
        if !has_dynamic_writes {
            self.store.mark_nominal_strict_closed(nom);
        }
        let final_inst_base = build_object_from_entries(
            &mut self.store,
            &instance_props,
            Some(nom),
            !self.options.strict || has_dynamic_writes,
        );
        let final_inst = if let Some(b) = class.name
            && let Some(init_map) = self.class_init_fields.get(&b)
            && !init_map.is_empty()
        {
            let init_vec = init_map.iter().map(|(k, &v)| (k.clone(), v)).collect();
            self.store.set_object_init_fields(final_inst_base, init_vec)
        } else {
            final_inst_base
        };
        self.store.set_nominal_instance_ty(nom, final_inst);

        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            let mut updated_ctor_sig = FnSig::simple(ctor_params.clone(), ctor_rest, final_inst);
            updated_ctor_sig.arity = ctor_arity;
            updated_ctor_sig.throws = ctor_throws.clone();
            updated_ctor_sig.summary = ctor_summary.clone();
            updated_ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
            let updated_ctor_ty = self.build_ctor_ty(&static_props, updated_ctor_sig);
            self.class_ctors.insert(b, updated_ctor_ty);
            method_env.set_binding(b, updated_ctor_ty);
        }

        let class_name_str = class
            .name
            .map(|b| self.hir.bindings[b.0 as usize].name.clone())
            .unwrap_or_else(|| "AnonymousClass".into());
        self.record_and_check_class_contracts(
            class,
            &class_name_str,
            is_abstract,
            nom,
            parent_nom,
            &instance_props,
        );

        self.infer_class_static_methods(
            class,
            nom,
            parent_nom,
            &method_env,
            &static_setter_names,
            &mut static_props,
        );

        let mut ctor_sig = FnSig::simple(ctor_params, ctor_rest, final_inst);
        ctor_sig.arity = ctor_arity;
        ctor_sig.throws = ctor_throws;
        ctor_sig.summary = ctor_summary;
        ctor_sig.call_kind = FnCallKind::ClassCtor { is_abstract };
        let ctor_ty = self.build_ctor_ty(&static_props, ctor_sig);
        self.infer_class_static_blocks(class, nom, ctor_ty, &method_env);

        if !class_templates.is_empty() {
            let method_jsdocs: Vec<(Box<str>, lyze_hir::JsDocInfo)> = class
                .methods
                .iter()
                .filter(|m| !m.is_static)
                .filter_map(|m| m.jsdoc.as_ref().map(|j| (m.name.clone(), j.clone())))
                .collect();
            self.class_method_jsdocs
                .insert(nom, (class_templates.clone(), method_jsdocs));
        }
        self.pop_template_scope(&class_templates);
        if let Some(b) = class.name {
            self.class_instances.insert(b, final_inst);
            self.class_ctors.insert(b, ctor_ty);
            self.record_lexical_type_for_binding(b, ctor_ty);
        }
        ctor_ty
    }
}
