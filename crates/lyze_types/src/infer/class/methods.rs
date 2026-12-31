use std::collections::{BTreeMap, HashSet};

use lyze_hir::{ClassData, ClassMethod, ClassMethodKind};

use crate::ty::{NominalId, Ty, TypeId, TypeStore};

use super::super::{FlowEnv, InferCtx};
use super::{PropEntry, build_object_from_entries, prop_visibility};

impl<'a> InferCtx<'a> {
    fn extract_this_forwarding_sig(
        &self,
        func: &lyze_hir::FunctionData,
        instance_props: &BTreeMap<Box<str>, PropEntry>,
    ) -> Option<crate::ty::FnSig> {
        if func.body.len() != 1 || func.params.is_empty() {
            return None;
        }
        let call_id = match self.hir.stmts[func.body[0].0 as usize] {
            lyze_hir::Stmt::Return(Some(e)) | lyze_hir::Stmt::Expr(e) => e,
            _ => return None,
        };
        let lyze_hir::Expr::Call { callee, args, .. } = &self.hir.exprs[call_id.0 as usize] else {
            return None;
        };
        let lyze_hir::Expr::Member {
            object,
            prop: target_name,
            optional: false,
        } = &self.hir.exprs[callee.0 as usize]
        else {
            return None;
        };
        if !matches!(self.hir.exprs[object.0 as usize], lyze_hir::Expr::This) {
            return None;
        }
        let target_entry = instance_props.get(target_name)?;
        let Ty::Callable(c) = self.store.get(target_entry.ty) else {
            return None;
        };
        let target_sig = c.call_sigs.first()?;
        let mut params = Vec::with_capacity(func.params.len());
        let mut any_concrete = false;
        for p in &func.params {
            let pname = p
                .binding
                .map(|b| self.hir.bindings[b.0 as usize].name.clone())
                .unwrap_or_else(|| "_".into());
            let mut matched = None;
            if let Some(pb) = p.binding {
                for (arg_idx, arg) in args.iter().enumerate() {
                    if let lyze_hir::Expr::Ident { ref_id } =
                        &self.hir.exprs[arg.expr_id().0 as usize]
                        && self.hir.references[ref_id.0 as usize].resolved == Some(pb)
                        && let Some(tp) = target_sig.params.get(arg_idx)
                    {
                        matched = Some((tp.ty, tp.optional));
                        if !matches!(self.store.get(tp.ty), Ty::Unknown | Ty::Dynamic(_)) {
                            any_concrete = true;
                        }
                        break;
                    }
                }
            }
            let (ty, optional) = matched.unwrap_or((TypeStore::UNKNOWN, false));
            params.push(crate::ty::ParamTy {
                name: pname,
                ty,
                optional,
            });
        }
        if !any_concrete {
            return None;
        }
        Some(crate::ty::FnSig::simple(params, None, target_sig.ret))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn infer_class_instance_methods(
        &mut self,
        class: &ClassData,
        nom: NominalId,
        parent_nom: Option<NominalId>,
        method_env: &FlowEnv,
        instance_setter_names: &HashSet<Box<str>>,
        parent_writable_names: &HashSet<Box<str>>,
        annotated_fields: &HashSet<Box<str>>,
        annotated_nullable_fields: &HashSet<Box<str>>,
        placeholder_null_fields: &HashSet<Box<str>>,
        bound_own_methods: &HashSet<Box<str>>,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        let method_writes = super::writes::compute_class_method_this_writes(self.hir, class);
        self.method_mutated_this_fields_stack.push(method_writes);
        let instance_methods: Vec<&ClassMethod> =
            class.methods.iter().filter(|m| !m.is_static).collect();
        let method_order: Vec<usize> = if self.options.interface_only {
            (0..instance_methods.len()).collect()
        } else {
            super::super::lifecycle::topo::sort_class_methods(self.hir, &instance_methods)
        };

        let (init_indices, other_indices): (Vec<usize>, Vec<usize>) = if self.options.interface_only
        {
            (Vec::new(), method_order)
        } else if let Some(last_init_pos) = method_order.iter().rposition(|&m_idx| {
            super::super::lifecycle::init_view::is_init_method_name(&instance_methods[m_idx].name)
        }) {
            let mut rest = method_order;
            let after = rest.split_off(last_init_pos + 1);
            (rest, after)
        } else {
            (Vec::new(), method_order)
        };

        let (ctor_narrowed_fields, _) = if self.options.interface_only {
            (HashSet::new(), HashSet::new())
        } else {
            super::super::lifecycle::init_view::compute_monotonic_init_fields_split(
                self.hir,
                &self.store,
                class,
                annotated_nullable_fields,
                &self.expr_types,
                self.options.strict,
            )
        };
        let ctor_narrowed_this_ty = if !ctor_narrowed_fields.is_empty() {
            let mut narrowed_props = instance_props.clone();
            for fname in &ctor_narrowed_fields {
                if let Some(entry) = narrowed_props.get_mut(fname) {
                    let non_null = self.store.remove_nullish(entry.ty);
                    if !matches!(self.store.get(non_null), Ty::Never) {
                        entry.ty = non_null;
                    }
                }
            }
            Some(build_object_from_entries(
                &mut self.store,
                &narrowed_props,
                Some(nom),
                true,
            ))
        } else {
            None
        };

        for m_idx in init_indices {
            let method = instance_methods[m_idx];
            let m_narrowed =
                if super::super::lifecycle::init_view::is_init_method_name(&method.name) {
                    ctor_narrowed_this_ty
                } else {
                    None
                };
            self.infer_one_class_method(
                method,
                nom,
                parent_nom,
                method_env,
                instance_setter_names,
                parent_writable_names,
                annotated_fields,
                placeholder_null_fields,
                bound_own_methods,
                m_narrowed,
                instance_props,
            );
        }

        let (_, post_narrowed_fields) = if self.options.interface_only {
            (HashSet::new(), HashSet::new())
        } else {
            super::super::lifecycle::init_view::compute_monotonic_init_fields_split(
                self.hir,
                &self.store,
                class,
                annotated_nullable_fields,
                &self.expr_types,
                self.options.strict,
            )
        };
        let post_narrowed_fields = if self.options.certified {
            let split_only: Vec<Box<str>> = post_narrowed_fields
                .iter()
                .filter(|f| !ctor_narrowed_fields.contains(*f))
                .cloned()
                .collect();
            if !split_only.is_empty() {
                for fname in &split_only {
                    self.record_escape_hatch(
                        super::super::proof_cert::EscapeHatchKind::UnestablishedClassField,
                        None,
                        None,
                        format!("class field `{fname}` relies on non-constructor split-init"),
                    );
                }
                self.emit(
                    crate::infer::TypeDiagCode::CertifiedClassInvariant,
                    lyze_hir::ExprId(0),
                    format!(
                        "Certified mode requires class fields ({}) to be initialized in `constructor()` rather than helper `init()` methods",
                        split_only.join(", ")
                    ),
                    Some("Initialize these fields in `constructor()` or guard reads with a null check".to_string()),
                );
            }
            ctor_narrowed_fields.clone()
        } else {
            post_narrowed_fields
        };

        let narrowed_this_ty = if !post_narrowed_fields.is_empty() {
            let mut narrowed_props = instance_props.clone();
            for fname in &post_narrowed_fields {
                if let Some(entry) = narrowed_props.get_mut(fname) {
                    let non_null = self.store.remove_nullish(entry.ty);
                    if !matches!(self.store.get(non_null), Ty::Never) {
                        entry.ty = non_null;
                    }
                }
            }
            Some(build_object_from_entries(
                &mut self.store,
                &narrowed_props,
                Some(nom),
                true,
            ))
        } else {
            None
        };

        if !self.options.interface_only
            && !self.options.strict
            && !placeholder_null_fields.is_empty()
        {
            let saved_suppress = self.suppress_diagnostics;
            self.suppress_diagnostics = true;
            let saved_diags_len = self.diagnostics.len();
            let saved_hatches_len = self.escape_hatches_len();
            for &m_idx in &other_indices {
                let method = instance_methods[m_idx];
                if self.stmts_assign_this_prop_in_set(&method.func.body, placeholder_null_fields) {
                    self.infer_one_class_method(
                        method,
                        nom,
                        parent_nom,
                        method_env,
                        instance_setter_names,
                        parent_writable_names,
                        annotated_fields,
                        placeholder_null_fields,
                        bound_own_methods,
                        None,
                        instance_props,
                    );
                }
            }
            self.diagnostics.truncate(saved_diags_len);
            self.truncate_escape_hatches(saved_hatches_len);
            self.suppress_diagnostics = saved_suppress;
        }
        for m_idx in other_indices {
            let method = instance_methods[m_idx];
            let m_narrowed =
                if super::super::lifecycle::init_view::is_init_excluded_method(&method.name) {
                    if super::super::lifecycle::init_view::is_init_method_name(&method.name) {
                        ctor_narrowed_this_ty
                    } else {
                        None
                    }
                } else {
                    narrowed_this_ty
                };
            self.infer_one_class_method(
                method,
                nom,
                parent_nom,
                method_env,
                instance_setter_names,
                parent_writable_names,
                annotated_fields,
                placeholder_null_fields,
                bound_own_methods,
                m_narrowed,
                instance_props,
            );
        }
        self.method_mutated_this_fields_stack.pop();
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_one_class_method(
        &mut self,
        method: &ClassMethod,
        nom: NominalId,
        parent_nom: Option<NominalId>,
        method_env: &FlowEnv,
        instance_setter_names: &HashSet<Box<str>>,
        parent_writable_names: &HashSet<Box<str>>,
        annotated_fields: &HashSet<Box<str>>,
        placeholder_null_fields: &HashSet<Box<str>>,
        bound_own_methods: &HashSet<Box<str>>,
        narrowed_this_ty: Option<TypeId>,
        instance_props: &mut BTreeMap<Box<str>, PropEntry>,
    ) {
        let m_jsdoc = method.jsdoc.as_ref();
        let this_ty = if let Some(n_ty) = narrowed_this_ty {
            n_ty
        } else {
            build_object_from_entries(&mut self.store, instance_props, Some(nom), true)
        };
        if self.in_fn_depth == 0
            && self.branch_depth == 0
            && !self.options.strict
            && !self.suppress_diagnostics
            && method.kind == ClassMethodKind::Method
            && self.fn_reads_uninit_placeholder(&method.func)
        {
            self.current_class_nominal.push(nom);
            let (m_fn_ty, sig) = self.build_callback_header(&method.func, None, m_jsdoc);
            let expected_ret = m_jsdoc
                .and_then(|j| j.returns.as_ref())
                .map(|e| self.eval_type(e));
            self.current_class_nominal.pop();
            self.queue_deferred_class_method(
                &method.func,
                method_env,
                &sig,
                this_ty,
                nom,
                parent_nom,
                expected_ret,
            );
            let m_fn_ty = self.inherit_parent_method_optionality(parent_nom, &method.name, m_fn_ty);
            if !bound_own_methods.contains(&method.name) {
                instance_props.insert(
                    method.name.clone(),
                    PropEntry {
                        ty: m_fn_ty,
                        optional: false,
                        readonly: m_jsdoc.is_some_and(|j| j.readonly),
                        visibility: prop_visibility(&method.name, m_jsdoc),
                    },
                );
            }
            return;
        }
        self.this_stack.push(this_ty);
        self.current_class_nominal.push(nom);
        self.super_parent_stack.push(parent_nom);
        let fwd_sig =
            if self.options.strict && m_jsdoc.is_none() && method.kind == ClassMethodKind::Method {
                self.extract_this_forwarding_sig(&method.func, instance_props)
            } else {
                None
            };
        let m_fn_ty = if fwd_sig.is_some() {
            self.infer_method_with_ctx(&method.func, method_env, fwd_sig.as_ref(), m_jsdoc)
        } else {
            self.infer_method(&method.func, method_env, m_jsdoc)
        };
        if !self.options.interface_only
            && !self.options.strict
            && super::super::lifecycle::init_view::is_init_method_name(&method.name)
        {
            let mut visited = HashSet::new();
            let writes = self.compute_fn_definite_outer_writes(&method.func, 0, &mut visited);
            let mut tmp_env = method_env.clone();
            self.promote_outer_placeholders_from_writes(
                writes,
                &mut tmp_env,
                Some(method.name.clone()),
            );
        }
        let m_fn_ty = if method.kind == ClassMethodKind::Method {
            self.inherit_parent_method_optionality(parent_nom, &method.name, m_fn_ty)
        } else {
            m_fn_ty
        };
        self.super_parent_stack.pop();
        self.current_class_nominal.pop();
        self.this_stack.pop();
        let m_fn_ty = if let Ty::Callable(mut c) = self.store.get(m_fn_ty).clone() {
            let mut changed = false;
            let thin_this =
                self.store
                    .object_with_init(Vec::new(), None, None, Some(nom), Vec::new(), true);
            for sig in &mut c.call_sigs {
                if matches!(self.store.get(sig.ret), Ty::Object(o) if o.nominal == Some(nom) && !o.properties.is_empty())
                {
                    sig.ret = thin_this;
                    changed = true;
                }
                if let Some(t) = sig.this_ty
                    && matches!(self.store.get(t), Ty::Object(o) if o.nominal == Some(nom) && !o.properties.is_empty())
                {
                    sig.this_ty = Some(thin_this);
                    changed = true;
                }
            }
            if changed {
                self.store.callable(c)
            } else {
                m_fn_ty
            }
        } else {
            m_fn_ty
        };
        if method.kind == ClassMethodKind::Set {
            return;
        }
        let prop_ty = match method.kind {
            ClassMethodKind::Get => match self.store.get(m_fn_ty) {
                Ty::Callable(c) => c
                    .call_sigs
                    .first()
                    .map(|s| s.ret)
                    .unwrap_or_else(|| self.placeholder_ty()),
                _ => self.placeholder_ty(),
            },
            ClassMethodKind::Set => return,
            ClassMethodKind::Method => m_fn_ty,
        };
        let has_setter_in_chain = instance_setter_names.contains(&method.name)
            || parent_writable_names.contains(&method.name);
        if method.kind != ClassMethodKind::Method || !bound_own_methods.contains(&method.name) {
            instance_props.insert(
                method.name.clone(),
                PropEntry {
                    ty: prop_ty,
                    optional: false,
                    readonly: m_jsdoc.is_some_and(|j| j.readonly)
                        || (method.kind == ClassMethodKind::Get && !has_setter_in_chain),
                    visibility: prop_visibility(&method.name, m_jsdoc),
                },
            );
        }
        if !self.options.interface_only
            && !self.options.strict
            && (!placeholder_null_fields.is_empty()
                || instance_props.values().any(|e| e.ty == TypeStore::UNKNOWN))
        {
            let mut method_writes: BTreeMap<Box<str>, Vec<TypeId>> = BTreeMap::new();
            self.collect_this_writes_in_stmts(&method.func.body, &mut method_writes);
            let mut updated = false;
            for (prop_name, written_tys) in method_writes {
                if annotated_fields.contains(&prop_name) {
                    continue;
                }
                let is_placeholder = placeholder_null_fields.contains(&prop_name);
                let is_unknown = instance_props
                    .get(&prop_name)
                    .is_some_and(|e| e.ty == TypeStore::UNKNOWN);
                if !is_placeholder && !is_unknown {
                    continue;
                }
                let non_null_tys: Vec<TypeId> = written_tys
                    .iter()
                    .copied()
                    .filter(|&t| t != TypeStore::UNKNOWN && !self.store.is_nullable(t))
                    .collect();
                if non_null_tys.is_empty() {
                    continue;
                }
                if non_null_tys
                    .iter()
                    .any(|&t| matches!(self.store.get(t), Ty::Array(e) if *e == TypeStore::NEVER))
                {
                    self.empty_arr_fields.insert((nom, prop_name.clone()));
                }
                let merged_non_null = self.store.union(non_null_tys);
                if let Some(entry) = instance_props.get_mut(&prop_name) {
                    if entry.ty == TypeStore::UNKNOWN {
                        entry.ty = merged_non_null;
                        updated = true;
                    } else if is_placeholder {
                        let next = self.store.union([entry.ty, merged_non_null]);
                        if next != entry.ty {
                            entry.ty = next;
                            updated = true;
                        }
                    }
                }
            }
            if updated {
                let updated_inst =
                    build_object_from_entries(&mut self.store, instance_props, Some(nom), true);
                self.store.set_nominal_instance_ty(nom, updated_inst);
            }
        }
    }

    fn stmts_assign_this_prop_in_set(
        &self,
        stmts: &[lyze_hir::StmtId],
        names: &HashSet<Box<str>>,
    ) -> bool {
        stmts
            .iter()
            .any(|&sid| match &self.hir.stmts[sid.0 as usize] {
                lyze_hir::Stmt::Expr(eid) => matches!(
                    &self.hir.exprs[eid.0 as usize],
                    lyze_hir::Expr::Assign {
                        target: lyze_hir::AssignTarget::Member { object, prop },
                        ..
                    } if names.contains(prop)
                        && matches!(self.hir.exprs[object.0 as usize], lyze_hir::Expr::This)
                ),
                lyze_hir::Stmt::Block(inner) => self.stmts_assign_this_prop_in_set(inner, names),
                lyze_hir::Stmt::If {
                    consequent,
                    alternate,
                    ..
                } => {
                    self.stmts_assign_this_prop_in_set(&[*consequent], names)
                        || alternate
                            .is_some_and(|a| self.stmts_assign_this_prop_in_set(&[a], names))
                }
                lyze_hir::Stmt::While { body, .. }
                | lyze_hir::Stmt::DoWhile { body, .. }
                | lyze_hir::Stmt::For { body, .. }
                | lyze_hir::Stmt::ForIn { body, .. }
                | lyze_hir::Stmt::ForOf { body, .. }
                | lyze_hir::Stmt::Labeled { body, .. } => {
                    self.stmts_assign_this_prop_in_set(&[*body], names)
                }
                lyze_hir::Stmt::Switch { cases, .. } => cases
                    .iter()
                    .any(|c| self.stmts_assign_this_prop_in_set(&c.stmts, names)),
                lyze_hir::Stmt::Try {
                    block,
                    catch_body,
                    finally_body,
                    ..
                } => {
                    self.stmts_assign_this_prop_in_set(block, names)
                        || catch_body
                            .as_ref()
                            .is_some_and(|cb| self.stmts_assign_this_prop_in_set(cb, names))
                        || finally_body
                            .as_ref()
                            .is_some_and(|fb| self.stmts_assign_this_prop_in_set(fb, names))
                }
                _ => false,
            })
    }
}
