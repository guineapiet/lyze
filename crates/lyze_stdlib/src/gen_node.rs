use std::collections::HashMap;

use oxc_ast::ast::{
    BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind, Statement,
    TSExternalModuleDeclaration,
};

use crate::gen_node_finalize::{merge_prop, merge_prop_front};
use crate::gen_parse::Builder;
use crate::gen_types::{
    extend_type_params, extract_leading_jsdoc, lower_formal_params, lower_function_sig,
    lower_return_type, lower_ts_type_with_ctx, property_key_name,
};
use crate::model::{
    DefLoc, StdlibFnSig, StdlibGlobal, StdlibInterface, StdlibMember, StdlibModule, StdlibPack,
    StdlibProp, StdlibType,
};

const NODE_ONLY_MODULES: &[&str] = &["ffi", "sea", "sqlite", "test", "test/reporters"];

pub(crate) const NODE_CJS_GLOBALS: &[&str] =
    &["__dirname", "__filename", "exports", "module", "require"];

pub(crate) fn is_bare_allowed(canonical: &str) -> bool {
    !NODE_ONLY_MODULES.contains(&canonical)
}

pub(crate) fn canonical_module_name(raw: &str) -> &str {
    raw.strip_prefix("node:").unwrap_or(raw)
}

impl Builder {
    pub(crate) fn visit_external_module_decl(
        &mut self,
        decl: &TSExternalModuleDeclaration<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        is_overlay: bool,
    ) {
        let Some(block) = &decl.body else {
            return;
        };
        let Some(raw_name) = decl.id.value.as_str() else {
            return;
        };
        let canonical = canonical_module_name(raw_name);
        if canonical.is_empty() || canonical.contains('*') {
            return;
        }
        let mod_name_id = self.pool.intern(canonical);
        let mod_doc = extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
        let mod_def = DefLoc {
            file_idx,
            start: decl.span.start,
            end: decl.span.end,
        };
        let mut exports: Vec<StdlibProp> = Vec::new();
        let mut default_ty: Option<StdlibType> = None;
        let mut reexports: Vec<u32> = Vec::new();
        let mut local_imports: HashMap<u32, u32> = HashMap::new();
        let mut self_aliases: Vec<(u32, u32)> = Vec::new();

        for stmt in &block.body {
            self.visit_module_stmt(
                stmt,
                source,
                file_idx,
                pack,
                is_overlay,
                None,
                mod_name_id,
                &mut exports,
                &mut default_ty,
                &mut reexports,
                &mut local_imports,
                &mut self_aliases,
            );
        }

        for (ns_name_id, alias_id) in self_aliases {
            if let Some(ns_prop) = exports.iter().find(|p| p.name == ns_name_id)
                && matches!(ns_prop.ty, StdlibType::Object(_))
            {
                let mut cloned = ns_prop.clone();
                cloned.name = alias_id;
                if let Some(parent) = exports.iter_mut().find(|p| p.name == ns_name_id)
                    && let StdlibType::Object(ref mut props) = parent.ty
                {
                    merge_prop(props, cloned);
                }
            }
        }

        for target in reexports {
            self.module_reexports
                .entry(mod_name_id)
                .or_default()
                .push(target);
        }

        let entry = self.modules.entry(mod_name_id).or_insert(StdlibModule {
            name: mod_name_id,
            bare_allowed: is_bare_allowed(canonical),
            exports: Vec::new(),
            default_ty: None,
            doc: mod_doc,
            def: Some(mod_def),
        });
        if entry.doc.is_none() {
            entry.doc = mod_doc;
        }
        if is_overlay {
            for exp in exports {
                merge_prop_front(&mut entry.exports, exp);
            }
            if default_ty.is_some() {
                entry.default_ty = default_ty;
            }
        } else {
            for exp in exports {
                merge_prop(&mut entry.exports, exp);
            }
            if entry.default_ty.is_none() && default_ty.is_some() {
                entry.default_ty = default_ty;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn visit_module_stmt(
        &mut self,
        stmt: &Statement<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        is_overlay: bool,
        ns_prefix: Option<&str>,
        mod_name_id: u32,
        exports: &mut Vec<StdlibProp>,
        default_ty: &mut Option<StdlibType>,
        reexports: &mut Vec<u32>,
        local_imports: &mut HashMap<u32, u32>,
        self_aliases: &mut Vec<(u32, u32)>,
    ) {
        match stmt {
            Statement::TSImportEqualsDeclaration(imp) => {
                if let oxc_ast::ast::TSModuleReference::ExternalModuleReference(ext) =
                    &imp.module_reference
                    && let Some(raw) = ext.expression.value.as_str()
                {
                    let target = self.pool.intern(canonical_module_name(raw));
                    local_imports.insert(self.pool.intern(imp.id.name.as_str()), target);
                }
            }
            Statement::ExportNamedDeclaration(exp) => {
                if let Some(ns_name) = ns_prefix {
                    let ns_id = self.pool.intern(ns_name);
                    for spec in &exp.specifiers {
                        let local = spec.local.name();
                        let exported = spec.exported.name();
                        if local.as_str() == ns_name {
                            self_aliases.push((ns_id, self.pool.intern(exported.as_str())));
                        } else if let Some(found) = exports
                            .iter()
                            .find(|p| p.name == self.pool.intern(local.as_str()))
                            .cloned()
                        {
                            let mut aliased = found;
                            aliased.name = self.pool.intern(exported.as_str());
                            merge_prop(exports, aliased);
                        }
                    }
                }
            }
            Statement::ExportDeclaration(exp) => {
                self.visit_export_decl(
                    &exp.declaration,
                    exp.span.start,
                    source,
                    file_idx,
                    pack,
                    is_overlay,
                    ns_prefix,
                    mod_name_id,
                    exports,
                    reexports,
                    local_imports,
                    self_aliases,
                );
            }
            Statement::ExportAllDeclaration(all) => {
                if let Some(raw) = all.source.value.as_str() {
                    let target = canonical_module_name(raw);
                    if !target.is_empty() {
                        reexports.push(self.pool.intern(target));
                    }
                }
            }
            Statement::ExportDefaultDeclaration(def) => {
                if let ExportDefaultDeclarationKind::Identifier(id) = &def.declaration {
                    *default_ty = Some(StdlibType::Named(self.pool.intern(id.name.as_str())));
                }
            }
            Statement::TSExportAssignment(ea) => match &ea.expression {
                oxc_ast::ast::Expression::Identifier(id) => {
                    let sym = self.pool.intern(id.name.as_str());
                    if let Some(&target) = local_imports.get(&sym) {
                        reexports.push(target);
                        self.module_default_reexports.insert(mod_name_id, target);
                    } else {
                        *default_ty = Some(StdlibType::Named(sym));
                    }
                }
                oxc_ast::ast::Expression::StaticMemberExpression(mem) => {
                    if let oxc_ast::ast::Expression::Identifier(obj) = &mem.object {
                        let obj_sym = self.pool.intern(obj.name.as_str());
                        if let Some(&target) = local_imports.get(&obj_sym) {
                            let prop = self.pool.intern(mem.property.name.as_str());
                            self.module_member_reexports
                                .insert(mod_name_id, (target, prop));
                        }
                    }
                }
                _ => {}
            },
            Statement::FunctionDeclaration(decl) => {
                if let Some(id) = &decl.id {
                    let name = self.pool.intern(id.name.as_str());
                    let doc = extract_leading_jsdoc(source, decl.span.start)
                        .map(|d| self.pool.intern(&d));
                    let def = DefLoc {
                        file_idx,
                        start: decl.span.start,
                        end: decl.span.end,
                    };
                    let sig = lower_function_sig(&mut self.pool, decl);
                    let p = StdlibProp {
                        name,
                        ty: StdlibType::Fn(sig),
                        optional: false,
                        readonly: false,
                        doc,
                        def: Some(def),
                    };
                    merge_prop(exports, p);
                }
            }
            Statement::VariableDeclaration(decl) => {
                let doc =
                    extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
                let def = DefLoc {
                    file_idx,
                    start: decl.span.start,
                    end: decl.span.end,
                };
                for d in &decl.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        let name = self.pool.intern(id.name.as_str());
                        let ty = d
                            .type_annotation
                            .as_ref()
                            .map(|a| {
                                lower_ts_type_with_ctx(
                                    &mut self.pool,
                                    &a.type_annotation,
                                    Some((source, file_idx)),
                                    &[],
                                )
                            })
                            .unwrap_or(StdlibType::Any);
                        let p = StdlibProp {
                            name,
                            ty,
                            optional: false,
                            readonly: true,
                            doc,
                            def: Some(def),
                        };
                        merge_prop(exports, p);
                    }
                }
            }
            Statement::ClassDeclaration(cls) => {
                if let Some((name, ctor_ty)) =
                    self.visit_class_decl(cls, source, file_idx, pack, is_overlay)
                {
                    let doc =
                        extract_leading_jsdoc(source, cls.span.start).map(|d| self.pool.intern(&d));
                    let def = DefLoc {
                        file_idx,
                        start: cls.span.start,
                        end: cls.span.end,
                    };
                    let p = StdlibProp {
                        name,
                        ty: ctor_ty,
                        optional: false,
                        readonly: true,
                        doc,
                        def: Some(def),
                    };
                    merge_prop(exports, p);
                }
            }
            Statement::TSInterfaceDeclaration(idecl) => {
                self.visit_interface_with_prefix(idecl, source, file_idx, pack, ns_prefix);
            }
            Statement::TSTypeAliasDeclaration(adecl) => {
                self.visit_type_alias(adecl, source, file_idx, pack);
            }
            Statement::TSNamespaceDeclaration(ns) => {
                self.visit_namespace_in_module(
                    ns,
                    source,
                    file_idx,
                    pack,
                    mod_name_id,
                    exports,
                    local_imports,
                    self_aliases,
                );
            }
            Statement::TSGlobalDeclaration(g) => {
                for s in &g.body.body {
                    self.visit_statement(s, source, file_idx, pack, is_overlay);
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn visit_export_decl(
        &mut self,
        decl: &Declaration<'_>,
        exp_start: u32,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        is_overlay: bool,
        ns_prefix: Option<&str>,
        mod_name_id: u32,
        exports: &mut Vec<StdlibProp>,
        reexports: &mut Vec<u32>,
        local_imports: &mut HashMap<u32, u32>,
        self_aliases: &mut Vec<(u32, u32)>,
    ) {
        match decl {
            Declaration::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    let name = self.pool.intern(id.name.as_str());
                    let doc = extract_leading_jsdoc(source, exp_start)
                        .or_else(|| extract_leading_jsdoc(source, f.span.start))
                        .map(|d| self.pool.intern(&d));
                    let def = DefLoc {
                        file_idx,
                        start: f.span.start,
                        end: f.span.end,
                    };
                    let sig = lower_function_sig(&mut self.pool, f);
                    let p = StdlibProp {
                        name,
                        ty: StdlibType::Fn(sig),
                        optional: false,
                        readonly: false,
                        doc,
                        def: Some(def),
                    };
                    merge_prop(exports, p);
                }
            }
            Declaration::VariableDeclaration(v) => {
                let doc = extract_leading_jsdoc(source, exp_start)
                    .or_else(|| extract_leading_jsdoc(source, v.span.start))
                    .map(|d| self.pool.intern(&d));
                let def = DefLoc {
                    file_idx,
                    start: v.span.start,
                    end: v.span.end,
                };
                for d in &v.declarations {
                    if let BindingPattern::BindingIdentifier(id) = &d.id {
                        let name = self.pool.intern(id.name.as_str());
                        let ty = d
                            .type_annotation
                            .as_ref()
                            .map(|a| {
                                lower_ts_type_with_ctx(
                                    &mut self.pool,
                                    &a.type_annotation,
                                    Some((source, file_idx)),
                                    &[],
                                )
                            })
                            .unwrap_or(StdlibType::Any);
                        let p = StdlibProp {
                            name,
                            ty,
                            optional: false,
                            readonly: true,
                            doc,
                            def: Some(def),
                        };
                        merge_prop(exports, p);
                    }
                }
            }
            Declaration::ClassDeclaration(c) => {
                if let Some((name, ctor_ty)) =
                    self.visit_class_decl(c, source, file_idx, pack, false)
                {
                    let doc = extract_leading_jsdoc(source, exp_start)
                        .or_else(|| extract_leading_jsdoc(source, c.span.start))
                        .map(|d| self.pool.intern(&d));
                    let def = DefLoc {
                        file_idx,
                        start: c.span.start,
                        end: c.span.end,
                    };
                    let p = StdlibProp {
                        name,
                        ty: ctor_ty,
                        optional: false,
                        readonly: true,
                        doc,
                        def: Some(def),
                    };
                    merge_prop(exports, p);
                }
            }
            Declaration::TSInterfaceDeclaration(idecl) => {
                self.visit_interface_with_prefix(idecl, source, file_idx, pack, ns_prefix);
            }
            Declaration::TSTypeAliasDeclaration(adecl) => {
                self.visit_type_alias(adecl, source, file_idx, pack);
            }
            Declaration::TSNamespaceDeclaration(ns) => {
                self.visit_namespace_in_module(
                    ns,
                    source,
                    file_idx,
                    pack,
                    mod_name_id,
                    exports,
                    local_imports,
                    self_aliases,
                );
            }
            Declaration::TSGlobalDeclaration(g) => {
                for s in &g.body.body {
                    self.visit_statement(s, source, file_idx, pack, is_overlay);
                }
            }
            _ => {
                let _ = reexports;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn visit_namespace_in_module(
        &mut self,
        ns: &oxc_ast::ast::TSNamespaceDeclaration<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        mod_name_id: u32,
        exports: &mut Vec<StdlibProp>,
        local_imports: &mut HashMap<u32, u32>,
        self_aliases: &mut Vec<(u32, u32)>,
    ) {
        let oxc_ast::ast::TSNamespaceDeclarationBody::TSModuleBlock(block) = &ns.body else {
            return;
        };
        let mut ns_props: Vec<StdlibProp> = Vec::new();
        let mut dummy_def = None;
        let mut dummy_reexports = Vec::new();
        for s in &block.body {
            self.visit_module_stmt(
                s,
                source,
                file_idx,
                pack,
                false,
                Some(ns.id.name.as_str()),
                mod_name_id,
                &mut ns_props,
                &mut dummy_def,
                &mut dummy_reexports,
                local_imports,
                self_aliases,
            );
        }
        if !ns_props.is_empty() {
            let name = self.pool.intern(ns.id.name.as_str());
            let doc = extract_leading_jsdoc(source, ns.span.start).map(|d| self.pool.intern(&d));
            let def = DefLoc {
                file_idx,
                start: ns.span.start,
                end: ns.span.end,
            };
            merge_prop(
                exports,
                StdlibProp {
                    name,
                    ty: StdlibType::Object(ns_props),
                    optional: false,
                    readonly: true,
                    doc,
                    def: Some(def),
                },
            );
        }
    }

    pub(crate) fn visit_class_decl(
        &mut self,
        cls: &Class<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        is_overlay: bool,
    ) -> Option<(u32, StdlibType)> {
        let id = cls.id.as_ref()?;
        let name = self.pool.intern(id.name.as_str());
        let doc = extract_leading_jsdoc(source, cls.span.start).map(|d| self.pool.intern(&d));
        let def = DefLoc {
            file_idx,
            start: cls.span.start,
            end: cls.span.end,
        };
        let tps = extend_type_params(&mut self.pool, &[], cls.type_parameters.as_deref(), false);
        let type_param_count = cls
            .type_parameters
            .as_ref()
            .map(|tp| tp.params.len().min(255) as u8)
            .unwrap_or(0);
        let mut extends = Vec::new();
        if let Some(heritage) = &cls.heritage
            && let oxc_ast::ast::Expression::Identifier(sup) = &heritage.expression
        {
            extends.push(self.pool.intern(sup.name.as_str()));
        }
        let mut members = Vec::new();
        let mut static_props = Vec::new();
        let mut ctor_sigs = Vec::new();

        for el in &cls.body.body {
            match el {
                ClassElement::MethodDefinition(m) => {
                    let m_doc =
                        extract_leading_jsdoc(source, m.span.start).map(|d| self.pool.intern(&d));
                    let m_def = DefLoc {
                        file_idx,
                        start: m.span.start,
                        end: m.span.end,
                    };
                    if matches!(m.kind, oxc_ast::ast::MethodDefinitionKind::Constructor) {
                        let params = lower_formal_params(&mut self.pool, &m.value.params, &tps);
                        ctor_sigs.push(StdlibFnSig {
                            params,
                            ret: Box::new(StdlibType::Named(name)),
                            type_predicate: None,
                            throws: Vec::new(),
                            ambient_throws: Vec::new(),
                            rejects: Vec::new(),
                        });
                    } else if let Some(prop_name) = property_key_name(&m.key) {
                        let m_name = self.pool.intern(&prop_name);
                        let m_tps = extend_type_params(
                            &mut self.pool,
                            &tps,
                            m.value.type_parameters.as_deref(),
                            false,
                        );
                        let params = lower_formal_params(&mut self.pool, &m.value.params, &m_tps);
                        let (ret, type_predicate) = match m.value.return_type.as_ref() {
                            Some(r) => lower_return_type(
                                &mut self.pool,
                                &r.type_annotation,
                                &m.value.params,
                                &m_tps,
                            ),
                            None => (StdlibType::Any, None),
                        };
                        let ty = StdlibType::Fn(StdlibFnSig {
                            params,
                            ret: Box::new(ret),
                            type_predicate,
                            throws: Vec::new(),
                            ambient_throws: Vec::new(),
                            rejects: Vec::new(),
                        });
                        if m.r#static {
                            merge_prop(
                                &mut static_props,
                                StdlibProp {
                                    name: m_name,
                                    ty,
                                    optional: m.optional,
                                    readonly: false,
                                    doc: m_doc,
                                    def: Some(m_def),
                                },
                            );
                        } else {
                            crate::gen_types::merge_member(
                                &mut members,
                                StdlibMember {
                                    name: m_name,
                                    ty,
                                    optional: m.optional,
                                    readonly: false,
                                    doc: m_doc,
                                    def: Some(m_def),
                                },
                            );
                        }
                    }
                }
                ClassElement::PropertyDefinition(p) => {
                    if let Some(prop_name) = property_key_name(&p.key) {
                        let m_name = self.pool.intern(&prop_name);
                        let m_doc = extract_leading_jsdoc(source, p.span.start)
                            .map(|d| self.pool.intern(&d));
                        let m_def = DefLoc {
                            file_idx,
                            start: p.span.start,
                            end: p.span.end,
                        };
                        let ty = p
                            .type_annotation
                            .as_ref()
                            .map(|a| {
                                lower_ts_type_with_ctx(
                                    &mut self.pool,
                                    &a.type_annotation,
                                    None,
                                    &tps,
                                )
                            })
                            .unwrap_or(StdlibType::Any);
                        if p.r#static {
                            merge_prop(
                                &mut static_props,
                                StdlibProp {
                                    name: m_name,
                                    ty,
                                    optional: p.optional,
                                    readonly: p.readonly,
                                    doc: m_doc,
                                    def: Some(m_def),
                                },
                            );
                        } else {
                            crate::gen_types::merge_member(
                                &mut members,
                                StdlibMember {
                                    name: m_name,
                                    ty,
                                    optional: p.optional,
                                    readonly: p.readonly,
                                    doc: m_doc,
                                    def: Some(m_def),
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }

        let type_param_defaults: Vec<StdlibType> = tps
            .iter()
            .map(|t| t.fallback.clone().unwrap_or(StdlibType::Any))
            .collect();
        let iface = self.interfaces.entry(name).or_insert(StdlibInterface {
            name,
            pack,
            type_param_count,
            type_param_defaults: type_param_defaults.clone(),
            extends: Vec::new(),
            members: Vec::new(),
            call_sigs: Vec::new(),
            ctor_sigs: Vec::new(),
            string_index_sig: None,
            number_index_sig: None,
            doc: None,
            def: Some(def),
        });
        if iface.doc.is_none() {
            iface.doc = doc;
        }
        if iface.type_param_count == 0 && type_param_count > 0 {
            iface.type_param_count = type_param_count;
            iface.type_param_defaults = type_param_defaults;
        } else if iface.type_param_defaults.is_empty() && !type_param_defaults.is_empty() {
            iface.type_param_defaults = type_param_defaults;
        }
        for ext in extends {
            if !iface.extends.contains(&ext) {
                iface.extends.push(ext);
            }
        }
        for m in members {
            if is_overlay {
                if let Some(existing) = iface.members.iter_mut().find(|em| em.name == m.name) {
                    if m.doc.is_some() {
                        existing.doc = m.doc;
                    }
                    existing.ty = m.ty;
                } else {
                    iface.members.push(m);
                }
            } else {
                crate::gen_types::merge_member(&mut iface.members, m);
            }
        }
        if ctor_sigs.is_empty() {
            ctor_sigs.push(StdlibFnSig {
                params: Vec::new(),
                ret: Box::new(StdlibType::Named(name)),
                type_predicate: None,
                throws: Vec::new(),
                ambient_throws: Vec::new(),
                rejects: Vec::new(),
            });
        }
        let non_self_props: Vec<StdlibProp> = static_props
            .iter()
            .filter(|p| p.name != name)
            .cloned()
            .collect();
        let inner_ctor = StdlibType::CtorObject {
            props: non_self_props,
            call_sigs: Vec::new(),
            ctor_sigs: ctor_sigs.clone(),
        };
        for p in &mut static_props {
            if p.name == name && matches!(p.ty, StdlibType::Named(id) if id == name) {
                p.ty = inner_ctor.clone();
            }
        }
        let ctor_ty = StdlibType::CtorObject {
            props: static_props,
            call_sigs: Vec::new(),
            ctor_sigs,
        };
        if pack == StdlibPack::Es || pack == StdlibPack::Node {
            let entry = self.globals.entry(name).or_insert(StdlibGlobal {
                name,
                pack,
                ty: ctor_ty.clone(),
                ctor_instance: Some(name),
                doc,
                def: Some(def),
            });
            if entry.ctor_instance.is_none() {
                entry.ctor_instance = Some(name);
            }
        }
        Some((name, ctor_ty))
    }
}
