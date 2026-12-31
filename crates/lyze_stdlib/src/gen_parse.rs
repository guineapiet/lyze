use std::collections::{HashMap, HashSet};

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BindingPattern, Function, Statement, TSInterfaceDeclaration, TSNamespaceDeclaration,
    TSNamespaceDeclarationBody, TSSignature, TSTypeAliasDeclaration, VariableDeclarator,
};
use oxc_parser::Parser;
use oxc_span::SourceType;

use crate::gen_types::{
    StringPool, extend_type_params, extract_leading_jsdoc, fnv1a_bundle_hash, lower_formal_params,
    lower_function_sig, lower_method_sig, lower_return_type, lower_ts_type, lower_ts_type_with_ctx,
    merge_fn_type, merge_member, property_key_name, ts_type_name_str,
};
use crate::model::{
    DefLoc, StdlibAlias, StdlibFnSig, StdlibGlobal, StdlibIndex, StdlibInterface, StdlibMember,
    StdlibModule, StdlibPack, StdlibSourceBundle, StdlibSourceFile, StdlibType,
};

pub struct Builder {
    pub(crate) pool: StringPool,
    files: Vec<Box<str>>,
    pub(crate) interfaces: HashMap<u32, StdlibInterface>,
    pub(crate) globals: HashMap<u32, StdlibGlobal>,
    pub(crate) aliases: HashMap<u32, StdlibAlias>,
    pub(crate) modules: HashMap<u32, StdlibModule>,
    pub(crate) module_reexports: HashMap<u32, Vec<u32>>,
    pub(crate) module_default_reexports: HashMap<u32, u32>,
    pub(crate) module_member_reexports: HashMap<u32, (u32, u32)>,
    overlay_docs: HashMap<u32, u32>,
}

impl Default for Builder {
    fn default() -> Self {
        Self::new()
    }
}

impl Builder {
    pub fn new() -> Self {
        Self {
            pool: StringPool::new(),
            files: Vec::new(),
            interfaces: HashMap::new(),
            globals: HashMap::new(),
            aliases: HashMap::new(),
            modules: HashMap::new(),
            module_reexports: HashMap::new(),
            module_default_reexports: HashMap::new(),
            module_member_reexports: HashMap::new(),
            overlay_docs: HashMap::new(),
        }
    }

    pub fn parse_file(&mut self, filename: &str, source: &str, pack: StdlibPack, is_overlay: bool) {
        let file_idx = self.files.len() as u16;
        self.files.push(filename.into());

        let allocator = Allocator::default();
        let ret = Parser::new(&allocator, source, SourceType::d_ts()).parse();
        for stmt in &ret.program.body {
            self.visit_statement(stmt, source, file_idx, pack, is_overlay);
        }
    }

    pub fn finish(
        mut self,
        source_files: Vec<StdlibSourceFile>,
    ) -> (StdlibIndex, StdlibSourceBundle) {
        for (name_id, doc_id) in self.overlay_docs.drain().collect::<Vec<_>>() {
            if let Some(g) = self.globals.get_mut(&name_id) {
                let existing_has_mdn = g
                    .doc
                    .is_some_and(|d| self.pool.get(d).contains("developer.mozilla.org"));
                if !existing_has_mdn {
                    g.doc = Some(doc_id);
                }
            }
        }

        self.resolve_ctor_instances();
        self.inherit_member_docs();
        self.promote_window_globals();
        self.finalize_modules();

        let mut interfaces: Vec<StdlibInterface> = self.interfaces.into_values().collect();
        for iface in &mut interfaces {
            iface
                .members
                .sort_by(|a, b| self.pool.get(a.name).cmp(self.pool.get(b.name)));
            iface.extends.dedup();
        }
        interfaces.sort_by(|a, b| self.pool.get(a.name).cmp(self.pool.get(b.name)));

        let mut globals: Vec<StdlibGlobal> = self.globals.into_values().collect();
        globals.sort_by(|a, b| self.pool.get(a.name).cmp(self.pool.get(b.name)));

        let mut aliases: Vec<StdlibAlias> = self.aliases.into_values().collect();
        aliases.sort_by(|a, b| self.pool.get(a.name).cmp(self.pool.get(b.name)));

        let mut modules: Vec<StdlibModule> = self.modules.into_values().collect();
        modules.sort_by(|a, b| self.pool.get(a.name).cmp(self.pool.get(b.name)));

        let version_hash = fnv1a_bundle_hash(&source_files);
        let index = StdlibIndex {
            version_hash,
            strings: self.pool.strings,
            files: self.files,
            interfaces,
            globals,
            aliases,
            modules,
        };
        let bundle = StdlibSourceBundle {
            version_hash,
            files: source_files,
        };
        (index, bundle)
    }

    fn resolve_ctor_instances(&mut self) {
        let global_names: Vec<u32> = self.globals.keys().copied().collect();
        for name_id in global_names {
            let Some(ty) = self.globals.get(&name_id).map(|g| g.ty.clone()) else {
                continue;
            };
            if let StdlibType::Named(iface_id) = ty
                && let Some(inst) = self.find_ctor_instance(iface_id, &mut HashSet::new())
                && let Some(g) = self.globals.get_mut(&name_id)
            {
                g.ctor_instance = Some(inst);
            }
        }
    }

    fn find_ctor_instance(&self, iface_id: u32, visited: &mut HashSet<u32>) -> Option<u32> {
        if !visited.insert(iface_id) {
            return None;
        }
        let iface = self.interfaces.get(&iface_id)?;
        for sig in &iface.ctor_sigs {
            match sig.ret.as_ref() {
                StdlibType::Named(ret_id) | StdlibType::NamedArgs(ret_id, _) => {
                    return Some(*ret_id);
                }
                _ => {}
            }
        }
        for &parent in &iface.extends {
            if let Some(found) = self.find_ctor_instance(parent, visited) {
                return Some(found);
            }
        }
        None
    }

    fn inherit_member_docs(&mut self) {
        let iface_ids: Vec<u32> = self.interfaces.keys().copied().collect();
        let mut updates: Vec<(u32, usize, u32)> = Vec::new();
        for iface_id in iface_ids {
            let Some(iface) = self.interfaces.get(&iface_id) else {
                continue;
            };
            if iface.extends.is_empty() {
                continue;
            }
            for (m_idx, member) in iface.members.iter().enumerate() {
                if member.doc.is_some() {
                    continue;
                }
                if let Some(doc_id) =
                    self.find_inherited_member_doc(iface_id, member.name, &mut HashSet::new())
                {
                    updates.push((iface_id, m_idx, doc_id));
                }
            }
        }
        for (iface_id, m_idx, doc_id) in updates {
            if let Some(iface) = self.interfaces.get_mut(&iface_id)
                && let Some(m) = iface.members.get_mut(m_idx)
            {
                m.doc = Some(doc_id);
            }
        }
    }

    fn find_inherited_member_doc(
        &self,
        iface_id: u32,
        member_name: u32,
        visited: &mut HashSet<u32>,
    ) -> Option<u32> {
        let iface = self.interfaces.get(&iface_id)?;
        for &parent in &iface.extends {
            if !visited.insert(parent) {
                continue;
            }
            if let Some(p_iface) = self.interfaces.get(&parent)
                && let Some(pm) = p_iface.members.iter().find(|m| m.name == member_name)
                && let Some(doc) = pm.doc
            {
                return Some(doc);
            }
            if let Some(found) = self.find_inherited_member_doc(parent, member_name, visited) {
                return Some(found);
            }
        }
        None
    }

    fn promote_window_globals(&mut self) {
        let Some(&window_id) = self.pool.interned.get("Window") else {
            return;
        };
        let mut queue = vec![window_id];
        let mut visited = HashSet::new();
        let mut promoted: Vec<StdlibMember> = Vec::new();
        while let Some(iface_id) = queue.pop() {
            if !visited.insert(iface_id) {
                continue;
            }
            let Some(iface) = self.interfaces.get(&iface_id) else {
                continue;
            };
            for m in &iface.members {
                promoted.push(m.clone());
            }
            for &parent in &iface.extends {
                queue.push(parent);
            }
        }

        for m in promoted {
            if self.globals.contains_key(&m.name) {
                continue;
            }
            let ctor_instance = match &m.ty {
                StdlibType::Named(iface_id) => {
                    self.find_ctor_instance(*iface_id, &mut HashSet::new())
                }
                _ => None,
            };
            self.globals.insert(
                m.name,
                StdlibGlobal {
                    name: m.name,
                    pack: StdlibPack::Dom,
                    ty: m.ty,
                    ctor_instance,
                    doc: m.doc,
                    def: m.def,
                },
            );
        }
    }

    pub(crate) fn visit_statement(
        &mut self,
        stmt: &Statement<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        is_overlay: bool,
    ) {
        match stmt {
            Statement::TSInterfaceDeclaration(decl) if !is_overlay => {
                self.visit_interface(decl, source, file_idx, pack);
            }
            Statement::VariableDeclaration(decl) => {
                let doc =
                    extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
                let def = DefLoc {
                    file_idx,
                    start: decl.span.start,
                    end: decl.span.end,
                };
                for declarator in &decl.declarations {
                    self.visit_var_declarator(declarator, doc, def, source, pack, is_overlay);
                }
            }
            Statement::FunctionDeclaration(decl) => {
                self.visit_function_decl(decl, source, file_idx, pack, is_overlay);
            }
            Statement::ClassDeclaration(decl) if !is_overlay => {
                let _ = self.visit_class_decl(decl, source, file_idx, pack, false);
            }
            Statement::TSTypeAliasDeclaration(decl) if !is_overlay => {
                self.visit_type_alias(decl, source, file_idx, pack);
            }
            Statement::TSNamespaceDeclaration(decl) if !is_overlay => {
                self.visit_namespace(decl, source, file_idx, pack);
            }
            Statement::TSExternalModuleDeclaration(decl) => {
                self.visit_external_module_decl(decl, source, file_idx, pack, is_overlay);
            }
            Statement::TSGlobalDeclaration(decl) => {
                for s in &decl.body.body {
                    self.visit_statement(s, source, file_idx, pack, is_overlay);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn visit_type_alias(
        &mut self,
        decl: &TSTypeAliasDeclaration<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
    ) {
        let name = self.pool.intern(decl.id.name.as_str());
        let type_param_count = decl
            .type_parameters
            .as_ref()
            .map(|tp| tp.params.len().min(255) as u8)
            .unwrap_or(0);
        let tps = extend_type_params(&mut self.pool, &[], decl.type_parameters.as_deref(), false);
        let ty = lower_ts_type(&mut self.pool, &decl.type_annotation, &tps);
        let doc = extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
        let def = DefLoc {
            file_idx,
            start: decl.span.start,
            end: decl.span.end,
        };
        self.aliases.entry(name).or_insert(StdlibAlias {
            name,
            pack,
            type_param_count,
            ty,
            doc,
            def: Some(def),
        });
    }

    fn visit_var_declarator(
        &mut self,
        declarator: &VariableDeclarator<'_>,
        doc: Option<u32>,
        def: DefLoc,
        source: &str,
        pack: StdlibPack,
        is_overlay: bool,
    ) {
        let BindingPattern::BindingIdentifier(id) = &declarator.id else {
            return;
        };
        let name = self.pool.intern(id.name.as_str());
        if is_overlay {
            if let Some(d) = doc {
                self.overlay_docs.insert(name, d);
            }
            return;
        }
        let ty = declarator
            .type_annotation
            .as_ref()
            .map(|ann| {
                lower_ts_type_with_ctx(
                    &mut self.pool,
                    &ann.type_annotation,
                    Some((source, def.file_idx)),
                    &[],
                )
            })
            .unwrap_or(StdlibType::Any);
        if let Some(existing) = self.globals.get_mut(&name) {
            if existing.doc.is_none() {
                existing.doc = doc;
            }
            if matches!(existing.ty, StdlibType::Any) && !matches!(ty, StdlibType::Any) {
                existing.ty = ty;
            }
            if pack == StdlibPack::Es {
                existing.pack = StdlibPack::Es;
            }
        } else {
            self.globals.insert(
                name,
                StdlibGlobal {
                    name,
                    pack,
                    ty,
                    ctor_instance: None,
                    doc,
                    def: Some(def),
                },
            );
        }
    }

    fn visit_function_decl(
        &mut self,
        decl: &Function<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        is_overlay: bool,
    ) {
        let Some(id) = &decl.id else {
            return;
        };
        let name = self.pool.intern(id.name.as_str());
        let doc = extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
        if is_overlay {
            if let Some(d) = doc {
                self.overlay_docs.insert(name, d);
            }
            return;
        }
        let def = DefLoc {
            file_idx,
            start: decl.span.start,
            end: decl.span.end,
        };
        let sig = lower_function_sig(&mut self.pool, decl);
        if let Some(existing) = self.globals.get_mut(&name) {
            existing.ty = merge_fn_type(std::mem::replace(&mut existing.ty, StdlibType::Any), sig);
            if existing.doc.is_none() {
                existing.doc = doc;
            }
            if pack == StdlibPack::Es {
                existing.pack = StdlibPack::Es;
            }
        } else {
            self.globals.insert(
                name,
                StdlibGlobal {
                    name,
                    pack,
                    ty: StdlibType::Fn(sig),
                    ctor_instance: None,
                    doc,
                    def: Some(def),
                },
            );
        }
    }

    pub(crate) fn visit_interface(
        &mut self,
        decl: &TSInterfaceDeclaration<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
    ) {
        self.visit_interface_with_prefix(decl, source, file_idx, pack, None);
    }

    pub(crate) fn visit_interface_with_prefix(
        &mut self,
        decl: &TSInterfaceDeclaration<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
        ns_prefix: Option<&str>,
    ) {
        let name = match ns_prefix {
            Some("NodeJS")
                if matches!(
                    decl.id.name.as_str(),
                    "ReadableStream"
                        | "WritableStream"
                        | "TransformStream"
                        | "ReadableWritablePair"
                        | "ReadWriteStream"
                        | "Readable"
                        | "Writable"
                        | "Duplex"
                        | "Transform"
                        | "Timer"
                        | "Timeout"
                        | "Immediate"
                        | "Global"
                        | "Process"
                ) =>
            {
                let q = format!("NodeJS.{}", decl.id.name.as_str());
                self.pool.intern(&q)
            }
            _ => self.pool.intern(decl.id.name.as_str()),
        };
        let doc = extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
        let def = DefLoc {
            file_idx,
            start: decl.span.start,
            end: decl.span.end,
        };

        let mut extends = Vec::new();
        for heritage in &decl.extends {
            let parent_name = ts_type_name_str(&heritage.type_name);
            extends.push(self.pool.intern(&parent_name));
        }

        let type_param_count = decl
            .type_parameters
            .as_ref()
            .map(|tp| tp.params.len().min(255) as u8)
            .unwrap_or(0);
        let iface_tps =
            extend_type_params(&mut self.pool, &[], decl.type_parameters.as_deref(), false);
        let mut members = Vec::new();
        let mut call_sigs = Vec::new();
        let mut ctor_sigs = Vec::new();
        let mut string_index_sig = None;
        let mut number_index_sig = None;

        for sig in &decl.body.body {
            match sig {
                TSSignature::TSPropertySignature(prop) => {
                    if let Some(prop_name) = property_key_name(&prop.key) {
                        let m_name = self.pool.intern(&prop_name);
                        let m_ty = prop
                            .type_annotation
                            .as_ref()
                            .map(|ann| {
                                lower_ts_type(&mut self.pool, &ann.type_annotation, &iface_tps)
                            })
                            .unwrap_or(StdlibType::Any);
                        let m_doc = extract_leading_jsdoc(source, prop.span.start)
                            .map(|d| self.pool.intern(&d));
                        let m_def = DefLoc {
                            file_idx,
                            start: prop.span.start,
                            end: prop.span.end,
                        };
                        members.push(StdlibMember {
                            name: m_name,
                            ty: m_ty,
                            optional: prop.optional,
                            readonly: prop.readonly,
                            doc: m_doc,
                            def: Some(m_def),
                        });
                    }
                }
                TSSignature::TSMethodSignature(method) => {
                    if let Some(m_str) = property_key_name(&method.key) {
                        let m_name = self.pool.intern(&m_str);
                        let fn_sig = lower_method_sig(&mut self.pool, method, &iface_tps);
                        let m_doc = extract_leading_jsdoc(source, method.span.start)
                            .map(|d| self.pool.intern(&d));
                        let m_def = DefLoc {
                            file_idx,
                            start: method.span.start,
                            end: method.span.end,
                        };
                        members.push(StdlibMember {
                            name: m_name,
                            ty: StdlibType::Fn(fn_sig),
                            optional: method.optional,
                            readonly: false,
                            doc: m_doc,
                            def: Some(m_def),
                        });
                    }
                }
                TSSignature::TSCallSignatureDeclaration(call) => {
                    let tps = extend_type_params(
                        &mut self.pool,
                        &iface_tps,
                        call.type_parameters.as_deref(),
                        false,
                    );
                    let params = lower_formal_params(&mut self.pool, &call.params, &tps);
                    let (ret, type_predicate) = match call.return_type.as_ref() {
                        Some(r) => lower_return_type(
                            &mut self.pool,
                            &r.type_annotation,
                            &call.params,
                            &tps,
                        ),
                        None => (StdlibType::Any, None),
                    };
                    call_sigs.push(StdlibFnSig {
                        params,
                        ret: Box::new(ret),
                        type_predicate,
                    });
                }
                TSSignature::TSConstructSignatureDeclaration(ctor) => {
                    let tps = extend_type_params(
                        &mut self.pool,
                        &iface_tps,
                        ctor.type_parameters.as_deref(),
                        false,
                    );
                    let params = lower_formal_params(&mut self.pool, &ctor.params, &tps);
                    let ret = ctor
                        .return_type
                        .as_ref()
                        .map(|r| lower_ts_type(&mut self.pool, &r.type_annotation, &tps))
                        .unwrap_or(StdlibType::Any);
                    ctor_sigs.push(StdlibFnSig {
                        params,
                        ret: Box::new(ret),
                        type_predicate: None,
                    });
                }
                TSSignature::TSIndexSignature(idx) => {
                    let is_num = matches!(
                        idx.parameter.type_annotation.type_annotation,
                        oxc_ast::ast::TSType::TSNumberKeyword(_)
                    );
                    let ty = lower_ts_type(
                        &mut self.pool,
                        &idx.type_annotation.type_annotation,
                        &iface_tps,
                    );
                    if is_num {
                        number_index_sig = Some(ty);
                    } else {
                        string_index_sig = Some(ty);
                    }
                }
            }
        }

        let entry = self
            .interfaces
            .entry(name)
            .or_insert_with(|| StdlibInterface {
                name,
                pack,
                type_param_count,
                extends: Vec::new(),
                members: Vec::new(),
                call_sigs: Vec::new(),
                ctor_sigs: Vec::new(),
                string_index_sig: None,
                number_index_sig: None,
                doc: None,
                def: Some(def),
            });
        if pack == StdlibPack::Es {
            entry.pack = StdlibPack::Es;
        }
        if entry.type_param_count == 0 && type_param_count > 0 {
            entry.type_param_count = type_param_count;
        }
        if entry.doc.is_none() {
            entry.doc = doc;
        }
        for ext in extends {
            if !entry.extends.contains(&ext) {
                entry.extends.push(ext);
            }
        }
        for m in members {
            merge_member(&mut entry.members, m);
        }
        entry.call_sigs.extend(call_sigs);
        entry.ctor_sigs.extend(ctor_sigs);
        if string_index_sig.is_some() && entry.string_index_sig.is_none() {
            entry.string_index_sig = string_index_sig;
        }
        if number_index_sig.is_some() && entry.number_index_sig.is_none() {
            entry.number_index_sig = number_index_sig;
        }
    }

    fn visit_namespace(
        &mut self,
        decl: &TSNamespaceDeclaration<'_>,
        source: &str,
        file_idx: u16,
        pack: StdlibPack,
    ) {
        let TSNamespaceDeclarationBody::TSModuleBlock(block) = &decl.body else {
            return;
        };
        let ns_name = self.pool.intern(decl.id.name.as_str());
        let ns_doc = extract_leading_jsdoc(source, decl.span.start).map(|d| self.pool.intern(&d));
        let ns_def = DefLoc {
            file_idx,
            start: decl.span.start,
            end: decl.span.end,
        };

        let mut members = Vec::new();
        for stmt in &block.body {
            match stmt {
                Statement::TSInterfaceDeclaration(idecl) => {
                    self.visit_interface_with_prefix(
                        idecl,
                        source,
                        file_idx,
                        pack,
                        Some(decl.id.name.as_str()),
                    );
                }
                Statement::VariableDeclaration(vdecl) => {
                    let m_doc = extract_leading_jsdoc(source, vdecl.span.start)
                        .map(|d| self.pool.intern(&d));
                    let m_def = DefLoc {
                        file_idx,
                        start: vdecl.span.start,
                        end: vdecl.span.end,
                    };
                    for d in &vdecl.declarations {
                        if let BindingPattern::BindingIdentifier(bid) = &d.id {
                            let m_name = self.pool.intern(bid.name.as_str());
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
                            members.push(StdlibMember {
                                name: m_name,
                                ty,
                                optional: false,
                                readonly: false,
                                doc: m_doc,
                                def: Some(m_def),
                            });
                        }
                    }
                }
                Statement::FunctionDeclaration(fdecl) => {
                    if let Some(fid) = &fdecl.id {
                        let m_name = self.pool.intern(fid.name.as_str());
                        let m_doc = extract_leading_jsdoc(source, fdecl.span.start)
                            .map(|d| self.pool.intern(&d));
                        let m_def = DefLoc {
                            file_idx,
                            start: fdecl.span.start,
                            end: fdecl.span.end,
                        };
                        let sig = lower_function_sig(&mut self.pool, fdecl);
                        members.push(StdlibMember {
                            name: m_name,
                            ty: StdlibType::Fn(sig),
                            optional: false,
                            readonly: false,
                            doc: m_doc,
                            def: Some(m_def),
                        });
                    }
                }
                _ => {}
            }
        }

        if members.is_empty() {
            return;
        }
        let iface = self.interfaces.entry(ns_name).or_insert(StdlibInterface {
            name: ns_name,
            pack,
            type_param_count: 0,
            extends: Vec::new(),
            members: Vec::new(),
            call_sigs: Vec::new(),
            ctor_sigs: Vec::new(),
            string_index_sig: None,
            number_index_sig: None,
            doc: ns_doc,
            def: Some(ns_def),
        });
        if iface.doc.is_none() {
            iface.doc = ns_doc;
        }
        for m in members {
            merge_member(&mut iface.members, m);
        }
        self.globals.entry(ns_name).or_insert(StdlibGlobal {
            name: ns_name,
            pack,
            ty: StdlibType::Named(ns_name),
            ctor_instance: None,
            doc: ns_doc,
            def: Some(ns_def),
        });
    }
}
