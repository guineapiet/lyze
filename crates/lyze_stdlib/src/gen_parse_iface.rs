use oxc_ast::ast::{TSInterfaceDeclaration, TSSignature};

use crate::gen_parse::Builder;
use crate::gen_types::{
    extend_type_params, extract_leading_jsdoc, lower_formal_params, lower_method_sig,
    lower_return_type, lower_ts_type, merge_member, property_key_name, ts_type_name_str,
};
use crate::model::{DefLoc, StdlibFnSig, StdlibInterface, StdlibMember, StdlibPack, StdlibType};

impl Builder {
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
        let substitute_iface_tps = matches!(
            decl.id.name.as_str(),
            "Int8Array"
                | "Uint8Array"
                | "Uint8ClampedArray"
                | "Int16Array"
                | "Uint16Array"
                | "Int32Array"
                | "Uint32Array"
                | "Float16Array"
                | "Float32Array"
                | "Float64Array"
                | "BigInt64Array"
                | "BigUint64Array"
                | "DataView"
                | "ArrayBufferView"
        );
        let iface_tps = extend_type_params(
            &mut self.pool,
            &[],
            decl.type_parameters.as_deref(),
            substitute_iface_tps,
        );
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
                        throws: Vec::new(),
                        ambient_throws: Vec::new(),
                        rejects: Vec::new(),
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
                        throws: Vec::new(),
                        ambient_throws: Vec::new(),
                        rejects: Vec::new(),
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

        let type_param_defaults: Vec<StdlibType> = iface_tps
            .iter()
            .map(|t| t.fallback.clone().unwrap_or(StdlibType::Any))
            .collect();
        let entry = self
            .interfaces
            .entry(name)
            .or_insert_with(|| StdlibInterface {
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
        if pack == StdlibPack::Es {
            entry.pack = StdlibPack::Es;
        }
        if entry.type_param_count == 0 && type_param_count > 0 {
            entry.type_param_count = type_param_count;
            entry.type_param_defaults = type_param_defaults;
        } else if entry.type_param_defaults.is_empty() && !type_param_defaults.is_empty() {
            entry.type_param_defaults = type_param_defaults;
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
}
