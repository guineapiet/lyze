use lyze_db::{Db, FileKind, JsUnit, SourceFile};
use lyze_hir::{
    BindingId, BindingKind, HirSourceMap, HirUnit, JsDocInfo, Pattern, Stmt, TextSpan, unit_hir,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_types::{EnvKind, ExportedTy, FnSig, ThrowKind, Ty, TypeId, TypeStore};

pub(crate) enum SymbolTarget {
    Binding(BindingId),
    Unresolved(Box<str>),
}

pub(crate) fn span_contains(span: TextSpan, offset: u32) -> bool {
    offset >= span.start && offset <= span.end
}

pub(crate) fn span_len(span: TextSpan) -> u32 {
    span.end.saturating_sub(span.start)
}

pub(crate) fn env_kind_for_file(db: &dyn Db, file: SourceFile) -> EnvKind {
    if file.kind(db) != FileKind::Js {
        return EnvKind::Universal;
    }
    let ext = file
        .path(db)
        .extension()
        .and_then(|e| e.to_str())
        .map(|e| e.to_ascii_lowercase());
    match ext.as_deref() {
        Some("cjs") => EnvKind::NodeCjs,
        Some("mjs") => EnvKind::IsomorphicEsm,
        _ => {
            let hir = unit_hir(db, JsUnit::Standalone(file));
            if hir.is_module {
                EnvKind::IsomorphicEsm
            } else {
                EnvKind::Universal
            }
        }
    }
}

pub(crate) fn binding_kind_label(kind: BindingKind) -> &'static str {
    match kind {
        BindingKind::Var => "var",
        BindingKind::Let => "let",
        BindingKind::Const => "const",
        BindingKind::Function => "function",
        BindingKind::Class => "class",
        BindingKind::Param => "param",
        BindingKind::Import => "import",
        BindingKind::CatchParam => "catch",
    }
}

pub(crate) fn is_concrete_type(store: &TypeStore, id: TypeId) -> bool {
    !matches!(
        store.get(id),
        Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown | Ty::Never
    )
}

pub(crate) fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

pub(crate) fn snap_char_boundary(text: &str, idx: usize) -> usize {
    let mut i = idx.min(text.len());
    while i > 0 && !text.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn format_exported_param_ty_mode(store: &TypeStore, exp: &ExportedTy, jsdoc: bool) -> String {
    match exp {
        ExportedTy::String => "string".to_string(),
        ExportedTy::Number => "number".to_string(),
        ExportedTy::Boolean => "boolean".to_string(),
        ExportedTy::BigInt => "bigint".to_string(),
        ExportedTy::Symbol => "symbol".to_string(),
        ExportedTy::Undefined => "undefined".to_string(),
        ExportedTy::Null => "null".to_string(),
        ExportedTy::RefinedNumber(_) if jsdoc => "number".to_string(),
        ExportedTy::RefinedString(_) if jsdoc => "string".to_string(),
        ExportedTy::RefinedBigInt(_) if jsdoc => "bigint".to_string(),
        ExportedTy::RefinedNumber(nd) => nd.display(false),
        ExportedTy::RefinedString(sd) => sd.display(),
        ExportedTy::RefinedBigInt(bd) => bd.display(),
        _ => {
            let mut tmp = store.clone();
            let id = lyze_types::import_ty(&mut tmp, exp);
            if jsdoc {
                tmp.display_jsdoc(id)
            } else {
                tmp.display(id)
            }
        }
    }
}

pub(crate) fn format_fn_sig_param_ty(
    store: &TypeStore,
    sig: &FnSig,
    idx: usize,
    ty: TypeId,
) -> String {
    if let Some(summary) = &sig.summary
        && let Some(Some(exp)) = summary.inferred_params.get(idx)
        && (matches!(store.get(ty), Ty::Dynamic(_))
            || matches!(
                (store.get(ty), exp),
                (Ty::Number, ExportedTy::RefinedNumber(_))
                    | (Ty::String, ExportedTy::RefinedString(_))
                    | (Ty::BigInt, ExportedTy::RefinedBigInt(_))
            ))
    {
        return format_exported_param_ty_mode(store, exp, false);
    }
    store.display(ty)
}

pub(crate) fn format_fn_sig_param_ty_jsdoc(
    store: &TypeStore,
    sig: &FnSig,
    idx: usize,
    ty: TypeId,
) -> String {
    if let Some(summary) = &sig.summary
        && let Some(Some(exp)) = summary.inferred_params.get(idx)
        && (matches!(store.get(ty), Ty::Dynamic(_))
            || matches!(
                (store.get(ty), exp),
                (Ty::Number, ExportedTy::RefinedNumber(_))
                    | (Ty::String, ExportedTy::RefinedString(_))
                    | (Ty::BigInt, ExportedTy::RefinedBigInt(_))
            ))
    {
        return format_exported_param_ty_mode(store, exp, true);
    }
    store.display_jsdoc(ty)
}

pub(crate) fn fn_domain_throw_names(store: &TypeStore, sig: &FnSig) -> Vec<String> {
    if let Some(summary) = &sig.summary {
        let mut names: Vec<String> = summary
            .throws
            .iter()
            .filter(|gt| matches!(gt.kind, ThrowKind::DomainFailure))
            .map(|gt| gt.err_shape.display_name().to_string())
            .collect();
        names.sort();
        names.dedup();
        return names;
    }
    let mut names: Vec<String> = sig
        .throws
        .iter()
        .map(|&t| {
            if let Ty::Object(obj) = store.get(t)
                && let Some(nom) = obj.nominal
            {
                return store.nominal_name(nom).to_string();
            }
            store.display(t)
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

pub(crate) fn fn_reject_names(store: &TypeStore, sig: &FnSig) -> Vec<String> {
    let mut names: Vec<String> = sig
        .rejects
        .iter()
        .map(|&t| {
            if let Ty::Object(obj) = store.get(t)
                && let Some(nom) = obj.nominal
            {
                return store.nominal_name(nom).to_string();
            }
            store.display(t)
        })
        .collect();
    names.sort();
    names.dedup();
    names
}

pub(crate) fn append_jsdoc(contents: &mut String, jsdoc: Option<&JsDocInfo>) {
    let Some(doc) = jsdoc else {
        return;
    };
    if let Some(summary) = &doc.summary
        && !summary.is_empty()
    {
        contents.push_str("\n\n");
        contents.push_str(summary);
    }
    if let Some(reason) = &doc.deprecated {
        if reason.is_empty() {
            contents.push_str("\n\n**Deprecated**");
        } else {
            contents.push_str("\n\n**Deprecated:** ");
            contents.push_str(reason);
        }
    }
}

pub(crate) fn format_jsdoc_doc(jsdoc: Option<&JsDocInfo>) -> Option<String> {
    let doc = jsdoc?;
    let mut out = String::new();
    append_jsdoc(&mut out, Some(doc));
    let trimmed = out.trim_start();
    (!trimmed.is_empty()).then(|| trimmed.to_string())
}

pub(crate) fn lookup_binding_jsdoc(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    binding_id: BindingId,
) -> Option<JsDocInfo> {
    if let Some((_, doc)) = hir.binding_jsdoc.iter().find(|(id, _)| *id == binding_id) {
        return Some(doc.clone());
    }
    let binding = hir.bindings.get(binding_id.0 as usize)?;
    if binding.kind != BindingKind::Import {
        return None;
    }
    let html_host = (file.kind(db) == FileKind::Html).then_some(file);
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let Some(spec) = specifiers.iter().find(|s| s.local == binding_id) else {
            continue;
        };
        let ResolutionResult::LocalFile(path) =
            resolve_specifier(db, file, source, ResolveMode::Esm, html_host)
        else {
            return None;
        };
        let target = db.file_for_path(&path)?;
        let target_hir = unit_hir(db, JsUnit::Standalone(target));
        let target_bid = find_exported_binding_id(&target_hir, &spec.imported)?;
        return target_hir
            .binding_jsdoc
            .iter()
            .find(|(id, _)| *id == target_bid)
            .map(|(_, doc)| doc.clone());
    }
    None
}

fn find_exported_binding_id(hir: &HirUnit, export_name: &str) -> Option<BindingId> {
    if let Some(decl) = hir
        .top_level_decls
        .iter()
        .find(|d| d.name.as_ref() == export_name)
    {
        return Some(decl.binding);
    }

    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ExportNamed { specifiers, .. } => {
                for (_, exported, local_bid) in specifiers {
                    if exported.as_ref() == export_name
                        && let Some(bid) = local_bid
                    {
                        return Some(*bid);
                    }
                }
            }
            Stmt::ExportDefault { decl: Some(d), .. } if export_name == "default" => {
                match &hir.stmts[d.0 as usize] {
                    Stmt::FunctionDecl(f) => return f.name,
                    Stmt::ClassDecl(c) => return c.name,
                    _ => {}
                }
            }
            _ => {}
        }
    }

    None
}

pub(crate) fn target_at_offset(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    local_offset: u32,
) -> Option<SymbolTarget> {
    let mut best: Option<(u32, SymbolTarget)> = None;

    for (idx, &span) in source_map.binding_spans.iter().enumerate() {
        if !span_contains(span, local_offset) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _)| len < *best_len) {
            best = Some((len, SymbolTarget::Binding(BindingId(idx as u32))));
        }
    }

    for (idx, &span) in source_map.reference_spans.iter().enumerate() {
        if !span_contains(span, local_offset) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _)| len < *best_len)
            && let Some(ref_data) = hir.references.get(idx)
        {
            let target = match ref_data.resolved {
                Some(bid) => SymbolTarget::Binding(bid),
                None => SymbolTarget::Unresolved(ref_data.name.clone()),
            };
            best = Some((len, target));
        }
    }

    best.map(|(_, t)| t)
}

pub(crate) fn collect_pattern_bindings(pattern: &Pattern, out: &mut Vec<BindingId>) {
    match pattern {
        Pattern::Ident(bid) => out.push(*bid),
        Pattern::Object { props, rest } => {
            for (_, inner, _) in props {
                collect_pattern_bindings(inner, out);
            }
            if let Some(r) = rest {
                collect_pattern_bindings(r, out);
            }
        }
        Pattern::Array { elements, rest } => {
            for (inner, _) in elements {
                if let Some(p) = inner {
                    collect_pattern_bindings(p, out);
                }
            }
            if let Some(r) = rest {
                collect_pattern_bindings(r, out);
            }
        }
        Pattern::Other => {}
    }
}
