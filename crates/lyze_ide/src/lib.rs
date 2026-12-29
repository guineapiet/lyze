mod stdlib_ide;

use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

use lyze_check::InferredUnit;
pub use lyze_check::{CheckOptions, Diagnostic, Severity};
use lyze_db::{Db, FileKind, JsUnit, RootDatabase, ScriptId, SourceFile};
use lyze_hir::{
    BindingId, BindingKind, Expr, HirSourceMap, HirUnit, JsDocInfo, Pattern, ScriptKind, Stmt,
    TextSpan, html_importmap_data, html_importmap_source_map, html_script_body, html_source_map,
    html_structure, unit_hir, unit_source_map,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_html_script_src, resolve_specifier};
use lyze_types::{
    CallThrowInfo, EnvKind, ExportedTy, FnSig, InferOptions, ThrowKind, Ty, TypeId, TypeStore,
    builtin_globals, infer_unit, list_properties,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoverResult {
    pub contents: String,
    pub span: TextSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Location {
    pub path: PathBuf,
    pub span: TextSpan,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum InlayHintKind {
    Type,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlayHint {
    pub offset: u32,
    pub label: String,
    pub kind: InlayHintKind,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CompletionKind {
    Property,
    Method,
    Function,
    Variable,
    Class,
    File,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompletionItem {
    pub label: String,
    pub detail: Option<String>,
    pub kind: CompletionKind,
    pub documentation: Option<String>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Class,
    Variable,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentSymbol {
    pub name: String,
    pub kind: SymbolKind,
    pub span: TextSpan,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamInfo {
    pub label: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureInfo {
    pub label: String,
    pub documentation: Option<String>,
    pub params: Vec<ParamInfo>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignatureHelpResult {
    pub signatures: Vec<SignatureInfo>,
    pub active_signature: u32,
    pub active_parameter: u32,
}

pub fn diagnostics(db: &dyn Db, file: SourceFile, options: CheckOptions) -> Vec<Diagnostic> {
    lyze_check::check_file_with_options(db, file, options)
}

pub fn hover(db: &dyn Db, file: SourceFile, offset: u32) -> Option<HoverResult> {
    if file.kind(db) == FileKind::Html {
        if let Some(res) = hover_html_attr_or_importmap(db, file, offset) {
            return Some(res);
        }
        let body_span = find_html_js_script_at(db, file, offset)?.1;
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        let unit = units.iter().find(|u| u.base_offset == body_span.start)?;
        return hover_in_unit(db, file, unit, offset);
    }

    if file.kind(db) == FileKind::Dts {
        return None;
    }

    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
    let unit = units.first()?;
    hover_in_unit(db, file, unit, offset)
}

pub fn signature_help(db: &dyn Db, file: SourceFile, offset: u32) -> Option<SignatureHelpResult> {
    if file.kind(db) == FileKind::Html {
        let (script_id, body_span) = find_html_js_script_at(db, file, offset)?;
        let raw_text = html_script_body(db, file, script_id).as_deref()?;
        let local_offset = offset.saturating_sub(body_span.start);
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        let unit = units.iter().find(|u| u.base_offset == body_span.start);
        return signature_help_in_js(db, file, raw_text, local_offset, unit, EnvKind::Browser);
    }

    if file.kind(db) == FileKind::Dts {
        return None;
    }

    let raw_text = file.text(db);
    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
    let unit = units.first();
    let env = env_kind_for_file(db, file);
    signature_help_in_js(db, file, raw_text, offset, unit, env)
}

pub fn goto_definition(db: &dyn Db, file: SourceFile, offset: u32) -> Option<Location> {
    if file.kind(db) == FileKind::Html {
        if let Some(loc) = goto_def_html_attr_or_importmap(db, file, offset) {
            return Some(loc);
        }
        let (script_id, body_span) = find_html_js_script_at(db, file, offset)?;
        let unit = JsUnit::Embedded {
            host: file,
            script: script_id,
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        return goto_def_in_unit(db, file, &hir, &source_map, body_span.start, offset);
    }

    if file.kind(db) == FileKind::Dts {
        return None;
    }

    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    let source_map = unit_source_map(db, unit);
    goto_def_in_unit(db, file, &hir, &source_map, 0, offset)
}

pub fn inlay_hints(db: &dyn Db, file: SourceFile, range: Option<TextSpan>) -> Vec<InlayHint> {
    let mut hints = Vec::new();
    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());

    for unit in &units {
        for stmt in &unit.hir.stmts {
            if let Stmt::VarDecl {
                declarators,
                kind: BindingKind::Let | BindingKind::Const | BindingKind::Var,
            } = stmt
            {
                for decl in declarators {
                    let mut bindings = Vec::new();
                    collect_pattern_bindings(&decl.pattern, &mut bindings);
                    for binding_id in bindings {
                        let idx = binding_id.0 as usize;
                        let Some(&life_ty) = unit.inference.binding_types.get(idx) else {
                            continue;
                        };
                        let init_ty = unit
                            .inference
                            .binding_init_types
                            .get(idx)
                            .copied()
                            .unwrap_or(life_ty);
                        if !is_concrete_type(&unit.inference.store, life_ty) {
                            continue;
                        }
                        let life_display = unit.inference.store.display(life_ty);
                        if init_ty != life_ty && life_display.len() > 25 {
                            continue;
                        }
                        let Some(&span) = unit.source_map.binding_spans.get(idx) else {
                            continue;
                        };
                        let offset = span.end.saturating_add(unit.base_offset);
                        if let Some(r) = range
                            && (offset < r.start || offset > r.end)
                        {
                            continue;
                        }
                        hints.push(InlayHint {
                            offset,
                            label: format!(": {life_display}"),
                            kind: InlayHintKind::Type,
                        });
                    }
                }
            }
        }
    }

    hints.sort_by(|a, b| (a.offset, a.label.as_str()).cmp(&(b.offset, b.label.as_str())));
    hints
}

pub fn completions(db: &dyn Db, file: SourceFile, offset: u32) -> Vec<CompletionItem> {
    if file.kind(db) == FileKind::Html {
        if let Some(items) = complete_html_script_src(db, file, offset) {
            return items;
        }
        let Some((script_id, body_span)) = find_html_js_script_at(db, file, offset) else {
            return Vec::new();
        };
        let Some(raw_text) = html_script_body(db, file, script_id) else {
            return Vec::new();
        };
        let local_offset = offset.saturating_sub(body_span.start);
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        let unit = units.iter().find(|u| u.base_offset == body_span.start);
        let extra_globals = collect_html_classic_globals(db, file, script_id);
        return complete_in_js(
            raw_text,
            local_offset,
            unit,
            EnvKind::Browser,
            &extra_globals,
        );
    }

    if file.kind(db) == FileKind::Dts {
        return Vec::new();
    }

    let raw_text = file.text(db);
    let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
    let unit = units.first();
    let env = env_kind_for_file(db, file);
    complete_in_js(raw_text, offset, unit, env, &[])
}

pub fn find_references(db: &dyn Db, file: SourceFile, offset: u32) -> Vec<Location> {
    let mut locations = Vec::new();

    if file.kind(db) == FileKind::Html {
        let Some((script_id, body_span)) = find_html_js_script_at(db, file, offset) else {
            return locations;
        };
        let unit = JsUnit::Embedded {
            host: file,
            script: script_id,
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        let local_offset = offset.saturating_sub(body_span.start);
        let target = target_at_offset(&hir, &source_map, local_offset);

        match target {
            Some(SymbolTarget::Binding(bid)) => {
                let binding = &hir.bindings[bid.0 as usize];
                let is_top_classic = !hir.is_module
                    && hir
                        .top_level_decls
                        .iter()
                        .any(|d| d.binding == bid && d.name == binding.name);
                if is_top_classic {
                    collect_html_global_refs(db, file, &binding.name, &mut locations);
                } else {
                    collect_local_refs(
                        file.path(db),
                        &hir,
                        &source_map,
                        body_span.start,
                        bid,
                        &mut locations,
                    );
                }
            }
            Some(SymbolTarget::Unresolved(name)) => {
                collect_html_global_refs(db, file, &name, &mut locations);
            }
            None => {}
        }
    } else if file.kind(db) != FileKind::Dts {
        let unit = JsUnit::Standalone(file);
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        if let Some(SymbolTarget::Binding(bid)) = target_at_offset(&hir, &source_map, offset) {
            collect_local_refs(file.path(db), &hir, &source_map, 0, bid, &mut locations);
            let binding = &hir.bindings[bid.0 as usize];
            if binding.exported {
                collect_cross_file_import_refs(db, file, &binding.name, &mut locations);
            }
        }
    }

    locations.sort_by(|a, b| {
        (a.path.as_path(), a.span.start, a.span.end).cmp(&(
            b.path.as_path(),
            b.span.start,
            b.span.end,
        ))
    });
    locations.dedup();
    locations
}

pub fn document_symbols(db: &dyn Db, file: SourceFile) -> Vec<DocumentSymbol> {
    let mut symbols = Vec::new();

    if file.kind(db) == FileKind::Html {
        let structure = html_structure(db, file);
        let html_sm = html_source_map(db, file);
        for script in &structure.scripts {
            if script.in_template
                || !script.is_inline
                || !matches!(script.kind, ScriptKind::Classic | ScriptKind::Module)
            {
                continue;
            }
            let Some(body_span) = html_sm
                .scripts
                .get(script.index as usize)
                .and_then(|s| s.body_span)
            else {
                continue;
            };
            let unit = JsUnit::Embedded {
                host: file,
                script: ScriptId(script.index),
            };
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            collect_unit_symbols(&hir, &source_map, body_span.start, &mut symbols);
        }
    } else if file.kind(db) != FileKind::Dts {
        let unit = JsUnit::Standalone(file);
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);
        collect_unit_symbols(&hir, &source_map, 0, &mut symbols);
    }

    symbols.sort_by(|a, b| {
        (a.span.start, a.span.end, a.name.as_str()).cmp(&(
            b.span.start,
            b.span.end,
            b.name.as_str(),
        ))
    });
    symbols
}

fn span_contains(span: TextSpan, offset: u32) -> bool {
    offset >= span.start && offset <= span.end
}

fn span_len(span: TextSpan) -> u32 {
    span.end.saturating_sub(span.start)
}

fn env_kind_for_file(db: &dyn Db, file: SourceFile) -> EnvKind {
    let is_cjs = file.kind(db) == FileKind::Js
        && file
            .path(db)
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("cjs"));
    if is_cjs {
        EnvKind::NodeCjs
    } else {
        EnvKind::Universal
    }
}

fn binding_kind_label(kind: BindingKind) -> &'static str {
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

fn is_concrete_type(store: &TypeStore, id: TypeId) -> bool {
    !matches!(
        store.get(id),
        Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown | Ty::Never
    )
}

fn find_html_js_script_at(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
) -> Option<(ScriptId, TextSpan)> {
    let structure = html_structure(db, file);
    let html_sm = html_source_map(db, file);
    for script in &structure.scripts {
        if script.in_template
            || !script.is_inline
            || !matches!(script.kind, ScriptKind::Classic | ScriptKind::Module)
        {
            continue;
        }
        if let Some(body_span) = html_sm
            .scripts
            .get(script.index as usize)
            .and_then(|s| s.body_span)
            && span_contains(body_span, offset)
        {
            return Some((ScriptId(script.index), body_span));
        }
    }
    None
}

fn hover_html_attr_or_importmap(db: &dyn Db, file: SourceFile, offset: u32) -> Option<HoverResult> {
    let structure = html_structure(db, file);
    let html_sm = html_source_map(db, file);

    for script in &structure.scripts {
        let Some(spans) = html_sm.scripts.get(script.index as usize) else {
            continue;
        };
        if let (Some(src), Some(src_span)) = (&script.src, spans.src_value_span)
            && span_contains(src_span, offset)
        {
            let contents = match resolve_html_script_src(db, file, src) {
                ResolutionResult::LocalFile(path) => format!("Script: `{}`", path.display()),
                ResolutionResult::ExternalUrl(url) => format!("External script: `{url}`"),
                ResolutionResult::Unresolved => format!("unresolved script `{src}`"),
            };
            return Some(HoverResult {
                contents,
                span: src_span,
            });
        }
        if !script.in_template
            && script.is_inline
            && script.kind == ScriptKind::ImportMap
            && let Some(body_span) = spans.body_span
            && span_contains(body_span, offset)
        {
            let script_id = ScriptId(script.index);
            let data = html_importmap_data(db, file, script_id);
            let map_sm = html_importmap_source_map(db, file, script_id);
            let local = offset.saturating_sub(body_span.start);

            for (idx, (_, raw_val)) in data.imports.iter().enumerate() {
                if let Some(&(key_span, val_span)) = map_sm.import_spans.get(idx) {
                    if span_contains(val_span, local) {
                        return Some(HoverResult {
                            contents: format_importmap_target(db, file, raw_val),
                            span: val_span.offset_by(body_span.start),
                        });
                    }
                    if span_contains(key_span, local) {
                        return Some(HoverResult {
                            contents: format_importmap_target(db, file, raw_val),
                            span: key_span.offset_by(body_span.start),
                        });
                    }
                }
            }

            for (s_idx, (_, entries)) in data.scopes.iter().enumerate() {
                let Some((_, entry_spans)) = map_sm.scope_spans.get(s_idx) else {
                    continue;
                };
                for (e_idx, (_, raw_val)) in entries.iter().enumerate() {
                    if let Some(&(key_span, val_span)) = entry_spans.get(e_idx) {
                        if span_contains(val_span, local) {
                            return Some(HoverResult {
                                contents: format_importmap_target(db, file, raw_val),
                                span: val_span.offset_by(body_span.start),
                            });
                        }
                        if span_contains(key_span, local) {
                            return Some(HoverResult {
                                contents: format_importmap_target(db, file, raw_val),
                                span: key_span.offset_by(body_span.start),
                            });
                        }
                    }
                }
            }
            return None;
        }
    }
    None
}

fn format_importmap_target(db: &dyn Db, html_file: SourceFile, raw_val: &str) -> String {
    match resolve_html_script_src(db, html_file, raw_val) {
        ResolutionResult::LocalFile(path) => format!("Module: `{}`", path.display()),
        ResolutionResult::ExternalUrl(url) => format!("External URL: `{url}`"),
        ResolutionResult::Unresolved => format!("unresolved target `{raw_val}`"),
    }
}

fn format_exported_param_ty(store: &TypeStore, exp: &ExportedTy) -> String {
    match exp {
        ExportedTy::String => "string".to_string(),
        ExportedTy::Number => "number".to_string(),
        ExportedTy::Boolean => "boolean".to_string(),
        ExportedTy::BigInt => "bigint".to_string(),
        ExportedTy::Symbol => "symbol".to_string(),
        ExportedTy::Undefined => "undefined".to_string(),
        ExportedTy::Null => "null".to_string(),
        ExportedTy::RefinedNumber(nd) => nd.display(false),
        ExportedTy::RefinedString(sd) => sd.display(),
        ExportedTy::RefinedBigInt(bd) => bd.display(),
        _ => {
            let mut tmp = store.clone();
            let id = lyze_types::import_ty(&mut tmp, exp);
            tmp.display(id)
        }
    }
}

fn format_fn_sig_param_ty(store: &TypeStore, sig: &FnSig, idx: usize, ty: TypeId) -> String {
    if matches!(store.get(ty), Ty::Dynamic(_))
        && let Some(summary) = &sig.summary
        && let Some(Some(exp)) = summary.inferred_params.get(idx)
    {
        return format_exported_param_ty(store, exp);
    }
    store.display(ty)
}

fn format_fn_display(store: &TypeStore, sig: &FnSig) -> String {
    let mut parts: Vec<String> = sig
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let opt = if p.optional { "?" } else { "" };
            let pty = format_fn_sig_param_ty(store, sig, i, p.ty);
            format!("{}{opt}: {pty}", p.name)
        })
        .collect();
    if let Some(rest) = sig.rest_param {
        parts.push(format!("...rest: {}[]", store.display(rest)));
    }
    format!("({}) => {}", parts.join(", "), store.display(sig.ret))
}

fn fn_domain_throw_names(store: &TypeStore, sig: &FnSig) -> Vec<String> {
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
    sig.throws
        .iter()
        .map(|&t| {
            if let Ty::Object(obj) = store.get(t)
                && let Some(nom) = obj.nominal
            {
                return store.nominal_name(nom).to_string();
            }
            store.display(t)
        })
        .collect()
}

fn fn_reject_names(store: &TypeStore, sig: &FnSig) -> Vec<String> {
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

fn fn_throw_suffix(store: &TypeStore, ty: TypeId) -> Option<String> {
    let Ty::Function(sig) = store.get(ty) else {
        return None;
    };
    let mut lines = Vec::new();
    let throw_names = fn_domain_throw_names(store, sig);
    if !throw_names.is_empty() {
        lines.push(format!("// may throw: {}", throw_names.join(" | ")));
    }
    let reject_names = fn_reject_names(store, sig);
    if !reject_names.is_empty() {
        lines.push(format!("// may reject: {}", reject_names.join(" | ")));
    }
    if lines.is_empty() {
        None
    } else {
        Some(lines.join("\n"))
    }
}

fn display_ty_for_hover(store: &TypeStore, ty: TypeId) -> String {
    if let Ty::Function(sig) = store.get(ty) {
        return format_fn_display(store, sig);
    }
    store.display(ty)
}

fn format_binding_hover(
    store: &TypeStore,
    binding_kind: BindingKind,
    name: &str,
    flow_ty: TypeId,
    life_ty: TypeId,
    throw_override: Option<Option<String>>,
) -> String {
    let kind = binding_kind_label(binding_kind);
    let flow_display = display_ty_for_hover(store, flow_ty);
    let life_display = display_ty_for_hover(store, life_ty);
    let throw_line = throw_override
        .unwrap_or_else(|| {
            fn_throw_suffix(store, flow_ty).or_else(|| fn_throw_suffix(store, life_ty))
        })
        .map(|s| format!("\n{s}"))
        .unwrap_or_default();
    if flow_display == life_display
        || matches!(
            binding_kind,
            BindingKind::Function | BindingKind::Class | BindingKind::Import
        )
    {
        format!("```js\n({kind}) {name}: {flow_display}{throw_line}\n```")
    } else if !flow_display.contains('(')
        && !life_display.contains('(')
        && life_display.matches(" | ").count() <= 1
    {
        format!("```js\n({kind}) {name}: {flow_display} ({life_display}){throw_line}\n```")
    } else {
        format!(
            "```js\n({kind}) {name}: {flow_display}\n// lifecycle: {life_display}{throw_line}\n```"
        )
    }
}

fn call_site_throw_line(
    unit: &InferredUnit,
    callee_expr_idx: usize,
    declared_has_throws: bool,
) -> Option<Option<String>> {
    let call_idx = unit.hir.exprs.iter().position(
        |e| matches!(e, Expr::Call { callee, .. } if callee.0 as usize == callee_expr_idx),
    )?;
    let call_expr_id = lyze_hir::ExprId(call_idx as u32);
    if let Some(rejects) = unit.inference.call_rejects.get(&call_expr_id) {
        return Some(Some(format!("// may reject: {}", rejects.join(" | "))));
    }
    let info = unit.inference.call_throws.get(&call_expr_id)?;
    Some(match info {
        CallThrowInfo::Never if declared_has_throws => Some("// throws: never".to_string()),
        CallThrowInfo::Never => None,
        CallThrowInfo::May(errs) => Some(format!("// may throw: {}", errs.join(" | "))),
        CallThrowInfo::Always(errs) => Some(format!("// always throws: {}", errs.join(" | "))),
    })
}

fn hover_in_unit(
    db: &dyn Db,
    file: SourceFile,
    unit: &InferredUnit,
    offset: u32,
) -> Option<HoverResult> {
    let local = offset.saturating_sub(unit.base_offset);
    let mut best: Option<(u32, HoverResult, Option<BindingId>)> = None;

    for (idx, &span) in unit.source_map.binding_spans.iter().enumerate() {
        if !span_contains(span, local) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _, _)| len < *best_len)
            && let (Some(binding), Some(&life_ty)) = (
                unit.hir.bindings.get(idx),
                unit.inference.binding_types.get(idx),
            )
        {
            let flow_ty = unit
                .inference
                .binding_init_types
                .get(idx)
                .copied()
                .unwrap_or(life_ty);
            let contents = format_binding_hover(
                &unit.inference.store,
                binding.kind,
                &binding.name,
                flow_ty,
                life_ty,
                None,
            );
            best = Some((
                len,
                HoverResult {
                    contents,
                    span: span.offset_by(unit.base_offset),
                },
                Some(BindingId(idx as u32)),
            ));
        }
    }

    let include_dom = stdlib_ide::include_dom_for_env(env_kind_for_file(db, file));

    for (idx, &span) in unit.source_map.reference_spans.iter().enumerate() {
        if !span_contains(span, local) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _, _)| len < *best_len)
            && let Some(ref_data) = unit.hir.references.get(idx)
        {
            if let Some(bid) = ref_data.resolved {
                if let (Some(binding), Some(&life_ty)) = (
                    unit.hir.bindings.get(bid.0 as usize),
                    unit.inference.binding_types.get(bid.0 as usize),
                ) {
                    let expr_idx = unit.hir.exprs.iter().position(
                        |e| matches!(e, Expr::Ident { ref_id } if ref_id.0 as usize == idx),
                    );
                    let flow_ty = expr_idx
                        .and_then(|e_idx| unit.inference.expr_types.get(e_idx).copied())
                        .unwrap_or(life_ty);
                    let declared_has_throws = fn_throw_suffix(&unit.inference.store, flow_ty)
                        .is_some()
                        || fn_throw_suffix(&unit.inference.store, life_ty).is_some();
                    let throw_override = expr_idx
                        .and_then(|e_idx| call_site_throw_line(unit, e_idx, declared_has_throws));
                    let contents = format_binding_hover(
                        &unit.inference.store,
                        binding.kind,
                        &binding.name,
                        flow_ty,
                        life_ty,
                        throw_override,
                    );
                    best = Some((
                        len,
                        HoverResult {
                            contents,
                            span: span.offset_by(unit.base_offset),
                        },
                        Some(bid),
                    ));
                }
            } else {
                let expr_idx =
                    unit.hir.exprs.iter().position(
                        |e| matches!(e, Expr::Ident { ref_id } if ref_id.0 as usize == idx),
                    );
                let ty = expr_idx.and_then(|e_idx| unit.inference.expr_types.get(e_idx).copied());
                let doc = stdlib_ide::global_doc(&ref_data.name, include_dom);
                if doc.is_some()
                    || ty.is_some_and(|t| !matches!(unit.inference.store.get(t), Ty::Unknown))
                {
                    let display = ty
                        .map(|t| display_ty_for_hover(&unit.inference.store, t))
                        .unwrap_or_else(|| "unknown".to_string());
                    let declared_has_throws =
                        ty.is_some_and(|t| fn_throw_suffix(&unit.inference.store, t).is_some());
                    let throw_line = expr_idx
                        .and_then(|e_idx| call_site_throw_line(unit, e_idx, declared_has_throws))
                        .unwrap_or_else(|| {
                            ty.and_then(|t| fn_throw_suffix(&unit.inference.store, t))
                        })
                        .map(|s| format!("\n{s}"))
                        .unwrap_or_default();
                    let mut contents = format!(
                        "```js\n(global) {}: {display}{throw_line}\n```",
                        ref_data.name
                    );
                    if let Some(d) = doc {
                        contents.push_str("\n\n");
                        contents.push_str(d);
                    }
                    best = Some((
                        len,
                        HoverResult {
                            contents,
                            span: span.offset_by(unit.base_offset),
                        },
                        None,
                    ));
                }
            }
        }
    }

    for (idx, &span) in unit.source_map.expr_spans.iter().enumerate() {
        if !span_contains(span, local) {
            continue;
        }
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _, _)| len < *best_len)
            && let Some(&ty) = unit.inference.expr_types.get(idx)
        {
            let display = unit.inference.store.display(ty);
            let throw_line = unit
                .inference
                .call_throws
                .get(&lyze_hir::ExprId(idx as u32))
                .map(|info| match info {
                    CallThrowInfo::Never => "\n// throws: never".to_string(),
                    CallThrowInfo::May(errs) => format!("\n// may throw: {}", errs.join(" | ")),
                    CallThrowInfo::Always(errs) => {
                        format!("\n// always throws: {}", errs.join(" | "))
                    }
                })
                .or_else(|| {
                    if !matches!(unit.hir.exprs.get(idx), Some(Expr::Member { .. })) {
                        return None;
                    }
                    let declared_has_throws = fn_throw_suffix(&unit.inference.store, ty).is_some();
                    call_site_throw_line(unit, idx, declared_has_throws)
                        .flatten()
                        .or_else(|| fn_throw_suffix(&unit.inference.store, ty))
                        .map(|s| format!("\n{s}"))
                })
                .unwrap_or_default();
            let mut contents = format!("```js\n{display}{throw_line}\n```");
            if let Some(Expr::Member { object, prop, .. }) = unit.hir.exprs.get(idx) {
                let receiver_ty = unit
                    .inference
                    .expr_types
                    .get(object.0 as usize)
                    .copied()
                    .unwrap_or(TypeStore::UNKNOWN);
                let receiver_global_name = match unit.hir.exprs.get(object.0 as usize) {
                    Some(Expr::Ident { ref_id }) => unit
                        .hir
                        .references
                        .get(ref_id.0 as usize)
                        .filter(|r| r.resolved.is_none())
                        .map(|r| r.name.as_ref()),
                    _ => None,
                };
                if let Some(doc) = stdlib_ide::member_doc(
                    &unit.inference.store,
                    receiver_ty,
                    prop,
                    receiver_global_name,
                    include_dom,
                ) {
                    contents.push_str("\n\n");
                    contents.push_str(doc);
                }
            }
            best = Some((
                len,
                HoverResult {
                    contents,
                    span: span.offset_by(unit.base_offset),
                },
                None,
            ));
        }
    }

    best.map(|(_, mut res, bid)| {
        if let Some(bid) = bid {
            let jsdoc = lookup_binding_jsdoc(db, file, &unit.hir, bid);
            append_jsdoc(&mut res.contents, jsdoc.as_ref());
        }
        res
    })
}

fn append_jsdoc(contents: &mut String, jsdoc: Option<&JsDocInfo>) {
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

fn format_jsdoc_doc(jsdoc: Option<&JsDocInfo>) -> Option<String> {
    let doc = jsdoc?;
    let mut out = String::new();
    append_jsdoc(&mut out, Some(doc));
    let trimmed = out.trim_start();
    (!trimmed.is_empty()).then(|| trimmed.to_string())
}

fn lookup_binding_jsdoc(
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

struct OpenFrame {
    delim: u8,
    pos: usize,
    commas: u32,
}

fn snap_char_boundary(text: &str, idx: usize) -> usize {
    let mut i = idx.min(text.len());
    while i > 0 && !text.is_char_boundary(i) {
        i -= 1;
    }
    i
}

fn scan_call_context(text: &str, offset: u32) -> Option<(&str, u32)> {
    let bytes = text.as_bytes();
    let end = snap_char_boundary(text, offset as usize);
    let mut stack: Vec<OpenFrame> = Vec::new();
    let mut i = 0usize;

    while i < end {
        let b = bytes[i];
        match b {
            b'\'' | b'"' | b'`' => {
                let quote = b;
                i += 1;
                while i < end {
                    if bytes[i] == b'\\' {
                        i = (i + 2).min(end);
                    } else if bytes[i] == quote {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            b'/' if i + 1 < end && bytes[i + 1] == b'/' => {
                i += 2;
                while i < end && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if i + 1 < end && bytes[i + 1] == b'*' => {
                i += 2;
                while i + 1 < end && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(end);
                continue;
            }
            b'(' | b'[' | b'{' => {
                stack.push(OpenFrame {
                    delim: b,
                    pos: i,
                    commas: 0,
                });
            }
            b')' | b']' | b'}' => {
                let want = match b {
                    b')' => b'(',
                    b']' => b'[',
                    _ => b'{',
                };
                if let Some(idx) = stack.iter().rposition(|f| f.delim == want) {
                    stack.truncate(idx);
                }
            }
            b',' => {
                if let Some(top) = stack.last_mut()
                    && top.delim == b'('
                {
                    top.commas = top.commas.saturating_add(1);
                }
            }
            _ => {}
        }
        i += 1;
    }

    let frame = stack.iter().rev().find(|f| f.delim == b'(')?;
    let mut callee_end = frame.pos;
    while callee_end > 0 && bytes[callee_end - 1].is_ascii_whitespace() {
        callee_end -= 1;
    }
    let mut callee_start = callee_end;
    while callee_start > 0 {
        let ch = bytes[callee_start - 1];
        if is_ident_byte(ch) || ch == b'.' || ch == b'?' {
            callee_start -= 1;
        } else if ch.is_ascii_whitespace() && callee_start > 1 {
            let mut look = callee_start - 1;
            while look > 0 && bytes[look - 1].is_ascii_whitespace() {
                look -= 1;
            }
            if look > 0 && bytes[look - 1] == b'.' {
                callee_start = look;
            } else {
                break;
            }
        } else {
            break;
        }
    }
    let callee = text[callee_start..callee_end]
        .trim_start_matches(['.', '?'])
        .trim();
    if callee.is_empty() {
        return None;
    }
    Some((callee, frame.commas))
}

fn signature_help_in_js(
    db: &dyn Db,
    file: SourceFile,
    raw_text: &str,
    local_offset: u32,
    unit: Option<&InferredUnit>,
    env: EnvKind,
) -> Option<SignatureHelpResult> {
    let (callee_expr, active_parameter) = scan_call_context(raw_text, local_offset)?;
    let parts: Vec<&str> = callee_expr
        .split('.')
        .map(|s| s.trim().trim_end_matches('?'))
        .filter(|s| !s.is_empty())
        .collect();
    if parts.is_empty() {
        return None;
    }

    let mut documentation: Option<String> = None;
    let mut resolved: Option<(TypeStore, TypeId)> = None;
    let mut used_builtin_root = false;

    if let Some(u) = unit
        && let Some(idx) = u
            .hir
            .bindings
            .iter()
            .rposition(|b| b.name.as_ref() == parts[0])
        && let Some(&ty) = u.inference.binding_types.get(idx)
    {
        if parts.len() == 1 {
            documentation = format_jsdoc_doc(
                lookup_binding_jsdoc(db, file, &u.hir, BindingId(idx as u32)).as_ref(),
            );
        }
        resolved = Some((u.inference.store.clone(), ty));
    }

    if resolved.is_none()
        && let Some(repaired) = repair_unclosed_calls(raw_text, local_offset)
    {
        let tmp_db = RootDatabase::new();
        let tmp_file = SourceFile::new(
            &tmp_db,
            PathBuf::from("/__lyze_sighelp__.js"),
            FileKind::Js,
            repaired.into(),
        );
        let tmp_units = lyze_check::infer_file_units(&tmp_db, tmp_file, CheckOptions::default());
        if let Some(u) = tmp_units.first()
            && let Some(idx) = u
                .hir
                .bindings
                .iter()
                .rposition(|b| b.name.as_ref() == parts[0])
            && let Some(&ty) = u.inference.binding_types.get(idx)
        {
            if parts.len() == 1 {
                documentation = format_jsdoc_doc(
                    lookup_binding_jsdoc(&tmp_db, tmp_file, &u.hir, BindingId(idx as u32)).as_ref(),
                );
            }
            resolved = Some((u.inference.store.clone(), ty));
        }
    }

    if resolved.is_none() {
        let mut store = TypeStore::new();
        let globals = builtin_globals(&mut store, env);
        if let Some((_, ty)) = globals.into_iter().find(|(n, _)| n.as_ref() == parts[0]) {
            resolved = Some((store, ty));
            used_builtin_root = true;
        }
    }

    let (mut store, mut current_ty) = resolved?;
    let mut prev_ty = None;

    for part in &parts[1..] {
        prev_ty = Some(current_ty);
        let props = list_properties(&mut store, current_ty);
        let (_, prop_ty) = props.into_iter().find(|(name, _)| name.as_ref() == *part)?;
        current_ty = prop_ty;
    }

    if documentation.is_none() {
        let include_dom = stdlib_ide::include_dom_for_env(env);
        if parts.len() == 1 {
            documentation = stdlib_ide::global_doc(parts[0], include_dom).map(str::to_string);
        } else if let Some(recv_ty) = prev_ty {
            let recv_global = (parts.len() == 2 && used_builtin_root).then_some(parts[0]);
            documentation = stdlib_ide::member_doc(
                &store,
                recv_ty,
                parts[parts.len() - 1],
                recv_global,
                include_dom,
            )
            .map(str::to_string);
        }
    }

    let mut sigs = Vec::new();
    collect_fn_sigs(&store, current_ty, &mut sigs);
    if sigs.is_empty() {
        return None;
    }

    let active_signature = sigs
        .iter()
        .position(|s| s.params.len() > active_parameter as usize || s.rest_param.is_some())
        .unwrap_or(0) as u32;

    let signatures = sigs
        .iter()
        .map(|s| format_fn_sig_info(&store, s, documentation.as_ref()))
        .collect();

    Some(SignatureHelpResult {
        signatures,
        active_signature,
        active_parameter,
    })
}

fn repair_unclosed_calls(raw_text: &str, local_offset: u32) -> Option<String> {
    let bytes = raw_text.as_bytes();
    let end = snap_char_boundary(raw_text, local_offset as usize);
    let mut stack = Vec::new();
    let mut i = 0usize;
    while i < end {
        match bytes[i] {
            b'\'' | b'"' | b'`' => {
                let quote = bytes[i];
                i += 1;
                while i < end {
                    if bytes[i] == b'\\' {
                        i = (i + 2).min(end);
                    } else if bytes[i] == quote {
                        i += 1;
                        break;
                    } else {
                        i += 1;
                    }
                }
                continue;
            }
            b'/' if i + 1 < end && bytes[i + 1] == b'/' => {
                i += 2;
                while i < end && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            b'/' if i + 1 < end && bytes[i + 1] == b'*' => {
                i += 2;
                while i + 1 < end && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(end);
                continue;
            }
            b'(' | b'[' | b'{' => stack.push(bytes[i]),
            b')' | b']' | b'}' => {
                let want = match bytes[i] {
                    b')' => b'(',
                    b']' => b'[',
                    _ => b'{',
                };
                if let Some(idx) = stack.iter().rposition(|&d| d == want) {
                    stack.truncate(idx);
                }
            }
            _ => {}
        }
        i += 1;
    }
    if stack.is_empty() {
        return None;
    }
    let mut repaired = String::with_capacity(end + stack.len() + 1);
    repaired.push_str(&raw_text[..end]);
    for &d in stack.iter().rev() {
        repaired.push(match d {
            b'(' => ')',
            b'[' => ']',
            _ => '}',
        });
    }
    Some(repaired)
}

fn collect_fn_sigs(store: &TypeStore, ty: TypeId, out: &mut Vec<FnSig>) {
    match store.get(ty) {
        Ty::Function(sig) => out.push(sig.clone()),
        Ty::Overloaded(sigs) => out.extend(sigs.iter().cloned()),
        Ty::Object(obj) => {
            if let Some(ctor) = &obj.ctor_sig {
                out.push((**ctor).clone());
            }
        }
        Ty::Union(members) => {
            for &m in members {
                collect_fn_sigs(store, m, out);
            }
        }
        _ => {}
    }
}

fn format_fn_sig_info(
    store: &TypeStore,
    sig: &FnSig,
    documentation: Option<&String>,
) -> SignatureInfo {
    let mut params = Vec::with_capacity(sig.params.len() + usize::from(sig.rest_param.is_some()));
    let mut param_labels = Vec::with_capacity(params.capacity());
    for (i, p) in sig.params.iter().enumerate() {
        let opt = if p.optional { "?" } else { "" };
        let pty = format_fn_sig_param_ty(store, sig, i, p.ty);
        let label = format!("{}{opt}: {pty}", p.name);
        param_labels.push(label.clone());
        params.push(ParamInfo { label });
    }
    if let Some(rest) = sig.rest_param {
        let label = format!("...args: {}[]", store.display(rest));
        param_labels.push(label.clone());
        params.push(ParamInfo { label });
    }
    let ret = store.display(sig.ret);
    let label = format!("({}) => {ret}", param_labels.join(", "));
    let throw_names = fn_domain_throw_names(store, sig);
    let reject_names = fn_reject_names(store, sig);
    let mut effect_lines = Vec::new();
    if !throw_names.is_empty() {
        effect_lines.push(format!("may throw: {}", throw_names.join(" | ")));
    }
    if !reject_names.is_empty() {
        effect_lines.push(format!("may reject: {}", reject_names.join(" | ")));
    }
    let throw_doc = (!effect_lines.is_empty()).then(|| effect_lines.join("\n"));
    let doc = match (documentation.cloned(), throw_doc) {
        (Some(d), Some(t)) => Some(format!("{d}\n\n{t}")),
        (Some(d), None) => Some(d),
        (None, Some(t)) => Some(t),
        (None, None) => None,
    };
    SignatureInfo {
        label,
        documentation: doc,
        params,
    }
}

fn goto_def_html_attr_or_importmap(db: &dyn Db, file: SourceFile, offset: u32) -> Option<Location> {
    let structure = html_structure(db, file);
    let html_sm = html_source_map(db, file);

    for script in &structure.scripts {
        let Some(spans) = html_sm.scripts.get(script.index as usize) else {
            continue;
        };
        if let (Some(src), Some(src_span)) = (&script.src, spans.src_value_span)
            && span_contains(src_span, offset)
        {
            return match resolve_html_script_src(db, file, src) {
                ResolutionResult::LocalFile(path) => Some(Location {
                    path,
                    span: TextSpan::new(0, 0),
                }),
                _ => None,
            };
        }
        if !script.in_template
            && script.is_inline
            && script.kind == ScriptKind::ImportMap
            && let Some(body_span) = spans.body_span
            && span_contains(body_span, offset)
        {
            let script_id = ScriptId(script.index);
            let data = html_importmap_data(db, file, script_id);
            let map_sm = html_importmap_source_map(db, file, script_id);
            let local = offset.saturating_sub(body_span.start);

            for (idx, (_, raw_val)) in data.imports.iter().enumerate() {
                if let Some(&(_, val_span)) = map_sm.import_spans.get(idx)
                    && span_contains(val_span, local)
                {
                    return match resolve_html_script_src(db, file, raw_val) {
                        ResolutionResult::LocalFile(path) => Some(Location {
                            path,
                            span: TextSpan::new(0, 0),
                        }),
                        _ => None,
                    };
                }
            }
            for (s_idx, (_, entries)) in data.scopes.iter().enumerate() {
                let Some((_, entry_spans)) = map_sm.scope_spans.get(s_idx) else {
                    continue;
                };
                for (e_idx, (_, raw_val)) in entries.iter().enumerate() {
                    if let Some(&(_, val_span)) = entry_spans.get(e_idx)
                        && span_contains(val_span, local)
                    {
                        return match resolve_html_script_src(db, file, raw_val) {
                            ResolutionResult::LocalFile(path) => Some(Location {
                                path,
                                span: TextSpan::new(0, 0),
                            }),
                            _ => None,
                        };
                    }
                }
            }
            return None;
        }
    }
    None
}

fn goto_def_in_unit(
    db: &dyn Db,
    file: SourceFile,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    offset: u32,
) -> Option<Location> {
    let local = offset.saturating_sub(base_offset);
    let html_host = (file.kind(db) == FileKind::Html).then_some(file);

    let include_dom = stdlib_ide::include_dom_for_env(env_kind_for_file(db, file));

    if let Some(target) = target_at_offset(hir, source_map, local) {
        match target {
            SymbolTarget::Binding(bid) => {
                let binding = &hir.bindings[bid.0 as usize];
                if binding.kind == BindingKind::Import {
                    return resolve_import_binding_def(db, file, hir, bid, html_host);
                }
                let span = source_map
                    .binding_spans
                    .get(bid.0 as usize)
                    .copied()?
                    .offset_by(base_offset);
                return Some(Location {
                    path: file.path(db).to_path_buf(),
                    span,
                });
            }
            SymbolTarget::Unresolved(name) => {
                if file.kind(db) == FileKind::Html
                    && let Some(loc) = find_html_global_decl(db, file, &name)
                {
                    return Some(loc);
                }
                return stdlib_ide::global_def(&name, include_dom);
            }
        }
    }

    let mut best_member: Option<(u32, usize)> = None;
    for (idx, expr) in hir.exprs.iter().enumerate() {
        if matches!(expr, Expr::Member { .. })
            && let Some(&span) = source_map.expr_spans.get(idx)
            && span_contains(span, local)
        {
            let len = span_len(span);
            if best_member.is_none_or(|(best_len, _)| len < best_len) {
                best_member = Some((len, idx));
            }
        }
    }
    if let Some((_, member_idx)) = best_member
        && let Some(Expr::Member { object, prop, .. }) = hir.exprs.get(member_idx)
    {
        let units = lyze_check::infer_file_units(db, file, CheckOptions::default());
        if let Some(unit) = units.iter().find(|u| u.base_offset == base_offset) {
            let receiver_ty = unit
                .inference
                .expr_types
                .get(object.0 as usize)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let receiver_global_name = match unit.hir.exprs.get(object.0 as usize) {
                Some(Expr::Ident { ref_id }) => unit
                    .hir
                    .references
                    .get(ref_id.0 as usize)
                    .filter(|r| r.resolved.is_none())
                    .map(|r| r.name.as_ref()),
                _ => None,
            };
            if let Some(loc) = stdlib_ide::member_def(
                &unit.inference.store,
                receiver_ty,
                prop,
                receiver_global_name,
                include_dom,
            ) {
                return Some(loc);
            }
        }
    }

    for &stmt_id in &hir.root_stmts {
        if let Stmt::ImportDecl { source, .. } = &hir.stmts[stmt_id.0 as usize]
            && let Some(&span) = source_map.stmt_spans.get(stmt_id.0 as usize)
            && span_contains(span, local)
            && let ResolutionResult::LocalFile(path) =
                resolve_specifier(db, file, source, ResolveMode::Esm, html_host)
        {
            return Some(Location {
                path,
                span: TextSpan::new(0, 0),
            });
        }
    }

    None
}

fn resolve_import_binding_def(
    db: &dyn Db,
    from_file: SourceFile,
    hir: &HirUnit,
    binding_id: BindingId,
    html_host: Option<SourceFile>,
) -> Option<Location> {
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let Some(spec) = specifiers.iter().find(|s| s.local == binding_id) else {
            continue;
        };
        let ResolutionResult::LocalFile(path) =
            resolve_specifier(db, from_file, source, ResolveMode::Esm, html_host)
        else {
            return None;
        };
        if let Some(target) = db.file_for_path(&path) {
            let mut visited = HashSet::new();
            visited.insert(lyze_db::normalize_path(from_file.path(db)));
            if let Some(loc) = find_exported_binding_loc(db, target, &spec.imported, &mut visited) {
                return Some(loc);
            }
        }
        return Some(Location {
            path,
            span: TextSpan::new(0, 0),
        });
    }
    None
}

fn find_exported_binding_loc(
    db: &dyn Db,
    file: SourceFile,
    export_name: &str,
    visited: &mut HashSet<PathBuf>,
) -> Option<Location> {
    let norm = lyze_db::normalize_path(file.path(db));
    if !visited.insert(norm) {
        return None;
    }

    let unit = JsUnit::Standalone(file);
    let hir = unit_hir(db, unit);
    let source_map = unit_source_map(db, unit);

    if let Some(decl) = hir
        .top_level_decls
        .iter()
        .find(|d| d.name.as_ref() == export_name)
        && let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize)
    {
        return Some(Location {
            path: file.path(db).to_path_buf(),
            span,
        });
    }

    for &stmt_id in &hir.root_stmts {
        match &hir.stmts[stmt_id.0 as usize] {
            Stmt::ExportNamed {
                source: None,
                specifiers,
                ..
            } => {
                for (_, exported, local_bid) in specifiers {
                    if exported.as_ref() == export_name
                        && let Some(bid) = local_bid
                        && let Some(&span) = source_map.binding_spans.get(bid.0 as usize)
                    {
                        return Some(Location {
                            path: file.path(db).to_path_buf(),
                            span,
                        });
                    }
                }
            }
            Stmt::ExportNamed {
                source: Some(src),
                specifiers,
                ..
            } => {
                for (local_name, exported, _) in specifiers {
                    if exported.as_ref() == export_name
                        && let ResolutionResult::LocalFile(target_path) =
                            resolve_specifier(db, file, src, ResolveMode::Esm, None)
                        && let Some(target_file) = db.file_for_path(&target_path)
                        && let Some(loc) =
                            find_exported_binding_loc(db, target_file, local_name, visited)
                    {
                        return Some(loc);
                    }
                }
            }
            Stmt::ExportAll {
                source: src,
                exported: None,
            } if export_name != "default" => {
                if let ResolutionResult::LocalFile(target_path) =
                    resolve_specifier(db, file, src, ResolveMode::Esm, None)
                    && let Some(target_file) = db.file_for_path(&target_path)
                    && let Some(loc) =
                        find_exported_binding_loc(db, target_file, export_name, visited)
                {
                    return Some(loc);
                }
            }
            Stmt::ExportDefault { .. } if export_name == "default" => {
                if let Some(&span) = source_map.stmt_spans.get(stmt_id.0 as usize) {
                    return Some(Location {
                        path: file.path(db).to_path_buf(),
                        span,
                    });
                }
            }
            _ => {}
        }
    }

    None
}

fn find_html_global_decl(db: &dyn Db, html_file: SourceFile, name: &str) -> Option<Location> {
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);

    for script in &structure.scripts {
        if script.in_template || script.kind != ScriptKind::Classic {
            continue;
        }
        if script.is_inline {
            let Some(body_span) = html_sm
                .scripts
                .get(script.index as usize)
                .and_then(|s| s.body_span)
            else {
                continue;
            };
            let unit = JsUnit::Embedded {
                host: html_file,
                script: ScriptId(script.index),
            };
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            if let Some(decl) = hir.top_level_decls.iter().find(|d| d.name.as_ref() == name)
                && let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize)
            {
                return Some(Location {
                    path: html_file.path(db).to_path_buf(),
                    span: span.offset_by(body_span.start),
                });
            }
        } else if let Some(src) = &script.src
            && let ResolutionResult::LocalFile(path) = resolve_html_script_src(db, html_file, src)
            && let Some(ext_file) = db.file_for_path(&path)
        {
            let unit = JsUnit::Standalone(ext_file);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            if let Some(decl) = hir.top_level_decls.iter().find(|d| d.name.as_ref() == name)
                && let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize)
            {
                return Some(Location { path, span });
            }
        }
    }

    None
}

enum SymbolTarget {
    Binding(BindingId),
    Unresolved(Box<str>),
}

fn target_at_offset(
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

fn collect_pattern_bindings(pattern: &Pattern, out: &mut Vec<BindingId>) {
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

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'$'
}

enum CompletionReceiver<'a> {
    Chain(Vec<(&'a str, bool)>),
    Call {
        close_paren: usize,
        optional: bool,
        trailing: Vec<(&'a str, bool)>,
    },
}

fn find_matching_open_paren(bytes: &[u8], close_paren: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut i = close_paren;
    loop {
        let b = bytes[i];
        match b {
            b'\'' | b'"' | b'`' => {
                let quote = b;
                if i == 0 {
                    return None;
                }
                i -= 1;
                loop {
                    if bytes[i] == quote {
                        let mut slashes = 0usize;
                        let mut k = i;
                        while k > 0 && bytes[k - 1] == b'\\' {
                            slashes += 1;
                            k -= 1;
                        }
                        if slashes.is_multiple_of(2) {
                            break;
                        }
                    }
                    if i == 0 {
                        return None;
                    }
                    i -= 1;
                }
            }
            b')' => depth += 1,
            b'(' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        if i == 0 {
            return None;
        }
        i -= 1;
    }
}

fn scan_completion_context(text: &str, offset: u32) -> (&str, Option<CompletionReceiver<'_>>) {
    let bytes = text.as_bytes();
    let end = snap_char_boundary(text, offset as usize);

    let mut prefix_start = end;
    while prefix_start > 0 && is_ident_byte(bytes[prefix_start - 1]) {
        prefix_start -= 1;
    }
    let prefix = &text[prefix_start..end];

    let mut dot_pos = prefix_start;
    while dot_pos > 0 && bytes[dot_pos - 1].is_ascii_whitespace() {
        dot_pos -= 1;
    }

    if dot_pos == 0 || bytes[dot_pos - 1] != b'.' {
        return (prefix, None);
    }

    let mut trailing: Vec<(&str, bool)> = Vec::new();
    let mut cur_dot = dot_pos;

    loop {
        let mut recv_end = cur_dot - 1;
        let optional = recv_end > 0 && bytes[recv_end - 1] == b'?';
        if optional {
            recv_end -= 1;
        }
        while recv_end > 0 && bytes[recv_end - 1].is_ascii_whitespace() {
            recv_end -= 1;
        }
        if recv_end == 0 {
            break;
        }
        if bytes[recv_end - 1] == b')' {
            let close_paren = recv_end - 1;
            if find_matching_open_paren(bytes, close_paren).is_some() {
                trailing.reverse();
                return (
                    prefix,
                    Some(CompletionReceiver::Call {
                        close_paren,
                        optional,
                        trailing,
                    }),
                );
            }
            break;
        }
        let mut recv_start = recv_end;
        while recv_start > 0 && is_ident_byte(bytes[recv_start - 1]) {
            recv_start -= 1;
        }
        if recv_start == recv_end {
            break;
        }
        trailing.push((&text[recv_start..recv_end], optional));

        let mut prev_dot = recv_start;
        while prev_dot > 0 && bytes[prev_dot - 1].is_ascii_whitespace() {
            prev_dot -= 1;
        }
        if prev_dot > 0 && bytes[prev_dot - 1] == b'.' {
            cur_dot = prev_dot;
            continue;
        }
        trailing.reverse();
        return (prefix, Some(CompletionReceiver::Chain(trailing)));
    }

    if !trailing.is_empty() {
        trailing.reverse();
        return (prefix, Some(CompletionReceiver::Chain(trailing)));
    }

    (prefix, None)
}

fn repair_trailing_dot(raw_text: &str, local_offset: u32) -> Option<String> {
    let bytes = raw_text.as_bytes();
    let end = snap_char_boundary(raw_text, local_offset as usize);
    let mut prefix_start = end;
    while prefix_start > 0 && is_ident_byte(bytes[prefix_start - 1]) {
        prefix_start -= 1;
    }
    if prefix_start == end {
        let mut dot_pos = prefix_start;
        while dot_pos > 0 && bytes[dot_pos - 1].is_ascii_whitespace() {
            dot_pos -= 1;
        }
        if dot_pos > 0 && bytes[dot_pos - 1] == b'.' {
            let mut repaired = String::with_capacity(raw_text.len() + 8);
            repaired.push_str(&raw_text[..dot_pos]);
            repaired.push_str("__lyze_c");
            repaired.push_str(&raw_text[dot_pos..]);
            return Some(repaired);
        }
    }
    None
}

fn strip_nullish(store: &mut TypeStore, ty: TypeId) -> TypeId {
    match store.get(ty) {
        Ty::Union(members) => {
            let filtered: Vec<TypeId> = members
                .iter()
                .copied()
                .filter(|&m| !matches!(store.get(m), Ty::Null | Ty::Undefined))
                .collect();
            if filtered.is_empty() {
                TypeStore::NEVER
            } else if filtered.len() == 1 {
                filtered[0]
            } else if filtered.len() == members.len() {
                ty
            } else {
                store.union(filtered)
            }
        }
        _ => ty,
    }
}

fn class_instance_type(store: &TypeStore, ctor_ty: TypeId) -> Option<TypeId> {
    match store.get(ctor_ty) {
        Ty::Function(sig) => Some(sig.ret),
        Ty::Object(obj) => obj.ctor_sig.as_ref().map(|sig| sig.ret),
        _ => None,
    }
}

fn find_enclosing_class_instance_type(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    store: &TypeStore,
    binding_types: &[TypeId],
    expr_types: &[TypeId],
    offset: u32,
) -> Option<TypeId> {
    let mut best: Option<(u32, TypeId)> = None;

    for (idx, stmt) in hir.stmts.iter().enumerate() {
        let Stmt::ClassDecl(cls) = stmt else {
            continue;
        };
        let Some(&span) = source_map.stmt_spans.get(idx) else {
            continue;
        };
        if !span_contains(span, offset) {
            continue;
        }
        let Some(bid) = cls.name else {
            continue;
        };
        let Some(&ctor_ty) = binding_types.get(bid.0 as usize) else {
            continue;
        };
        let Some(inst_ty) = class_instance_type(store, ctor_ty) else {
            continue;
        };
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _)| len < *best_len) {
            best = Some((len, inst_ty));
        }
    }

    for (idx, expr) in hir.exprs.iter().enumerate() {
        let lyze_hir::Expr::Class(cls) = expr else {
            continue;
        };
        let Some(&span) = source_map.expr_spans.get(idx) else {
            continue;
        };
        if !span_contains(span, offset) {
            continue;
        }
        let inst_ty = expr_types
            .get(idx)
            .copied()
            .and_then(|ty| class_instance_type(store, ty))
            .or_else(|| {
                cls.name
                    .and_then(|bid| binding_types.get(bid.0 as usize).copied())
                    .and_then(|ty| class_instance_type(store, ty))
            });
        let Some(inst_ty) = inst_ty else {
            continue;
        };
        let len = span_len(span);
        if best.as_ref().is_none_or(|(best_len, _)| len < *best_len) {
            best = Some((len, inst_ty));
        }
    }

    best.map(|(_, ty)| ty)
}

fn find_call_expr_type(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    expr_types: &[TypeId],
    close_paren: usize,
) -> Option<TypeId> {
    let target_end = (close_paren + 1) as u32;
    for (idx, expr) in hir.exprs.iter().enumerate() {
        if !matches!(expr, lyze_hir::Expr::Call { .. }) {
            continue;
        }
        if let Some(&span) = source_map.expr_spans.get(idx)
            && span.end == target_end
            && let Some(&ty) = expr_types.get(idx)
        {
            return Some(ty);
        }
    }
    for (idx, &span) in source_map.expr_spans.iter().enumerate() {
        if span.end == target_end
            && let Some(&ty) = expr_types.get(idx)
        {
            return Some(ty);
        }
    }
    None
}

fn blank_line_containing(text: &mut [u8], pos: usize) -> bool {
    if text.is_empty() {
        return false;
    }
    let idx = pos.min(text.len() - 1);
    let mut start = idx;
    while start > 0 && text[start - 1] != b'\n' {
        start -= 1;
    }
    let mut end = idx;
    while end < text.len() && text[end] != b'\n' {
        end += 1;
    }
    let mut changed = false;
    for b in &mut text[start..end] {
        if *b != b' ' && *b != b'\r' {
            *b = b' ';
            changed = true;
        }
    }
    changed
}

fn infer_repaired_completion_unit(
    raw_text: &str,
    local_offset: u32,
    env: EnvKind,
) -> Option<(
    std::sync::Arc<HirUnit>,
    std::sync::Arc<HirSourceMap>,
    lyze_types::UnitInferenceResult,
)> {
    let mut candidate =
        repair_trailing_dot(raw_text, local_offset).unwrap_or_else(|| raw_text.to_string());
    let cursor_line_start = raw_text
        .as_bytes()
        .get(..snap_char_boundary(raw_text, local_offset as usize))
        .and_then(|prefix| prefix.iter().rposition(|&b| b == b'\n').map(|i| i + 1))
        .unwrap_or(0);

    let mut best_result = None;
    for _ in 0..4 {
        let tmp_db = RootDatabase::new();
        let tmp_file = SourceFile::new(
            &tmp_db,
            PathBuf::from("/__lyze_completion__.js"),
            FileKind::Js,
            candidate.as_str().into(),
        );
        let tmp_unit = JsUnit::Standalone(tmp_file);
        let hir = unit_hir(&tmp_db, tmp_unit);
        let source_map = unit_source_map(&tmp_db, tmp_unit);
        let inference = infer_unit(
            &hir,
            &InferOptions {
                env,
                ..InferOptions::default()
            },
        );
        let has_errors = hir.has_syntax_errors;
        best_result = Some((hir, source_map, inference));
        if !has_errors {
            break;
        }
        let diags = lyze_hir::unit_syntax_diagnostics(&tmp_db, tmp_unit);
        let mut bytes = candidate.into_bytes();
        let mut changed = false;
        for diag in diags.iter() {
            let pos = diag.span.start as usize;
            if pos < cursor_line_start {
                changed |= blank_line_containing(&mut bytes, pos);
            }
        }
        candidate = String::from_utf8(bytes).ok()?;
        if !changed {
            break;
        }
    }

    best_result
}

fn resolve_chain_root(
    root_name: &str,
    local_offset: u32,
    unit: Option<&InferredUnit>,
    repaired: Option<&(
        std::sync::Arc<HirUnit>,
        std::sync::Arc<HirSourceMap>,
        lyze_types::UnitInferenceResult,
    )>,
    env: EnvKind,
) -> Option<(TypeStore, TypeId)> {
    if root_name == "this" {
        if let Some(u) = unit
            && let Some(ty) = find_enclosing_class_instance_type(
                &u.hir,
                &u.source_map,
                &u.inference.store,
                &u.inference.binding_types,
                &u.inference.expr_types,
                local_offset,
            )
        {
            return Some((u.inference.store.clone(), ty));
        }
        if let Some((hir, sm, inf)) = repaired
            && let Some(ty) = find_enclosing_class_instance_type(
                hir,
                sm,
                &inf.store,
                &inf.binding_types,
                &inf.expr_types,
                local_offset,
            )
        {
            return Some((inf.store.clone(), ty));
        }
        return None;
    }

    if let Some(u) = unit
        && let Some(idx) = u
            .hir
            .bindings
            .iter()
            .rposition(|b| b.name.as_ref() == root_name)
        && let Some(&ty) = u.inference.binding_types.get(idx)
        && !matches!(u.inference.store.get(ty), Ty::Error | Ty::Never)
    {
        return Some((u.inference.store.clone(), ty));
    }

    if let Some((hir, _, inf)) = repaired
        && let Some(idx) = hir
            .bindings
            .iter()
            .rposition(|b| b.name.as_ref() == root_name)
        && let Some(&ty) = inf.binding_types.get(idx)
        && !matches!(inf.store.get(ty), Ty::Error | Ty::Never)
    {
        return Some((inf.store.clone(), ty));
    }

    let mut store = TypeStore::new();
    let globals = builtin_globals(&mut store, env);
    globals
        .into_iter()
        .find(|(n, _)| n.as_ref() == root_name)
        .map(|(_, ty)| (store, ty))
}

fn walk_property_chain(
    store: &mut TypeStore,
    mut current_ty: TypeId,
    segments: &[(&str, bool)],
    strip_last: bool,
) -> Option<TypeId> {
    for &(prop_name, optional) in segments {
        if optional {
            current_ty = strip_nullish(store, current_ty);
        }
        let props = list_properties(store, current_ty);
        let (_, prop_ty) = props.into_iter().find(|(n, _)| n.as_ref() == prop_name)?;
        current_ty = prop_ty;
    }
    if strip_last {
        current_ty = strip_nullish(store, current_ty);
    }
    Some(current_ty)
}

fn complete_in_js(
    raw_text: &str,
    local_offset: u32,
    unit: Option<&InferredUnit>,
    env: EnvKind,
    extra_globals: &[(Box<str>, Option<String>)],
) -> Vec<CompletionItem> {
    let (prefix, receiver) = scan_completion_context(raw_text, local_offset);
    let prefix_lower = prefix.to_ascii_lowercase();
    let mut items = Vec::new();
    let mut seen = HashSet::new();

    let include_dom = stdlib_ide::include_dom_for_env(env);
    if let Some(recv) = receiver {
        let receiver_global_name = match &recv {
            CompletionReceiver::Chain(segments) if segments.len() == 1 => Some(segments[0].0),
            _ => None,
        };
        let repaired = infer_repaired_completion_unit(raw_text, local_offset, env);
        let resolved: Option<(TypeStore, TypeId)> = match recv {
            CompletionReceiver::Chain(segments) => {
                let (root_name, root_opt) = segments[0];
                resolve_chain_root(root_name, local_offset, unit, repaired.as_ref(), env).and_then(
                    |(mut store, mut root_ty)| {
                        if root_opt {
                            root_ty = strip_nullish(&mut store, root_ty);
                        }
                        let mut prev_opt = root_opt;
                        for &(seg_name, seg_opt) in &segments[1..] {
                            if prev_opt {
                                root_ty = strip_nullish(&mut store, root_ty);
                            }
                            let props = list_properties(&mut store, root_ty);
                            let (_, prop_ty) =
                                props.into_iter().find(|(n, _)| n.as_ref() == seg_name)?;
                            root_ty = prop_ty;
                            prev_opt = seg_opt;
                        }
                        if prev_opt {
                            root_ty = strip_nullish(&mut store, root_ty);
                        }
                        Some((store, root_ty))
                    },
                )
            }
            CompletionReceiver::Call {
                close_paren,
                optional,
                trailing,
            } => {
                let base = unit
                    .and_then(|u| {
                        find_call_expr_type(
                            &u.hir,
                            &u.source_map,
                            &u.inference.expr_types,
                            close_paren,
                        )
                        .map(|ty| (u.inference.store.clone(), ty))
                    })
                    .or_else(|| {
                        repaired.as_ref().and_then(|(hir, sm, inf)| {
                            find_call_expr_type(hir, sm, &inf.expr_types, close_paren)
                                .map(|ty| (inf.store.clone(), ty))
                        })
                    });
                base.and_then(|(mut store, mut ty)| {
                    if optional {
                        ty = strip_nullish(&mut store, ty);
                    }
                    let final_ty = walk_property_chain(&mut store, ty, &trailing, false)?;
                    Some((store, final_ty))
                })
            }
        };

        if let Some((mut store, recv_ty)) = resolved {
            for (name, prop_ty) in list_properties(&mut store, recv_ty) {
                if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
                    continue;
                }
                if !seen.insert(name.to_string()) {
                    continue;
                }
                let kind = match store.get(prop_ty) {
                    Ty::Function(_) | Ty::Overloaded(_) => CompletionKind::Method,
                    _ => CompletionKind::Property,
                };
                let documentation = stdlib_ide::member_doc(
                    &store,
                    recv_ty,
                    &name,
                    receiver_global_name,
                    include_dom,
                )
                .map(str::to_string);
                items.push(CompletionItem {
                    label: name.to_string(),
                    detail: Some(store.display(prop_ty)),
                    kind,
                    documentation,
                });
            }
        }

        items.sort_by(|a, b| a.label.cmp(&b.label));
        return items;
    }

    if let Some(u) = unit {
        for (idx, binding) in u.hir.bindings.iter().enumerate() {
            if !binding.name.to_ascii_lowercase().starts_with(&prefix_lower) {
                continue;
            }
            if !seen.insert(binding.name.to_string()) {
                continue;
            }
            let detail = u
                .inference
                .binding_types
                .get(idx)
                .map(|&ty| u.inference.store.display(ty));
            let kind = match binding.kind {
                BindingKind::Function => CompletionKind::Function,
                BindingKind::Class => CompletionKind::Class,
                _ => CompletionKind::Variable,
            };
            items.push(CompletionItem {
                label: binding.name.to_string(),
                detail,
                kind,
                documentation: None,
            });
        }
    }

    for (name, detail) in extra_globals {
        if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
            continue;
        }
        if !seen.insert(name.to_string()) {
            continue;
        }
        items.push(CompletionItem {
            label: name.to_string(),
            detail: detail.clone(),
            kind: CompletionKind::Variable,
            documentation: None,
        });
    }

    let mut store = TypeStore::new();
    for (name, ty) in builtin_globals(&mut store, env) {
        if !name.to_ascii_lowercase().starts_with(&prefix_lower) {
            continue;
        }
        if !seen.insert(name.to_string()) {
            continue;
        }
        let kind = match store.get(ty) {
            Ty::Function(_) | Ty::Overloaded(_) => CompletionKind::Function,
            _ => CompletionKind::Variable,
        };
        let documentation = stdlib_ide::global_doc(&name, include_dom).map(str::to_string);
        items.push(CompletionItem {
            label: name.to_string(),
            detail: Some(store.display(ty)),
            kind,
            documentation,
        });
    }

    items.sort_by(|a, b| a.label.cmp(&b.label));
    items
}

fn collect_html_classic_globals(
    db: &dyn Db,
    html_file: SourceFile,
    current_script: ScriptId,
) -> Vec<(Box<str>, Option<String>)> {
    let mut globals = Vec::new();
    let structure = html_structure(db, html_file);

    for script in &structure.scripts {
        if script.in_template || script.kind != ScriptKind::Classic {
            continue;
        }
        if script.index == current_script.0 {
            continue;
        }
        if script.is_inline {
            let hir = unit_hir(
                db,
                JsUnit::Embedded {
                    host: html_file,
                    script: ScriptId(script.index),
                },
            );
            for decl in &hir.top_level_decls {
                globals.push((decl.name.clone(), None));
            }
        } else if let Some(src) = &script.src
            && let ResolutionResult::LocalFile(path) = resolve_html_script_src(db, html_file, src)
            && let Some(ext) = db.file_for_path(&path)
        {
            let hir = unit_hir(db, JsUnit::Standalone(ext));
            for decl in &hir.top_level_decls {
                globals.push((decl.name.clone(), None));
            }
        }
    }

    globals
}

fn complete_html_script_src(
    db: &dyn Db,
    html_file: SourceFile,
    offset: u32,
) -> Option<Vec<CompletionItem>> {
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);
    let html_text = html_file.text(db);

    let mut matched_span = None;
    for script in &structure.scripts {
        if let Some(spans) = html_sm.scripts.get(script.index as usize)
            && let Some(src_span) = spans.src_value_span
            && span_contains(src_span, offset)
        {
            matched_span = Some(src_span);
            break;
        }
    }
    let src_span = matched_span?;
    let prefix_end = snap_char_boundary(html_text, (offset as usize).min(src_span.end as usize));
    let prefix_start = snap_char_boundary(html_text, (src_span.start as usize).min(prefix_end));
    let prefix = html_text.get(prefix_start..prefix_end).unwrap_or("");

    let base_dir = html_file.path(db).parent().unwrap_or_else(|| Path::new(""));
    let mut items = Vec::new();
    for candidate in db.all_files() {
        let path = candidate.path(db);
        let is_js = path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|e| matches!(e, "js" | "mjs" | "cjs"));
        if !is_js {
            continue;
        }
        let rel = relative_path(base_dir, path);
        let label = if rel.starts_with('.') || rel.starts_with('/') {
            rel
        } else {
            format!("./{rel}")
        };
        if !label.starts_with(prefix) && !rel_without_dot(&label).starts_with(prefix) {
            continue;
        }
        items.push(CompletionItem {
            label,
            detail: None,
            kind: CompletionKind::File,
            documentation: None,
        });
    }

    items.sort_by(|a, b| a.label.cmp(&b.label));
    items.dedup_by(|a, b| a.label == b.label);
    Some(items)
}

fn rel_without_dot(s: &str) -> &str {
    s.strip_prefix("./").unwrap_or(s)
}

fn relative_path(base: &Path, target: &Path) -> String {
    let base_comps: Vec<Component<'_>> = base.components().collect();
    let target_comps: Vec<Component<'_>> = target.components().collect();
    let mut common = 0usize;
    while common < base_comps.len()
        && common < target_comps.len()
        && base_comps[common] == target_comps[common]
    {
        common += 1;
    }
    let mut out = PathBuf::new();
    for _ in common..base_comps.len() {
        out.push("..");
    }
    for comp in &target_comps[common..] {
        out.push(comp.as_os_str());
    }
    out.to_string_lossy().replace('\\', "/")
}

fn collect_local_refs(
    path: &Path,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    binding_id: BindingId,
    out: &mut Vec<Location>,
) {
    if let Some(&span) = source_map.binding_spans.get(binding_id.0 as usize) {
        out.push(Location {
            path: path.to_path_buf(),
            span: span.offset_by(base_offset),
        });
    }
    for (idx, ref_data) in hir.references.iter().enumerate() {
        if ref_data.resolved == Some(binding_id)
            && let Some(&span) = source_map.reference_spans.get(idx)
        {
            out.push(Location {
                path: path.to_path_buf(),
                span: span.offset_by(base_offset),
            });
        }
    }
}

fn collect_html_global_refs(
    db: &dyn Db,
    html_file: SourceFile,
    name: &str,
    out: &mut Vec<Location>,
) {
    let structure = html_structure(db, html_file);
    let html_sm = html_source_map(db, html_file);

    for script in &structure.scripts {
        if script.in_template
            || !script.is_inline
            || !matches!(script.kind, ScriptKind::Classic | ScriptKind::Module)
        {
            continue;
        }
        let Some(body_span) = html_sm
            .scripts
            .get(script.index as usize)
            .and_then(|s| s.body_span)
        else {
            continue;
        };
        let unit = JsUnit::Embedded {
            host: html_file,
            script: ScriptId(script.index),
        };
        let hir = unit_hir(db, unit);
        let source_map = unit_source_map(db, unit);

        if script.kind == ScriptKind::Classic
            && let Some(decl) = hir.top_level_decls.iter().find(|d| d.name.as_ref() == name)
        {
            collect_local_refs(
                html_file.path(db),
                &hir,
                &source_map,
                body_span.start,
                decl.binding,
                out,
            );
        }

        for (idx, ref_data) in hir.references.iter().enumerate() {
            if ref_data.resolved.is_none()
                && ref_data.name.as_ref() == name
                && let Some(&span) = source_map.reference_spans.get(idx)
            {
                out.push(Location {
                    path: html_file.path(db).to_path_buf(),
                    span: span.offset_by(body_span.start),
                });
            }
        }
    }
}

fn collect_cross_file_import_refs(
    db: &dyn Db,
    target_file: SourceFile,
    export_name: &str,
    out: &mut Vec<Location>,
) {
    let query = ImportRefQuery {
        target_path: lyze_db::normalize_path(target_file.path(db)),
        export_name,
    };
    for other in db.all_files() {
        if other == target_file || other.kind(db) == FileKind::Dts {
            continue;
        }
        if other.kind(db) == FileKind::Html {
            let structure = html_structure(db, other);
            let html_sm = html_source_map(db, other);
            for script in &structure.scripts {
                if script.in_template || !script.is_inline || script.kind != ScriptKind::Module {
                    continue;
                }
                let Some(body_span) = html_sm
                    .scripts
                    .get(script.index as usize)
                    .and_then(|s| s.body_span)
                else {
                    continue;
                };
                let unit = JsUnit::Embedded {
                    host: other,
                    script: ScriptId(script.index),
                };
                let hir = unit_hir(db, unit);
                let source_map = unit_source_map(db, unit);
                scan_imports_for_refs(
                    db,
                    other,
                    Some(other),
                    &query,
                    &hir,
                    &source_map,
                    body_span.start,
                    out,
                );
            }
        } else {
            let unit = JsUnit::Standalone(other);
            let hir = unit_hir(db, unit);
            let source_map = unit_source_map(db, unit);
            scan_imports_for_refs(db, other, None, &query, &hir, &source_map, 0, out);
        }
    }
}

struct ImportRefQuery<'a> {
    target_path: PathBuf,
    export_name: &'a str,
}

#[allow(clippy::too_many_arguments)]
fn scan_imports_for_refs(
    db: &dyn Db,
    from_file: SourceFile,
    html_host: Option<SourceFile>,
    query: &ImportRefQuery<'_>,
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    out: &mut Vec<Location>,
) {
    for &stmt_id in &hir.root_stmts {
        let Stmt::ImportDecl { source, specifiers } = &hir.stmts[stmt_id.0 as usize] else {
            continue;
        };
        let ResolutionResult::LocalFile(resolved) =
            resolve_specifier(db, from_file, source, ResolveMode::Esm, html_host)
        else {
            continue;
        };
        if lyze_db::normalize_path(&resolved) != query.target_path {
            continue;
        }
        for spec in specifiers {
            if spec.imported.as_ref() == query.export_name {
                collect_local_refs(
                    from_file.path(db),
                    hir,
                    source_map,
                    base_offset,
                    spec.local,
                    out,
                );
            }
        }
    }
}

fn collect_unit_symbols(
    hir: &HirUnit,
    source_map: &HirSourceMap,
    base_offset: u32,
    out: &mut Vec<DocumentSymbol>,
) {
    for decl in &hir.top_level_decls {
        let Some(&span) = source_map.binding_spans.get(decl.binding.0 as usize) else {
            continue;
        };
        let kind = match decl.kind {
            BindingKind::Function => SymbolKind::Function,
            BindingKind::Class => SymbolKind::Class,
            _ => SymbolKind::Variable,
        };
        out.push(DocumentSymbol {
            name: decl.name.to_string(),
            kind,
            span: span.offset_by(base_offset),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf8_multibyte_offsets_never_panic() {
        let text = "const café = \"🚀\";\nconsole.log(café.toUpperCase());\nconst arr = [1, 2];\narr.map((x) => x + 1);\n";
        let db = RootDatabase::new();
        let file = SourceFile::new(&db, PathBuf::from("/utf8.js"), FileKind::Js, text.into());
        for offset in 0..=(text.len() as u32) {
            let _ = completions(&db, file, offset);
            let _ = hover(&db, file, offset);
            let _ = goto_definition(&db, file, offset);
            let _ = find_references(&db, file, offset);
            let _ = signature_help(&db, file, offset);
        }
    }
}
