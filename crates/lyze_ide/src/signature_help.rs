use std::path::PathBuf;

use lyze_check::InferredUnit;
use lyze_db::{Db, FileKind, RootDatabase, SourceFile};
use lyze_hir::{BindingId, html_script_body};
use lyze_types::{EnvKind, FnSig, Ty, TypeId, TypeStore, builtin_globals, list_properties};

use crate::html_ide::find_html_js_script_at;
use crate::util::{
    env_kind_for_file, fn_domain_throw_names, fn_reject_names, format_fn_sig_param_ty,
    format_jsdoc_doc, is_ident_byte, lookup_binding_jsdoc, snap_char_boundary,
};
use crate::{CheckOptions, ParamInfo, SignatureHelpResult, SignatureInfo, stdlib_ide};

pub(crate) fn signature_help(
    db: &dyn Db,
    file: SourceFile,
    offset: u32,
) -> Option<SignatureHelpResult> {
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

struct OpenFrame {
    delim: u8,
    pos: usize,
    commas: u32,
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
