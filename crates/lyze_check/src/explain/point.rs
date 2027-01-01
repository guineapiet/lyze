use std::collections::HashSet;

use lyze_db::PositionEncoding;
use lyze_hir::{BindingId, ClassData, ClassMethodKind, Expr, ExprId, Stmt, TextSpan};
use lyze_types::{
    ArityMode, ExportedFnSummary, FlowEventKind, FnCallKind, FnSig, GuardId, NominalId, Ty, TypeId,
    TypeStore, dynamic_reason_name,
};

use crate::{InferredUnit, Severity};

use super::{
    CallableAnatomy, ExplainDiag, PointExplain, TimelineEntry, TypeAnatomy, binding_kind_str,
    slice_snippet,
};

enum LineSnapTarget<'a> {
    Expr(&'a InferredUnit, ExprId, TextSpan),
    Binding(&'a InferredUnit, BindingId, TextSpan),
    ClassMember(TextSpan),
}

pub(super) fn find_point_explain(
    units: &[InferredUnit],
    target_offset: u32,
    target_line: u32,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
    all_diags: &[crate::Diagnostic],
) -> Option<PointExplain> {
    let mut best_expr: Option<(&InferredUnit, ExprId, TextSpan, u32)> = None;
    let mut best_binding: Option<(&InferredUnit, BindingId, TextSpan, u32)> = None;

    for unit in units {
        for (i, raw_span) in unit.source_map.expr_spans.iter().enumerate() {
            let span = raw_span.offset_by(unit.base_offset);
            if target_offset >= span.start && target_offset <= span.end {
                let len = span.end.saturating_sub(span.start);
                if best_expr.is_none_or(|(_, _, _, best_len)| len <= best_len) {
                    best_expr = Some((unit, ExprId(i as u32), span, len));
                }
            }
        }
        for (i, raw_span) in unit.source_map.binding_spans.iter().enumerate() {
            let span = raw_span.offset_by(unit.base_offset);
            if target_offset >= span.start && target_offset <= span.end {
                let len = span.end.saturating_sub(span.start);
                if best_binding.is_none_or(|(_, _, _, best_len)| len <= best_len) {
                    best_binding = Some((unit, BindingId(i as u32), span, len));
                }
            }
        }
    }

    if let Some((unit, expr_id, span, expr_len)) = best_expr {
        let prefer_binding =
            best_binding.is_some_and(|(bu, _, _, blen)| std::ptr::eq(bu, unit) && blen < expr_len);
        if prefer_binding && let Some((_, binding_id, bspan, _)) = best_binding {
            return Some(build_binding_point(
                unit, binding_id, bspan, text, idx, all_diags,
            ));
        }
        let is_multiline_container = matches!(
            unit.hir.exprs[expr_id.0 as usize],
            Expr::Function(_) | Expr::Class(_)
        ) && {
            let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
            let e = idx.line_col(span.end, PositionEncoding::Utf16, text);
            s.line != e.line
        };
        if is_multiline_container
            && let Some(snapped) =
                find_nearest_on_line(units, target_offset, target_line, text, idx)
        {
            return Some(build_snapped_point(snapped, units, text, idx, all_diags));
        }
        return Some(build_expr_point(unit, expr_id, span, text, idx, all_diags));
    }

    if let Some((unit, binding_id, bspan, _)) = best_binding {
        return Some(build_binding_point(
            unit, binding_id, bspan, text, idx, all_diags,
        ));
    }

    if let Some(member_point) = find_class_member_point(units, target_offset, text, idx, all_diags)
    {
        return Some(member_point);
    }

    find_nearest_on_line(units, target_offset, target_line, text, idx)
        .map(|snapped| build_snapped_point(snapped, units, text, idx, all_diags))
}

fn find_class_member_point(
    units: &[InferredUnit],
    target_offset: u32,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
    all_diags: &[crate::Diagnostic],
) -> Option<PointExplain> {
    for unit in units {
        let mut classes: Vec<(&ClassData, Option<usize>)> = Vec::new();
        for stmt in &unit.hir.stmts {
            if let Stmt::ClassDecl(class) = stmt {
                classes.push((class, None));
            }
        }
        for (expr_idx, expr) in unit.hir.exprs.iter().enumerate() {
            if let Expr::Class(class) = expr {
                classes.push((class, Some(expr_idx)));
            }
        }
        for (class, expr_idx) in classes {
            let ctor_ty = class
                .name
                .and_then(|bid| unit.inference.binding_types.get(bid.0 as usize).copied())
                .or_else(|| expr_idx.and_then(|i| unit.inference.expr_types.get(i).copied()));
            for method in &class.methods {
                let Some(&raw_span) = unit
                    .source_map
                    .class_member_spans
                    .get(method.span_id as usize)
                else {
                    continue;
                };
                let span = raw_span.offset_by(unit.base_offset);
                if target_offset < span.start || target_offset > span.end {
                    continue;
                }
                let mut store = unit.inference.store.clone();
                let ty_id = ctor_ty
                    .and_then(|ct| {
                        lookup_class_member_ty(&mut store, ct, &method.name, method.is_static)
                    })
                    .unwrap_or(TypeStore::UNKNOWN);
                let hir_kind = match method.kind {
                    ClassMethodKind::Method => "ClassMethod",
                    ClassMethodKind::Get => "ClassGetter",
                    ClassMethodKind::Set => "ClassSetter",
                };
                let (sl, sc, el, ec) = span_line_cols(idx, span, text);
                return Some(PointExplain {
                    snippet: slice_snippet(text, span),
                    hir_kind: hir_kind.to_string(),
                    span_line: sl,
                    span_col: sc,
                    span_end_line: el,
                    span_end_col: ec,
                    flow_type: store.display(ty_id),
                    init_type: None,
                    lifecycle_type: None,
                    binding_kind: None,
                    type_anatomy: build_type_anatomy(&store, ty_id),
                    summary_detail: format_summary_for_type(&store, ty_id),
                    flow_timeline: Vec::new(),
                    diagnostics: matching_diags(all_diags, span, text, idx),
                });
            }
            for field in &class.fields {
                let Some(&raw_span) = unit
                    .source_map
                    .class_member_spans
                    .get(field.span_id as usize)
                else {
                    continue;
                };
                let span = raw_span.offset_by(unit.base_offset);
                if target_offset < span.start || target_offset > span.end {
                    continue;
                }
                let mut store = unit.inference.store.clone();
                let ty_id = ctor_ty
                    .and_then(|ct| {
                        lookup_class_member_ty(&mut store, ct, &field.name, field.is_static)
                    })
                    .unwrap_or(TypeStore::UNKNOWN);
                let (sl, sc, el, ec) = span_line_cols(idx, span, text);
                return Some(PointExplain {
                    snippet: slice_snippet(text, span),
                    hir_kind: "ClassField".to_string(),
                    span_line: sl,
                    span_col: sc,
                    span_end_line: el,
                    span_end_col: ec,
                    flow_type: store.display(ty_id),
                    init_type: None,
                    lifecycle_type: None,
                    binding_kind: None,
                    type_anatomy: build_type_anatomy(&store, ty_id),
                    summary_detail: format_summary_for_type(&store, ty_id),
                    flow_timeline: Vec::new(),
                    diagnostics: matching_diags(all_diags, span, text, idx),
                });
            }
        }
    }
    None
}

fn lookup_class_member_ty(
    store: &mut TypeStore,
    ctor_ty: TypeId,
    name: &str,
    is_static: bool,
) -> Option<TypeId> {
    let cloned = store.get(ctor_ty).clone();
    if is_static {
        if let Ty::Callable(c) = cloned {
            return c
                .static_props
                .iter()
                .find(|p| p.name.as_ref() == name)
                .map(|p| p.ty);
        }
        return None;
    }
    let inst_ty = match cloned {
        Ty::Callable(c) => c
            .ctor_sigs
            .first()
            .map(|s| s.ret)
            .or_else(|| c.nominal.and_then(|nom| store.nominal_instance_ty(nom))),
        _ => None,
    }?;
    lyze_types::lookup_member_on_type(store, inst_ty, name)
}

fn build_snapped_point(
    target: LineSnapTarget<'_>,
    units: &[InferredUnit],
    text: &str,
    idx: &lyze_db::SourceLineIndex,
    all_diags: &[crate::Diagnostic],
) -> PointExplain {
    match target {
        LineSnapTarget::Expr(unit, expr_id, span) => {
            build_expr_point(unit, expr_id, span, text, idx, all_diags)
        }
        LineSnapTarget::Binding(unit, binding_id, span) => {
            build_binding_point(unit, binding_id, span, text, idx, all_diags)
        }
        LineSnapTarget::ClassMember(span) => {
            find_class_member_point(units, span.start, text, idx, all_diags).unwrap_or_else(|| {
                let (sl, sc, el, ec) = span_line_cols(idx, span, text);
                let store = TypeStore::new();
                PointExplain {
                    snippet: slice_snippet(text, span),
                    hir_kind: "ClassMember".to_string(),
                    span_line: sl,
                    span_col: sc,
                    span_end_line: el,
                    span_end_col: ec,
                    flow_type: store.display(TypeStore::UNKNOWN),
                    init_type: None,
                    lifecycle_type: None,
                    binding_kind: None,
                    type_anatomy: build_type_anatomy(&store, TypeStore::UNKNOWN),
                    summary_detail: None,
                    flow_timeline: Vec::new(),
                    diagnostics: matching_diags(all_diags, span, text, idx),
                }
            })
        }
    }
}

fn span_distance(offset: u32, span: TextSpan) -> u32 {
    if offset < span.start {
        span.start - offset
    } else {
        offset.saturating_sub(span.end)
    }
}

fn find_nearest_on_line<'a>(
    units: &'a [InferredUnit],
    target_offset: u32,
    target_line: u32,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
) -> Option<LineSnapTarget<'a>> {
    let find_in_range = |line_start: u32, line_end: u32| -> Option<LineSnapTarget<'a>> {
        let mut best: Option<((u32, u8, u32, u32), LineSnapTarget<'a>)> = None;

        let mut consider = |key: (u32, u8, u32, u32), cand: LineSnapTarget<'a>| {
            if best.as_ref().is_none_or(|(best_key, _)| key < *best_key) {
                best = Some((key, cand));
            }
        };

        for unit in units {
            for (i, raw_span) in unit.source_map.binding_spans.iter().enumerate() {
                let span = raw_span.offset_by(unit.base_offset);
                let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
                if s.line < line_start || s.line > line_end {
                    continue;
                }
                let line_dist = s.line.abs_diff(target_line);
                let dist = span_distance(target_offset, span);
                let len = span.end.saturating_sub(span.start);
                consider(
                    (line_dist, 0, dist, len),
                    LineSnapTarget::Binding(unit, BindingId(i as u32), span),
                );
            }
            for raw_span in &unit.source_map.class_member_spans {
                let span = raw_span.offset_by(unit.base_offset);
                let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
                if s.line < line_start || s.line > line_end {
                    continue;
                }
                let line_dist = s.line.abs_diff(target_line);
                let dist = span_distance(target_offset, span);
                let len = span.end.saturating_sub(span.start);
                consider((line_dist, 1, dist, len), LineSnapTarget::ClassMember(span));
            }
            for (i, raw_span) in unit.source_map.expr_spans.iter().enumerate() {
                if matches!(unit.hir.exprs[i], Expr::Function(_) | Expr::Class(_)) {
                    continue;
                }
                let span = raw_span.offset_by(unit.base_offset);
                let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
                if s.line < line_start || s.line > line_end {
                    continue;
                }
                let line_dist = s.line.abs_diff(target_line);
                let dist = span_distance(target_offset, span);
                let len = span.end.saturating_sub(span.start);
                consider(
                    (line_dist, 2, dist, len),
                    LineSnapTarget::Expr(unit, ExprId(i as u32), span),
                );
            }
        }

        best.map(|(_, target)| target)
    };

    find_in_range(target_line, target_line)
        .or_else(|| find_in_range(target_line.saturating_sub(1), target_line.saturating_add(1)))
}

fn build_expr_point(
    unit: &InferredUnit,
    expr_id: ExprId,
    span: TextSpan,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
    all_diags: &[crate::Diagnostic],
) -> PointExplain {
    let store = &unit.inference.store;
    let ty_id = unit
        .inference
        .expr_types
        .get(expr_id.0 as usize)
        .copied()
        .unwrap_or(TypeStore::UNKNOWN);
    let hir_expr = &unit.hir.exprs[expr_id.0 as usize];
    let resolved_binding = match hir_expr {
        Expr::Ident { ref_id } => unit.hir.references[ref_id.0 as usize].resolved,
        _ => None,
    };

    let (init_type, lifecycle_type, binding_kind) = if let Some(b) = resolved_binding {
        binding_types_info(unit, b)
    } else {
        (None, None, None)
    };

    let summary_detail = extract_summary_detail(unit, expr_id, ty_id);
    let flow_timeline = build_timeline(unit, resolved_binding, Some(expr_id), text, idx);
    let diagnostics = matching_diags(all_diags, span, text, idx);
    let (sl, sc, el, ec) = span_line_cols(idx, span, text);

    PointExplain {
        snippet: slice_snippet(text, span),
        hir_kind: expr_kind_name(hir_expr).to_string(),
        span_line: sl,
        span_col: sc,
        span_end_line: el,
        span_end_col: ec,
        flow_type: store.display(ty_id),
        init_type,
        lifecycle_type,
        binding_kind,
        type_anatomy: build_type_anatomy(store, ty_id),
        summary_detail,
        flow_timeline,
        diagnostics,
    }
}

fn build_binding_point(
    unit: &InferredUnit,
    binding_id: BindingId,
    span: TextSpan,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
    all_diags: &[crate::Diagnostic],
) -> PointExplain {
    let store = &unit.inference.store;
    let ty_id = unit
        .inference
        .binding_types
        .get(binding_id.0 as usize)
        .copied()
        .unwrap_or(TypeStore::UNKNOWN);
    let (init_type, lifecycle_type, binding_kind) = binding_types_info(unit, binding_id);
    let summary_detail = format_summary_for_type(store, ty_id);
    let flow_timeline = build_timeline(unit, Some(binding_id), None, text, idx);
    let diagnostics = matching_diags(all_diags, span, text, idx);
    let (sl, sc, el, ec) = span_line_cols(idx, span, text);

    PointExplain {
        snippet: slice_snippet(text, span),
        hir_kind: "Binding".to_string(),
        span_line: sl,
        span_col: sc,
        span_end_line: el,
        span_end_col: ec,
        flow_type: store.display(ty_id),
        init_type,
        lifecycle_type,
        binding_kind,
        type_anatomy: build_type_anatomy(store, ty_id),
        summary_detail,
        flow_timeline,
        diagnostics,
    }
}

fn binding_types_info(
    unit: &InferredUnit,
    binding_id: BindingId,
) -> (Option<String>, Option<String>, Option<String>) {
    let idx = binding_id.0 as usize;
    let store = &unit.inference.store;
    let init_type = unit
        .inference
        .binding_init_types
        .get(idx)
        .map(|&t| store.display(t));
    let lifecycle_type = unit
        .inference
        .binding_types
        .get(idx)
        .map(|&t| store.display(t));
    let binding_kind = unit
        .hir
        .bindings
        .get(idx)
        .map(|b| binding_kind_str(b.kind).to_string());
    (init_type, lifecycle_type, binding_kind)
}

fn build_type_anatomy(store: &TypeStore, ty_id: TypeId) -> TypeAnatomy {
    let ty = store.get(ty_id);
    let mut nominal_chain = Vec::new();
    let mut open = None;
    let mut dynamic_reason = None;
    let mut domain_detail = None;
    let mut callable = None;

    let kind = match ty {
        Ty::Number => "Number",
        Ty::String => "String",
        Ty::Boolean => "Boolean",
        Ty::BigInt => "BigInt",
        Ty::Symbol => "Symbol",
        Ty::Null => "Null",
        Ty::Undefined => "Undefined",
        Ty::Void => "Void",
        Ty::Never => "Never",
        Ty::Unknown => "Unknown",
        Ty::Any => "Any",
        Ty::Error => "Error",
        Ty::Dynamic(r) => {
            dynamic_reason = Some(dynamic_reason_name(*r).to_string());
            "Dynamic"
        }
        Ty::NumberLiteral(bits) => {
            domain_detail = Some(format!("literal={}", f64::from_bits(*bits)));
            "NumberLiteral"
        }
        Ty::StringLiteral(s) => {
            domain_detail = Some(format!("literal={s:?}"));
            "StringLiteral"
        }
        Ty::BoolLiteral(b) => {
            domain_detail = Some(format!("literal={b}"));
            "BoolLiteral"
        }
        Ty::RefinedNumber(nd) => {
            domain_detail = Some(nd.display(false));
            "RefinedNumber"
        }
        Ty::RefinedString(sd) => {
            domain_detail = Some(sd.display());
            "RefinedString"
        }
        Ty::RefinedBigInt(bd) => {
            domain_detail = Some(bd.display());
            "RefinedBigInt"
        }
        Ty::RefinedSymbol(sd) => {
            domain_detail = Some(sd.display());
            "RefinedSymbol"
        }
        Ty::Union(_) => "Union",
        Ty::Object(obj) => {
            open = Some(obj.open);
            if let Some(nom) = obj.nominal {
                nominal_chain = collect_nominal_chain(store, nom);
            }
            "Object"
        }
        Ty::Callable(c) => {
            open = Some(c.open);
            if let Some(nom) = c.nominal {
                nominal_chain = collect_nominal_chain(store, nom);
            }
            if let Some(sig) = c.call_sigs.first().or_else(|| c.ctor_sigs.first()) {
                callable = Some(build_callable_anatomy(store, sig));
            }
            "Callable"
        }
        Ty::Array(_) => "Array",
        Ty::Tuple(_) => "Tuple",
        Ty::Promise(_) => "Promise",
        Ty::Map(_, _) => "Map",
        Ty::Set(_) => "Set",
        Ty::TypeParam(idx) => {
            domain_detail = Some(format!("T{idx}"));
            "TypeParam"
        }
    };

    TypeAnatomy {
        type_id: ty_id.0,
        kind: kind.to_string(),
        nominal_chain,
        open,
        dynamic_reason,
        domain_detail,
        callable,
    }
}

fn collect_nominal_chain(store: &TypeStore, start: NominalId) -> Vec<String> {
    let mut chain = Vec::new();
    let mut cur = Some(start);
    let mut steps = 0usize;
    while let Some(nid) = cur {
        chain.push(store.nominal_name(nid).to_string());
        cur = store.nominal_parent(nid);
        steps += 1;
        if steps > 32 {
            break;
        }
    }
    chain
}

fn build_callable_anatomy(store: &TypeStore, sig: &FnSig) -> CallableAnatomy {
    let arity = match sig.arity {
        ArityMode::Declared => "declared",
        ArityMode::PlainJs => "plain-js",
    };
    let call_kind = match sig.call_kind {
        FnCallKind::Function => "function",
        FnCallKind::NonConstructible => "non-constructible",
        FnCallKind::ClassCtor { is_abstract: true } => "abstract-class-ctor",
        FnCallKind::ClassCtor { is_abstract: false } => "class-ctor",
    };
    CallableAnatomy {
        arity: arity.to_string(),
        call_kind: call_kind.to_string(),
        this_ty: sig.this_ty.map(|t| store.display(t)),
        throws: sig.throws.iter().map(|&t| store.display(t)).collect(),
        rejects: sig.rejects.iter().map(|&t| store.display(t)).collect(),
        has_summary: sig.summary.is_some(),
    }
}

fn extract_summary_detail(unit: &InferredUnit, expr_id: ExprId, ty_id: TypeId) -> Option<String> {
    let store = &unit.inference.store;
    if let Some(detail) = format_summary_for_type(store, ty_id) {
        return Some(detail);
    }
    if let Expr::Call { callee, .. } = unit.hir.exprs[expr_id.0 as usize]
        && let Some(&callee_ty) = unit.inference.expr_types.get(callee.0 as usize)
    {
        return format_summary_for_type(store, callee_ty);
    }
    None
}

fn format_summary_for_type(store: &TypeStore, ty_id: TypeId) -> Option<String> {
    let sig = match store.get(ty_id) {
        Ty::Callable(c) => c.call_sigs.first().or_else(|| c.ctor_sigs.first())?,
        _ => return None,
    };
    let summary = sig.summary.as_ref()?;
    Some(format_summary(summary))
}

fn format_summary(summary: &ExportedFnSummary) -> String {
    let can_ret = if summary.can_return == GuardId::TRUE {
        "always"
    } else if summary.can_return == GuardId::FALSE {
        "never"
    } else {
        "conditional"
    };
    let mut parts = vec![
        format!("can_return={can_ret}"),
        format!("returns={}", summary.returns.len()),
        format!("throws={}", summary.throws.len()),
    ];
    if !summary.param_field_deltas.is_empty() {
        let deltas: Vec<String> = summary
            .param_field_deltas
            .iter()
            .map(|(p, f, _)| format!("p{p}.{f}"))
            .collect();
        parts.push(format!("param_field_deltas=[{}]", deltas.join(", ")));
    }
    if summary.is_async {
        parts.push("async=true".to_string());
    }
    parts.join(" ")
}

fn build_timeline(
    unit: &InferredUnit,
    binding: Option<BindingId>,
    expr: Option<ExprId>,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
) -> Vec<TimelineEntry> {
    let mut entries = Vec::new();
    let mut seen: HashSet<(u32, u32, String, String)> = HashSet::new();
    for ev in &unit.inference.flow_events {
        let matched =
            (binding.is_some() && ev.binding == binding) || (expr.is_some() && ev.expr == expr);
        if !matched {
            continue;
        }
        let span = ev
            .expr
            .and_then(|e| unit.source_map.expr_spans.get(e.0 as usize).copied())
            .or_else(|| {
                ev.binding
                    .and_then(|b| unit.source_map.binding_spans.get(b.0 as usize).copied())
            })
            .unwrap_or_else(|| TextSpan::new(0, 0))
            .offset_by(unit.base_offset);
        let pos = idx.line_col(span.start, PositionEncoding::Utf16, text);
        let kind = match &ev.kind {
            FlowEventKind::Declare { kind } => format!("Declare({kind})"),
            FlowEventKind::Assign => "Assign".to_string(),
            FlowEventKind::SetupPromote { from_fn } => format!("SetupPromote({from_fn})"),
            FlowEventKind::Narrow { condition } => format!("Narrow({condition})"),
            FlowEventKind::Invalidate { reason } => format!("Invalidate({reason})"),
            FlowEventKind::CallSummary { summary } => format!("CallSummary({summary})"),
        };
        let line = pos.line + 1;
        let col = pos.col + 1;
        let ty = ev.ty.to_string();
        if !seen.insert((line, col, kind.clone(), ty.clone())) {
            continue;
        }
        entries.push(TimelineEntry {
            line,
            col,
            kind,
            ty,
            snippet: slice_snippet(text, span),
        });
    }
    entries
}

fn matching_diags(
    all_diags: &[crate::Diagnostic],
    span: TextSpan,
    text: &str,
    idx: &lyze_db::SourceLineIndex,
) -> Vec<ExplainDiag> {
    let mut out = Vec::new();
    for d in all_diags {
        let overlaps = d.span.start <= span.end && d.span.end >= span.start;
        if !overlaps {
            continue;
        }
        let pos = idx.line_col(d.span.start, PositionEncoding::Utf16, text);
        let severity = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
        out.push(ExplainDiag {
            code: d.code,
            severity,
            message: d.message.clone(),
            line: pos.line + 1,
            col: pos.col + 1,
        });
    }
    out
}

fn span_line_cols(
    idx: &lyze_db::SourceLineIndex,
    span: TextSpan,
    text: &str,
) -> (u32, u32, u32, u32) {
    let s = idx.line_col(span.start, PositionEncoding::Utf16, text);
    let e = idx.line_col(span.end, PositionEncoding::Utf16, text);
    (s.line + 1, s.col + 1, e.line + 1, e.col + 1)
}

fn expr_kind_name(expr: &Expr) -> &'static str {
    match expr {
        Expr::Number(_) => "Number",
        Expr::BigInt(_) => "BigInt",
        Expr::Str(_) => "Str",
        Expr::Bool(_) => "Bool",
        Expr::Null => "Null",
        Expr::Undefined => "Undefined",
        Expr::RegExp { .. } => "RegExp",
        Expr::This => "This",
        Expr::Super => "Super",
        Expr::Ident { .. } => "Ident",
        Expr::Array(_) => "Array",
        Expr::Object(_) => "Object",
        Expr::Function(_) => "Function",
        Expr::Class(_) => "Class",
        Expr::Unary { .. } => "Unary",
        Expr::Update { .. } => "Update",
        Expr::Binary { .. } => "Binary",
        Expr::Logical { .. } => "Logical",
        Expr::Conditional { .. } => "Conditional",
        Expr::Assign { .. } => "Assign",
        Expr::Member { .. } => "Member",
        Expr::Index { .. } => "Index",
        Expr::Call { .. } => "Call",
        Expr::New { .. } => "New",
        Expr::Sequence(_) => "Sequence",
        Expr::Template { .. } => "Template",
        Expr::Await(_) => "Await",
        Expr::Yield { .. } => "Yield",
        Expr::JsxElement => "JsxElement",
        Expr::ImportMeta => "ImportMeta",
        Expr::Other => "Other",
    }
}
