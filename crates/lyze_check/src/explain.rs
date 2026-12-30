use lyze_db::{Db, PositionEncoding, SourceFile, line_index};
use lyze_hir::{BindingId, BindingKind, Expr, ExprId, TextSpan};
use lyze_types::{
    ArityMode, EpistemicStats, ExportedFnSummary, FlowEventKind, FnCallKind, FnSig, GuardId,
    NominalId, Ty, TypeId, TypeStore, dynamic_reason_name,
};
use serde::Serialize;

use crate::{
    CheckOptions, InferredUnit, Severity, check_file_with_options, infer_file_units_with_trace,
};

const MAX_SNIPPET_CHARS: usize = 100;
const MAX_HOTSPOTS: usize = 20;

#[derive(Clone, Debug, Serialize)]
pub struct ExplainReport {
    pub path: String,
    pub mode: &'static str,
    pub line: Option<u32>,
    pub col: Option<u32>,
    pub stats: EpistemicStats,
    pub point: Option<PointExplain>,
    pub file_bindings: Vec<BindingFlowSummary>,
    pub unknown_hotspots: Vec<HotspotEntry>,
}

#[derive(Clone, Debug, Serialize)]
pub struct PointExplain {
    pub snippet: String,
    pub hir_kind: String,
    pub span_line: u32,
    pub span_col: u32,
    pub span_end_line: u32,
    pub span_end_col: u32,
    pub flow_type: String,
    pub init_type: Option<String>,
    pub lifecycle_type: Option<String>,
    pub binding_kind: Option<String>,
    pub type_anatomy: TypeAnatomy,
    pub summary_detail: Option<String>,
    pub flow_timeline: Vec<TimelineEntry>,
    pub diagnostics: Vec<ExplainDiag>,
}

#[derive(Clone, Debug, Serialize)]
pub struct TypeAnatomy {
    pub type_id: u32,
    pub kind: String,
    pub nominal_chain: Vec<String>,
    pub open: Option<bool>,
    pub dynamic_reason: Option<String>,
    pub domain_detail: Option<String>,
    pub callable: Option<CallableAnatomy>,
}

#[derive(Clone, Debug, Serialize)]
pub struct CallableAnatomy {
    pub arity: String,
    pub call_kind: String,
    pub this_ty: Option<String>,
    pub throws: Vec<String>,
    pub rejects: Vec<String>,
    pub has_summary: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct TimelineEntry {
    pub line: u32,
    pub col: u32,
    pub kind: String,
    pub ty: String,
    pub snippet: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct ExplainDiag {
    pub code: &'static str,
    pub severity: &'static str,
    pub message: String,
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug, Serialize)]
pub struct BindingFlowSummary {
    pub name: String,
    pub kind: String,
    pub line: u32,
    pub init_type: String,
    pub lifecycle_type: String,
    pub is_dynamic_or_unknown: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct HotspotEntry {
    pub line: u32,
    pub col: u32,
    pub snippet: String,
    pub ty: String,
}

pub fn explain_file(
    db: &dyn Db,
    file: SourceFile,
    target_line_col: Option<(u32, u32)>,
    options: CheckOptions,
) -> ExplainReport {
    let path = file.path(db).display().to_string();
    let text = file.text(db);
    let idx = line_index(db, file);
    let units = infer_file_units_with_trace(db, file, options);

    let mut stats = EpistemicStats::default();
    for unit in &units {
        stats.merge(&EpistemicStats::compute(&unit.inference));
    }

    if let Some((line, col)) = target_line_col {
        let pos = lyze_db::LineCol {
            line: line.saturating_sub(1),
            col: col.saturating_sub(1),
        };
        let target_offset = idx.offset(pos, PositionEncoding::Utf16, text);
        let diags = check_file_with_options(db, file, options);
        let point = find_point_explain(&units, target_offset, text, idx, &diags);
        return ExplainReport {
            path,
            mode: "point",
            line: Some(line),
            col: Some(col),
            stats,
            point,
            file_bindings: Vec::new(),
            unknown_hotspots: Vec::new(),
        };
    }

    let mut file_bindings = Vec::new();
    let mut unknown_hotspots = Vec::new();

    for unit in &units {
        let store = &unit.inference.store;
        for decl in &unit.hir.top_level_decls {
            let bidx = decl.binding.0 as usize;
            let span = unit
                .source_map
                .binding_spans
                .get(bidx)
                .copied()
                .unwrap_or_else(|| TextSpan::new(0, 0))
                .offset_by(unit.base_offset);
            let line_col = idx.line_col(span.start, PositionEncoding::Utf16, text);
            let init_id = unit
                .inference
                .binding_init_types
                .get(bidx)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let life_id = unit
                .inference
                .binding_types
                .get(bidx)
                .copied()
                .unwrap_or(TypeStore::UNKNOWN);
            let is_dynamic_or_unknown = matches!(
                store.get(life_id),
                Ty::Unknown | Ty::Dynamic(_) | Ty::Any | Ty::Error
            );
            file_bindings.push(BindingFlowSummary {
                name: decl.name.to_string(),
                kind: binding_kind_str(decl.kind).to_string(),
                line: line_col.line + 1,
                init_type: store.display(init_id),
                lifecycle_type: store.display(life_id),
                is_dynamic_or_unknown,
            });
        }

        for (i, &ty_id) in unit.inference.expr_types.iter().enumerate() {
            if unknown_hotspots.len() >= MAX_HOTSPOTS {
                break;
            }
            let is_hotspot = matches!(
                store.get(ty_id),
                Ty::Unknown | Ty::Dynamic(lyze_types::DynamicReason::Unresolved)
            );
            if !is_hotspot {
                continue;
            }
            let Some(raw_span) = unit.source_map.expr_spans.get(i).copied() else {
                continue;
            };
            let span = raw_span.offset_by(unit.base_offset);
            let line_col = idx.line_col(span.start, PositionEncoding::Utf16, text);
            unknown_hotspots.push(HotspotEntry {
                line: line_col.line + 1,
                col: line_col.col + 1,
                snippet: slice_snippet(text, span),
                ty: store.display(ty_id),
            });
        }
    }

    ExplainReport {
        path,
        mode: "file",
        line: None,
        col: None,
        stats,
        point: None,
        file_bindings,
        unknown_hotspots,
    }
}

fn find_point_explain(
    units: &[InferredUnit],
    target_offset: u32,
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
        return Some(build_expr_point(unit, expr_id, span, text, idx, all_diags));
    }

    best_binding.map(|(unit, binding_id, bspan, _)| {
        build_binding_point(unit, binding_id, bspan, text, idx, all_diags)
    })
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
            domain_detail = Some(format!("{nd:?}"));
            "RefinedNumber"
        }
        Ty::RefinedString(sd) => {
            domain_detail = Some(format!("{sd:?}"));
            "RefinedString"
        }
        Ty::RefinedBigInt(bd) => {
            domain_detail = Some(format!("{bd:?}"));
            "RefinedBigInt"
        }
        Ty::RefinedSymbol(sd) => {
            domain_detail = Some(format!("{sd:?}"));
            "RefinedSymbol"
        }
        Ty::Union(_) => "Union",
        Ty::Object(obj) => {
            open = Some(obj.open);
            if let Some(nom) = obj.nominal {
                nominal_chain = collect_nominal_chain(store, nom);
            }
            if let Some(sig) = obj.call_sig.as_deref().or(obj.ctor_sig.as_deref()) {
                callable = Some(build_callable_anatomy(store, sig));
            }
            "Object"
        }
        Ty::Function(sig) => {
            callable = Some(build_callable_anatomy(store, sig));
            "Function"
        }
        Ty::Overloaded(sigs) => {
            if let Some(first) = sigs.first() {
                callable = Some(build_callable_anatomy(store, first));
            }
            "Overloaded"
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
        Ty::Function(sig) => sig,
        Ty::Object(obj) => obj.call_sig.as_deref().or(obj.ctor_sig.as_deref())?,
        Ty::Overloaded(sigs) => sigs.first()?,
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
        entries.push(TimelineEntry {
            line: pos.line + 1,
            col: pos.col + 1,
            kind,
            ty: ev.ty.to_string(),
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

fn slice_snippet(text: &str, span: TextSpan) -> String {
    let len = text.len();
    let s = (span.start as usize).min(len);
    let e = (span.end as usize).min(len).max(s);
    let raw = text.get(s..e).unwrap_or("").trim();
    let single_line: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if single_line.chars().count() > MAX_SNIPPET_CHARS {
        let mut cut: String = single_line.chars().take(MAX_SNIPPET_CHARS - 3).collect();
        cut.push_str("...");
        cut
    } else {
        single_line
    }
}

fn binding_kind_str(kind: BindingKind) -> &'static str {
    match kind {
        BindingKind::Const => "const",
        BindingKind::Let => "let",
        BindingKind::Var => "var",
        BindingKind::Function => "fn",
        BindingKind::Class => "class",
        BindingKind::Import => "import",
        BindingKind::Param => "param",
        BindingKind::CatchParam => "catch",
    }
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
        Expr::JsxElement => "JsxElement",
        Expr::Other => "Other",
    }
}
