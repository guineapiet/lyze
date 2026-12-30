mod point;

use lyze_db::{Db, PositionEncoding, SourceFile, line_index};
use lyze_hir::{BindingKind, TextSpan};
use lyze_types::{EpistemicStats, Ty, TypeStore};
use serde::Serialize;

use crate::{CheckOptions, check_file_with_options, infer_file_units_with_trace};
use point::find_point_explain;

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
        let point = find_point_explain(&units, target_offset, pos.line, text, idx, &diags);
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

pub(super) fn slice_snippet(text: &str, span: TextSpan) -> String {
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

pub(super) fn binding_kind_str(kind: BindingKind) -> &'static str {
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
