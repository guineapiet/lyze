use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options_and_stats, explain_file};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_types::{InferOptions, infer_unit};

fn make_file(db: &RootDatabase, path: &str, kind: FileKind, src: &str) -> SourceFile {
    SourceFile::builder(PathBuf::from(path), kind, Arc::from(src))
        .durability(Durability::LOW)
        .new(db)
}

#[test]
fn trace_flow_disabled_by_default_records_zero_events() {
    let db = RootDatabase::default();
    let src =
        "let x = null;\nfunction init() { x = 42; }\ninit();\nif (typeof x === 'number') { x; }\n";
    let file = make_file(&db, "/no_trace.js", FileKind::Js, src);
    let hir = lyze_hir::unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(&hir, &InferOptions::default());
    assert!(res.flow_events.is_empty());
}

#[test]
fn explain_js_point_reports_timeline_anatomy_and_summary() {
    let db = RootDatabase::default();
    let src = "\
let state = null;
function init() {
  state = { count: 1 };
}
init();
if (state !== null) {
  state.count;
}
function check(n) {
  if (typeof n !== 'number') {
    throw new TypeError('bad');
  }
  return n + 1;
}
check(10);
";
    let file = make_file(&db, "/flow.js", FileKind::Js, src);
    let report = explain_file(&db, file, Some((7, 4)), CheckOptions::default());
    assert_eq!(report.mode, "point");
    let pt = report.point.expect("expected point explain");
    assert!(pt.flow_type.contains("count"));
    let kinds: Vec<&str> = pt.flow_timeline.iter().map(|e| e.kind.as_str()).collect();
    assert!(
        kinds.iter().any(|k| k.starts_with("Declare(")),
        "expected Declare in timeline: {kinds:?}"
    );
    assert!(
        kinds.iter().any(|k| k.starts_with("SetupPromote(")),
        "expected SetupPromote in timeline: {kinds:?}"
    );
    assert!(
        kinds.iter().any(|k| k.starts_with("Narrow(")),
        "expected Narrow in timeline: {kinds:?}"
    );

    let call_report = explain_file(&db, file, Some((15, 2)), CheckOptions::default());
    let call_pt = call_report.point.expect("expected call point");
    assert!(
        call_pt.summary_detail.is_some(),
        "expected summary_detail for check(10): {call_pt:?}"
    );
}

#[test]
fn explain_html_remaps_script_spans_and_dom_anatomy() {
    let db = RootDatabase::default();
    let html = "\
<!doctype html>
<html>
<body>
<canvas id=\"gl\"></canvas>
<script type=\"module\">
  const el = gl;
  el;
</script>
</body>
</html>
";
    let file = make_file(&db, "/index.html", FileKind::Html, html);
    let report = explain_file(&db, file, Some((7, 4)), CheckOptions::default());
    assert_eq!(report.mode, "point");
    let pt = report.point.expect("expected HTML point explain");
    assert_eq!(pt.span_line, 7);
    assert!(
        pt.type_anatomy
            .nominal_chain
            .iter()
            .any(|n| n.contains("HTMLCanvasElement")),
        "expected HTMLCanvasElement nominal chain, got: {:?}",
        pt.type_anatomy
    );
    assert!(
        pt.flow_timeline.iter().all(|e| e.line >= 6),
        "expected HTML-remapped timeline lines >= 6, got: {:?}",
        pt.flow_timeline
    );
}

#[test]
fn explain_file_mode_reports_bindings_hotspots_and_stats() {
    let db = RootDatabase::default();
    let src = "\
export const answer = 42;
export let label = 'ok';
export function add(a, b) {
  return a + b;
}
";
    let file = make_file(&db, "/mod.js", FileKind::Js, src);
    let report = explain_file(&db, file, None, CheckOptions::default());
    assert_eq!(report.mode, "file");
    assert!(report.point.is_none());
    assert!(report.file_bindings.iter().any(|b| b.name == "answer"));
    assert!(report.file_bindings.iter().any(|b| b.name == "label"));
    assert!(report.stats.total_exprs > 0);
    assert!(report.stats.concrete > 0);

    let (_diags, stats) = check_file_with_options_and_stats(&db, file, CheckOptions::default());
    assert_eq!(stats.total_exprs, report.stats.total_exprs);
    assert_eq!(stats.concrete, report.stats.concrete);
}
