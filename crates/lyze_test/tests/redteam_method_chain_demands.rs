use std::path::PathBuf;

use lyze_check::{
    CheckOptions, Diagnostic, Severity, check_file_with_options_and_stats, explain_file,
};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_single(
    path: &str,
    kind: FileKind,
    src: &str,
    opts: CheckOptions,
) -> (Vec<Diagnostic>, lyze_types::EpistemicStats) {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    check_file_with_options_and_stats(&db, file, opts)
}

fn check_project(
    files: &[(&str, FileKind, &str)],
    entry: &str,
    opts: CheckOptions,
) -> (Vec<Diagnostic>, lyze_types::EpistemicStats) {
    let mut db = RootDatabase::default();
    let mut entry_file = None;
    for &(path, kind, src) in files {
        let sf = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
        if path == entry {
            entry_file = Some(sf);
        }
    }
    let sf = entry_file.expect("entry file must be present");
    check_file_with_options_and_stats(&db, sf, opts)
}

fn explain_type_at(path: &str, kind: FileKind, src: &str, line: u32, col: u32) -> String {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    let report = explain_file(&db, file, Some((line, col)), CheckOptions::default());
    report.point.map(|p| p.flow_type).unwrap_or_default()
}

fn errors(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn redteam_eq_comparisons_never_constrain_params() {
    let src = r#"export function isOne(x) { return x === "one"; }
export function conv(x) { if (x === "one") return 1; return x; }
export function convVia(x) { if (isOne(x)) return 1; return x; }
export const nonEmpty = (line) => line !== "";
export const calls = [
  isOne({ ok: true }), isOne(false), isOne(42), isOne(null), isOne(undefined),
  conv({ ok: true }), conv(false), conv(42), conv(null), conv(undefined),
  convVia({ ok: true }), convVia(false), convVia(42), convVia(null), convVia(undefined),
  nonEmpty({ ok: true }), nonEmpty(false), nonEmpty(42), nonEmpty(null), nonEmpty(undefined),
];"#;
    let (diags, stats) = check_single("/rt/eq.js", FileKind::Js, src, CheckOptions::default());
    assert!(errors(&diags).is_empty(), "unexpected errors: {diags:?}");
    assert!(
        !diags.iter().any(|d| d.code == "impossible-comparison"),
        "unexpected impossible-comparison: {diags:?}"
    );
    assert_eq!(stats.any, 0);
    assert_eq!(
        explain_type_at("/rt/eq.js", FileKind::Js, src, 1, 17),
        "(x: T1) => boolean"
    );
    assert_eq!(
        explain_type_at("/rt/eq.js", FileKind::Js, src, 4, 14),
        "(line: T1) => boolean"
    );
}

#[test]
fn redteam_connected_method_return_row_generalization_and_skolem() {
    let trim_src = "export const trimIt = (line) => line.trim();\n";
    assert_eq!(
        explain_type_at("/rt/trim.js", FileKind::Js, trim_src, 1, 14),
        "(line: { trim: () => T1 }) => T1"
    );
    let concat_src = "export const concat = (x) => x.a(1) + \"\";\n";
    assert!(!explain_type_at("/rt/concat.js", FileKind::Js, concat_src, 1, 14).contains("T1"));
    let side_src = "export const side = (x) => { x.sideEffect(); return 42; };\n";
    assert!(!explain_type_at("/rt/side.js", FileKind::Js, side_src, 1, 14).contains("T1"));

    let (ok_diags, ok_stats) = check_single(
        "/rt/map_ok.js",
        FileKind::Js,
        "const trimIt = (line) => line.trim();\nexport const out = [\"a\", \"b\"].map(trimIt);\nexport const first = out[0].toUpperCase();\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let (bad_diags, _) = check_single(
        "/rt/map_bad.js",
        FileKind::Js,
        "const trimIt = (line) => line.trim();\nexport const out = [1, 2].map(trimIt);\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&bad_diags).is_empty(),
        "expected error on [1, 2].map(trimIt)"
    );

    let (asgn_bad, _) = check_single(
        "/rt/asgn_bad.js",
        FileKind::Js,
        "const trimIt = (line) => line.trim();\n/** @type {(s: string) => number} */\nexport const f = trimIt;\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&asgn_bad).is_empty(),
        "expected mismatch on string -> number"
    );

    let (sk_bad, _) = check_single(
        "/rt/sk_bad.js",
        FileKind::Js,
        "/** @template T @param {T} x @param {(v: T) => T} fn @returns {T} */\nexport function wrap(x, fn) {\n  const trimIt = (line) => line.trim();\n  console.log(trimIt(\"hi\"));\n  return fn(123);\n}\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&sk_bad).is_empty(),
        "expected rigid skolem error on fn(123)"
    );
}

#[test]
fn redteam_chain_demands_optional_branch_reassign_readonly_and_push_into() {
    let opt_src = r#"function f(input) { return input?.split("\n")?.map((x) => x.trim()); }
export const a = f(null);
export const b = f(undefined);
export const c = f("a\nb");
function g(input) { return input.split("\n")?.map((x) => x.trim()); }
export const d = g({ split: () => null });"#;
    let (opt_diags, _) = check_single("/rt/opt.js", FileKind::Js, opt_src, CheckOptions::default());
    assert!(
        errors(&opt_diags).is_empty(),
        "unexpected opt errors: {opt_diags:?}"
    );

    let branch_src = r#"function f(input) {
  if (typeof input === "string") {
    return input.split("\n").map((x) => x.trim());
  }
  return [String(input)];
}
export const a = f("a\nb");
export const b = f(42);"#;
    let (br_diags, _) = check_single(
        "/rt/br.js",
        FileKind::Js,
        branch_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&br_diags).is_empty(),
        "unexpected branch errors: {br_diags:?}"
    );

    let reassign_src = r#"function f(input) {
  let lines = input.split("\n");
  lines = ["a"];
  const out = [];
  for (const l of lines) out.push(l);
  return out;
}
export const r = f({ split: () => 123 });"#;
    let (ra_diags, _) = check_single(
        "/rt/ra.js",
        FileKind::Js,
        reassign_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&ra_diags).is_empty(),
        "unexpected reassign errors: {ra_diags:?}"
    );

    let ro_ok_src = r#"function processItems(xs) {
  let n = 0;
  for (const x of xs) n += x.length;
  return xs.map(x => x.trim()).filter(x => x.length > 0).length + n;
}
/** @param {ReadonlyArray<string>} items */
export function run(items) { return processItems(items); }"#;
    let (ro_ok, _) = check_single(
        "/rt/ro_ok.js",
        FileKind::Js,
        ro_ok_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&ro_ok).is_empty(),
        "unexpected readonly errors: {ro_ok:?}"
    );

    let ro_bad_src = r#"function mutates(xs) { xs.push(1); }
/** @param {ReadonlyArray<number>} items */
export function run(items) { mutates(items); }"#;
    let (ro_bad, _) = check_single(
        "/rt/ro_bad.js",
        FileKind::Js,
        ro_bad_src,
        CheckOptions::default(),
    );
    assert!(!errors(&ro_bad).is_empty(), "expected readonly push error");

    let push_src = "function pushInto(a) { a.push(\"hi\"); }\nconst arr = [];\npushInto(arr);\nexport const bad = arr[0].toFixed();\n";
    let (push_bad, _) = check_single(
        "/rt/push.js",
        FileKind::Js,
        push_src,
        CheckOptions::default(),
    );
    assert!(
        !errors(&push_bad).is_empty(),
        "expected arr[0].toFixed() error after pushInto"
    );

    let bad_caller = "function f(input) { return input.split(\"\\n\").map(x => x.trim()); }\nexport const bad = f({ split: () => [123] });\n";
    let (bc_diags, _) = check_single(
        "/rt/bc.js",
        FileKind::Js,
        bad_caller,
        CheckOptions::default(),
    );
    assert!(
        !errors(&bc_diags).is_empty(),
        "expected error on split returning [123]"
    );
}

#[test]
fn redteam_chain_demands_cross_module_html_importmap_and_strict_tiers() {
    let util_cjs = "function normalizeLines(input) {\n  return input.split(\"\\n\").map((l) => l.trim()).filter((l) => l !== \"\");\n}\nmodule.exports = { normalizeLines };\n";
    let bridge_mjs = "import { normalizeLines } from \"./util.cjs\";\nexport { normalizeLines };\n";
    let ok_html = r#"<!DOCTYPE html>
<html><head><script type="importmap">{"imports":{"my-bridge":"./bridge.mjs"}}</script></head>
<body><script type="module">
import { normalizeLines } from "my-bridge";
const out = normalizeLines(" a \n b ");
console.log(out[0].toUpperCase());
</script></body></html>"#;
    let bad_html = r#"<!DOCTYPE html>
<html><head><script type="importmap">{"imports":{"my-bridge":"./bridge.mjs"}}</script></head>
<body><script type="module">
import { normalizeLines } from "my-bridge";
const out = normalizeLines(12345);
console.log(out);
</script></body></html>"#;

    let (ok_diags, _) = check_project(
        &[
            ("/rt/x/util.cjs", FileKind::Js, util_cjs),
            ("/rt/x/bridge.mjs", FileKind::Js, bridge_mjs),
            ("/rt/x/ok.html", FileKind::Html, ok_html),
        ],
        "/rt/x/ok.html",
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected ok_html errors: {ok_diags:?}"
    );

    let (bad_diags, _) = check_project(
        &[
            ("/rt/x/util.cjs", FileKind::Js, util_cjs),
            ("/rt/x/bridge.mjs", FileKind::Js, bridge_mjs),
            ("/rt/x/bad.html", FileKind::Html, bad_html),
        ],
        "/rt/x/bad.html",
        CheckOptions::default(),
    );
    assert!(
        !errors(&bad_diags).is_empty(),
        "expected error on normalizeLines(12345)"
    );

    let tiers_src = "/** @param {string} input */\nexport function parse(input) {\n  return input.split(\"\\n\").map((l) => l.trim()).filter((l) => l !== \"\");\n}\nexport const out = parse(\"a\\nb\");\n";
    let (sn_diags, _) = check_single(
        "/rt/t.js",
        FileKind::Js,
        tiers_src,
        CheckOptions {
            strict_null: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors(&sn_diags).is_empty(),
        "unexpected strict_null errors: {sn_diags:?}"
    );
    let (s_diags, _) = check_single(
        "/rt/t.js",
        FileKind::Js,
        tiers_src,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors(&s_diags).is_empty(),
        "unexpected strict errors: {s_diags:?}"
    );
    let (c_diags, _) = check_single(
        "/rt/t.js",
        FileKind::Js,
        tiers_src,
        CheckOptions {
            certified: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors(&c_diags).is_empty(),
        "unexpected certified errors: {c_diags:?}"
    );
}
