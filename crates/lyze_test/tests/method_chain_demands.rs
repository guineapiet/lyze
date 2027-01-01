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

fn errors_of(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

const SOLVE_SRC: &str = "\
export function solve(input, { ascending = false } = {}) {
  const lines = input
    .split('\\n')
    .map((line) => line.trim())
    .filter((line) => line !== '');

  const counts = new Map();
  for (const line of lines) {
    const num = Number(line);
    if (!Number.isFinite(num)) {
      throw new Error(`'${line}' is not a number`);
    }
    counts.set(num, (counts.get(num) ?? 0) + 1);
  }
  const entries = counts.entries().toArray();
  const sorted = entries.toSorted(([a], [b]) => (ascending ? a - b : b - a));
  const picked = sorted.slice(0, 2).map(([k]) => k);
  const product = picked.reduce((acc, x) => acc * x, 1);
  return { entries, picked, product, sorted };
}
";

#[test]
fn part1_exact_inferred_signatures_and_zero_any() {
    let sig_src = "\
export const nonEmpty = (line) => line !== '';
export const trimLine = (line) => line.trim();
export function isOne(x) { return x === 'one'; }
export function checkIfString(x) {
  if (x === 'one') {
    return 1;
  }
  return x;
}
";
    let (diags, stats) = check_single("/mc1.mjs", FileKind::Js, sig_src, CheckOptions::default());
    assert!(errors_of(&diags).is_empty(), "got: {diags:?}");
    assert!(
        !diags.iter().any(|d| d.code == "impossible-comparison"),
        "unexpected impossible-comparison warning: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    assert_eq!(
        explain_type_at("/mc1.mjs", FileKind::Js, sig_src, 1, 14),
        "(line: T1) => boolean"
    );
    assert_eq!(
        explain_type_at("/mc1.mjs", FileKind::Js, sig_src, 2, 14),
        "(line: { trim: () => T1 }) => T1"
    );
    assert_eq!(
        explain_type_at("/mc1.mjs", FileKind::Js, sig_src, 3, 17),
        "(x: T1) => boolean"
    );
    let check_sig = explain_type_at("/mc1.mjs", FileKind::Js, sig_src, 4, 17);
    assert!(
        check_sig == "(x: T1) => T1 | 1" || check_sig == "(x: T1) => 1 | T1",
        "unexpected checkIfString signature: {check_sig}"
    );

    let (sd, ss) = check_single(
        "/mc_solve.mjs",
        FileKind::Js,
        SOLVE_SRC,
        CheckOptions::default(),
    );
    assert!(errors_of(&sd).is_empty(), "got: {sd:?}");
    assert_eq!(ss.any, 0);
    let solve_sig = explain_type_at("/mc_solve.mjs", FileKind::Js, SOLVE_SRC, 1, 17);
    assert!(
        solve_sig.contains("split: (arg0: \"\\n\")")
            && solve_sig.contains("map:")
            && solve_sig.contains("filter:")
            && solve_sig.contains("ascending?: boolean"),
        "unexpected solve signature: {solve_sig}"
    );
}

#[test]
fn part2_valid_end_to_end_and_v8_total_equality_soundness() {
    let valid_src = format!(
        "{SOLVE_SRC}
export const p1 = solve('10\\n 20 \\n\\n30\\n20').product;
export const p2 = solve('10\\n20\\n30', {{ ascending: true }}).picked;

class FilteredLines {{
  constructor(items) {{ this.items = items; }}
  [Symbol.iterator]() {{ return this.items[Symbol.iterator](); }}
}}
class LineStream {{
  constructor(items) {{ this.items = items; }}
  map(cb) {{ return new LineStream(this.items.map(cb)); }}
  filter(cb) {{ return new FilteredLines(this.items.filter(cb)); }}
}}
class LineSource {{
  split(sep) {{
    return new LineStream(['1', ' 2 ', '', '2'].join('\\n').split(sep));
  }}
}}
export const p3 = solve(new LineSource()).product;
export const p4 = solve({{ split: () => [{{ trim: () => 123 }}, {{ trim: () => 456 }}, {{ trim: () => 789 }}] }}).product;

export function isOne(x) {{ return x === 'one'; }}
export function checkIfString(x) {{
  if (x === 'one') return 1;
  return x;
}}
export function checkIfString2(x) {{
  const is1 = x === 'one';
  if (is1) return 1;
  return x;
}}
export function checkIfOne(x) {{
  const is1 = x === 'one';
  return is1 ? 1 : 2;
}}
export function viaPredicate(obj) {{
  if (isOne(obj)) return 1;
  return obj;
}}
export const eq1 = isOne(42);
export const eq2 = isOne({{ ok: true }});
export const eq3 = checkIfString('one');
export const eq4 = checkIfString({{ ok: true }});
export const eq5 = checkIfString(false);
export const eq6 = checkIfString2({{ ok: true }});
export const eq7 = checkIfOne(false);
export const eq8 = viaPredicate({{ ok: true }});
export function maybeIter(input, run) {{
  const xs = input.split('\\n');
  if (run) {{
    for (const x of xs) {{
      void x;
    }}
  }}
  return xs;
}}
export const mi = maybeIter({{ split: () => 42 }}, false);
"
    );
    let (diags, stats) = check_single(
        "/mc2.mjs",
        FileKind::Js,
        &valid_src,
        CheckOptions::default(),
    );
    assert!(
        errors_of(&diags).is_empty(),
        "valid end-to-end / V8-sound equality calls must pass, got: {diags:?}"
    );
    assert!(
        !diags.iter().any(|d| d.code == "impossible-comparison"),
        "=== / !== must NEVER emit impossible-comparison on params, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);
}

#[test]
fn part3_negative_v8_typeerror_probes() {
    for (label, call_src) in [
        ("number input", "void solve(123);"),
        ("split returns number", "void solve({ split: () => 42 });"),
        (
            "split returns number[]",
            "void solve({ split: () => [1, 2, 3] });",
        ),
        (
            "map returns number",
            "void solve({ split: () => ({ map: () => 42 }) });",
        ),
        (
            "filter returns number",
            "void solve({ split: () => ({ map: () => ({ filter: () => 42 }) }) });",
        ),
    ] {
        let src = format!("{SOLVE_SRC}\n{call_src}\n");
        let (diags, _) = check_single("/mc3_bad.mjs", FileKind::Js, &src, CheckOptions::default());
        assert!(
            diags
                .iter()
                .any(|d| d.code == "type-mismatch" || d.code == "always-throws"),
            "{label} must fail with type-mismatch or always-throws, got: {diags:?}"
        );
    }

    let leaf_ok = "\
function cleanLines(input) {
  return input.split('\\n').map((line) => line.trim()).filter((line) => line !== '');
}
export const cleaned = cleanLines('a\\nb');
";
    let (ld, ls) = check_single(
        "/mc3_leaf_ok.mjs",
        FileKind::Js,
        leaf_ok,
        CheckOptions::default(),
    );
    assert!(errors_of(&ld).is_empty(), "got: {ld:?}");
    assert_eq!(ls.any, 0);

    let leaf_bad = "\
function cleanLines(input) {
  return input.split('\\n').map((line) => line.trim()).filter((line) => line !== '');
}
void cleanLines({ split: () => [1, 2, 3] });
";
    let (lbd, _) = check_single(
        "/mc3_leaf_bad.mjs",
        FileKind::Js,
        leaf_bad,
        CheckOptions::default(),
    );
    assert!(
        lbd.iter().any(|d| d.code == "type-mismatch"),
        "cleanLines({{ split: () => [1, 2, 3] }}) must fail with type-mismatch, got: {lbd:?}"
    );

    let leaf_bad_filter = "\
function cleanLines(input) {
  return input.split('\\n').map((line) => line.trim()).filter((line) => line !== '');
}
void cleanLines({ split: () => ({ map: () => 42 }) });
";
    let (lbfd, _) = check_single(
        "/mc3_leaf_bad2.mjs",
        FileKind::Js,
        leaf_bad_filter,
        CheckOptions::default(),
    );
    assert!(
        lbfd.iter().any(|d| d.code == "type-mismatch"),
        "cleanLines({{ split: () => ({{ map: () => 42 }}) }}) must fail with type-mismatch, got: {lbfd:?}"
    );
}

#[test]
fn part4_cross_module_html_importmap_skolem_and_strictness_tiers() {
    let html_ok = "\
<!doctype html>
<html>
<head>
<script type=\"importmap\">
{ \"imports\": { \"solver\": \"./solver.mjs\" } }
</script>
</head>
<body>
<script type=\"module\">
import { solve } from 'solver';
const out = solve('1\\n2\\n3', { ascending: true });
void out.product;
</script>
</body>
</html>
";
    let (hd, hs) = check_project(
        &[
            ("/solver.mjs", FileKind::Js, SOLVE_SRC),
            ("/index.html", FileKind::Html, html_ok),
        ],
        "/index.html",
        CheckOptions::default(),
    );
    assert!(errors_of(&hd).is_empty(), "got: {hd:?}");
    assert_eq!(hs.any, 0);

    let html_bad = "\
<!doctype html>
<html>
<head>
<script type=\"importmap\">
{ \"imports\": { \"solver\": \"./solver.mjs\" } }
</script>
</head>
<body>
<script type=\"module\">
import { solve } from 'solver';
void solve({ split: () => [1, 2, 3] });
</script>
</body>
</html>
";
    let (hbd, _) = check_project(
        &[
            ("/solver.mjs", FileKind::Js, SOLVE_SRC),
            ("/bad.html", FileKind::Html, html_bad),
        ],
        "/bad.html",
        CheckOptions::default(),
    );
    assert!(
        hbd.iter().any(|d| d.code == "type-mismatch"),
        "HTML module solve({{ split: () => [1, 2, 3] }}) must fail with type-mismatch, got: {hbd:?}"
    );

    let esm_bad =
        "import { solve } from './solver.mjs';\nvoid solve({ split: () => [1, 2, 3] });\n";
    let (ebd, _) = check_project(
        &[
            ("/solver.mjs", FileKind::Js, SOLVE_SRC),
            ("/bad.mjs", FileKind::Js, esm_bad),
        ],
        "/bad.mjs",
        CheckOptions::default(),
    );
    assert!(
        ebd.iter().any(|d| d.code == "type-mismatch"),
        "ESM solve({{ split: () => [1, 2, 3] }}) must fail with type-mismatch, got: {ebd:?}"
    );

    for opts in [
        CheckOptions {
            strict_null: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            verify_invariants: true,
            ..CheckOptions::default()
        },
    ] {
        let (td, ts) = check_single("/mc4_tier.mjs", FileKind::Js, SOLVE_SRC, opts);
        assert!(errors_of(&td).is_empty(), "tier failed: {td:?}");
        assert_eq!(ts.any, 0);
    }

    let strict_err = check_single(
        "/mc4_strict.mjs",
        FileKind::Js,
        SOLVE_SRC,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        !errors_of(&strict_err.0).is_empty(),
        "--strict must still flag unannotated parameters on solve"
    );
}
