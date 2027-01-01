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

#[test]
fn skolem_rigidity_across_property_destructuring_and_local_alias() {
    let src_ok = "\
/** @template T @param {{ fn: (prev?: T) => T }} opts @returns {T} */
export function runOpts(opts) {
  let v = undefined;
  const f = opts.fn;
  return f(v);
}
/** @template T @param {{ fn: (prev?: T) => T }} opts @returns {T} */
export function runDestruct({ fn }) {
  let v = undefined;
  return fn(v);
}
const a = runOpts({ fn: () => 'ok' }).toUpperCase();
const b = runDestruct({ fn: () => 'hi' }).toUpperCase();
void a; void b;
";
    let (diags, stats) = check_single("/sr1.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "valid runOpts/runDestruct should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    for (label, bad_src) in [
        (
            "badOpts",
            "/** @template T @param {{ fn: (x: T) => T }} opts @returns {T} */\nexport function badOpts(opts) { return opts.fn(123); }\n",
        ),
        (
            "badDestruct",
            "/** @template T @param {{ fn: (x: T) => T }} opts @returns {T} */\nexport function badDestruct({ fn }) { return fn(123); }\n",
        ),
        (
            "badAlias",
            "/** @template T @param {(x: T) => T} fn @returns {T} */\nexport function badAlias(fn) { const f = fn; return f(123); }\n",
        ),
    ] {
        let (bd, _) = check_single(
            "/sr1_bad.mjs",
            FileKind::Js,
            bad_src,
            CheckOptions::default(),
        );
        assert!(
            !errors_of(&bd).is_empty(),
            "{label} must emit at least one error on rigid skolem violation, got: {bd:?}"
        );
    }
}

#[test]
fn single_line_jsdoc_preserves_at_signs_inside_braces_and_quotes() {
    let mod_src = "/** @typedef {{ id: number }} Item */\nexport const ready = true;\n";
    let use_ok = "\
/** @param {import('./@scope/mod.js').Item} x @param {{ role: \"@admin\" }} y @returns {number} */
export function checkAdmin(x, y) {
  void y.role;
  return x.id;
}
const n = checkAdmin({ id: 7 }, { role: '@admin' }).toFixed(0);
void n;
";
    let (diags, stats) = check_project(
        &[
            ("/@scope/mod.js", FileKind::Js, mod_src),
            ("/use.mjs", FileKind::Js, use_ok),
        ],
        "/use.mjs",
        CheckOptions::default(),
    );
    assert!(
        errors_of(&diags).is_empty(),
        "valid @scope/@admin single-line JSDoc should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let sig = {
        let mut db = RootDatabase::default();
        db.set_file(
            PathBuf::from("/@scope/mod.js"),
            FileKind::Js,
            mod_src,
            Durability::LOW,
        );
        let sf = db.set_file(
            PathBuf::from("/use.mjs"),
            FileKind::Js,
            use_ok,
            Durability::LOW,
        );
        explain_file(&db, sf, Some((2, 17)), CheckOptions::default())
            .point
            .map(|p| p.flow_type)
            .unwrap_or_default()
    };
    assert!(
        sig.contains("id: number") && sig.contains("\"@admin\"") && sig.contains("=> number"),
        "expected exact checkAdmin signature with @admin literal, got: {sig}"
    );

    for (label, bad_call) in [
        ("bad id", "checkAdmin({ id: 'bad' }, { role: '@admin' });"),
        ("bad role", "checkAdmin({ id: 1 }, { role: '@guest' });"),
    ] {
        let use_bad = format!(
            "/** @param {{import('./@scope/mod.js').Item}} x @param {{{{ role: \"@admin\" }}}} y @returns {{number}} */\nexport function checkAdmin(x, y) {{ void y.role; return x.id; }}\n{bad_call}\n"
        );
        let (bd, _) = check_project(
            &[
                ("/@scope/mod.js", FileKind::Js, mod_src),
                ("/use_bad.mjs", FileKind::Js, &use_bad),
            ],
            "/use_bad.mjs",
            CheckOptions::default(),
        );
        assert!(
            bd.iter().any(|d| d.code == "type-mismatch"),
            "{label} must emit type-mismatch, got: {bd:?}"
        );
    }
}

#[test]
fn connected_row_projection_vs_non_projection_input_demand() {
    let src_ok = "\
export const getLen = (s) => s.length;
export function touchSpan(node) {
  const k = node.span;
  void k;
  return 1;
}
const n = getLen('abc').toFixed(0);
const s = getLen({ length: 'custom' }).toUpperCase();
const t = touchSpan({ span: 'anything' });
void n; void s; void t;
";
    let (diags, stats) = check_single("/sr3.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "valid row projection and non-projection should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let len_sig = explain_type_at("/sr3.mjs", FileKind::Js, src_ok, 1, 14);
    assert_eq!(
        len_sig, "(s: { length: T1 }) => T1",
        "unexpected getLen signature: {len_sig}"
    );
    let touch_sig = explain_type_at("/sr3.mjs", FileKind::Js, src_ok, 2, 17);
    assert!(
        !touch_sig.contains("T1"),
        "non-projection touchSpan must not leak unbound T1, got: {touch_sig}"
    );

    let src_bad = "\
export const getLen = (s) => s.length;
void getLen('abc').toUpperCase();
";
    let (bd, _) = check_single(
        "/sr3_bad.mjs",
        FileKind::Js,
        src_bad,
        CheckOptions::default(),
    );
    assert!(
        bd.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "getLen('abc').toUpperCase() must fail with property-not-found, got: {bd:?}"
    );
}

#[test]
fn reflect_get_and_recursive_generic_call_inside_template_fn() {
    let src_ok = "\
/** @template U @param {U} x @returns {U} */
function identity(x) { return x; }
/** @template T
 * @param {object} obj
 * @param {string | symbol} key
 * @param {T} val
 */
export function readAndWrap(obj, key, val) {
  const got = Reflect.get(obj, key);
  const num = identity(123).toFixed(0);
  const same = identity(val);
  void got; void num;
  return same;
}
const out = readAndWrap({ a: 1 }, 'a', 'ok').toUpperCase();
void out;
";
    let (diags, stats) = check_single("/sr4.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "Reflect.get and generic identity inside @template T should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let src_bad = "\
/** @template U @param {U} x @returns {U} */
function identity(x) { return x; }
/** @template T
 * @param {object} obj
 * @param {string | symbol} key
 * @param {T} val
 */
export function badInsideTemplate(obj, key, val) {
  void Reflect.get(obj, key);
  void identity(123).toUpperCase();
  return val;
}
";
    let (bd, _) = check_single(
        "/sr4_bad.mjs",
        FileKind::Js,
        src_bad,
        CheckOptions::default(),
    );
    assert!(
        bd.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "identity(123).toUpperCase() inside @template T must fail with property-not-found, got: {bd:?}"
    );
}
