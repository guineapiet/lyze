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

#[test]
fn destructured_param_default_solve_and_explain_boolean() {
    let src_ok = "\
export function solve(input, { ascending = false } = {}) {
  const nums = input.split('\\n').map((s) => Number(s));
  const counts = new Map();
  for (const n of nums) {
    counts.set(n, (counts.get(n) ?? 0) + 1);
  }
  const entries = counts.entries().toArray();
  const sorted = entries.toSorted(([a], [b]) => (ascending ? a - b : b - a));
  const picked = nums.slice(0, 2);
  const product = picked.reduce((acc, x) => acc * x, 1);
  return { entries, picked, product, sorted };
}
const r1 = solve('1\\n2\\n3');
const r2 = solve('1\\n2\\n3', {});
const r3 = solve('1\\n2\\n3', { ascending: true });
void r1; void r2; void r3;
";
    let (diags, stats) = check_single("/dd1.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "valid solve calls should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let binding_ty = explain_type_at("/dd1.mjs", FileKind::Js, src_ok, 1, 32);
    assert_eq!(
        binding_ty, "boolean",
        "expected Binding ascending to be boolean, got: {binding_ty}"
    );
    let use_ty = explain_type_at("/dd1.mjs", FileKind::Js, src_ok, 8, 50);
    assert_eq!(
        use_ty, "boolean",
        "expected Ident ascending to be boolean, got: {use_ty}"
    );
    let fn_sig = explain_type_at("/dd1.mjs", FileKind::Js, src_ok, 1, 17);
    assert!(
        fn_sig.contains("ascending?: boolean") && !fn_sig.contains("open property"),
        "expected ascending?: boolean in solve signature, got: {fn_sig}"
    );

    let r4_undef = format!(
        "{src_ok}\nconst cond = true;\nexport const d1 = solve('1\\n2', {{ ascending: undefined }});\nexport const d2 = solve('1\\n2', {{ ascending: cond ? true : undefined }});\n"
    );
    let (ud, _) = check_single(
        "/dd1_undef.mjs",
        FileKind::Js,
        &r4_undef,
        CheckOptions::default(),
    );
    assert!(
        errors_of(&ud).is_empty(),
        "solve with ascending: undefined or boolean | undefined must pass, got: {ud:?}"
    );

    for (label, bad_call) in [
        ("numeric opts", "void solve('1\\n2', 123);"),
        ("boolean opts", "void solve('1\\n2', true);"),
    ] {
        let src_bad_prim = format!("{src_ok}\n{bad_call}\n");
        let (bp, _) = check_single(
            "/dd1_bad_prim.mjs",
            FileKind::Js,
            &src_bad_prim,
            CheckOptions::default(),
        );
        assert!(
            bp.iter().any(|d| d.code == "type-mismatch"),
            "{label} passed to all-optional options object must fail with type-mismatch, got: {bp:?}"
        );
    }

    let src_bad_arg = format!("{src_ok}\nvoid solve('1\\n2', {{ ascending: 'yes' }});\n");
    let (bad_arg, _) = check_single(
        "/dd1_bad_arg.mjs",
        FileKind::Js,
        &src_bad_arg,
        CheckOptions::default(),
    );
    assert!(
        bad_arg.iter().any(|d| d.code == "type-mismatch"),
        "solve with ascending: 'yes' must emit type-mismatch, got: {bad_arg:?}"
    );

    let src_bad_body =
        "export function bad({ ascending = false } = {}) { return ascending.toUpperCase(); }\n";
    let (bad_body, _) = check_single(
        "/dd1_bad_body.mjs",
        FileKind::Js,
        src_bad_body,
        CheckOptions::default(),
    );
    assert!(
        bad_body
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "ascending.toUpperCase() must emit property-not-found, got: {bad_body:?}"
    );
}

#[test]
fn destructured_defaults_feature_interaction_matrix() {
    let mixed_src = "export function query(items, { ascending = false, tag } = {}) { void items; return { ascending, tag }; }\n";
    let (md, ms) = check_single(
        "/ddm1.mjs",
        FileKind::Js,
        mixed_src,
        CheckOptions::default(),
    );
    assert!(errors_of(&md).is_empty(), "got: {md:?}");
    assert_eq!(ms.any, 0);
    let mixed_sig = explain_type_at("/ddm1.mjs", FileKind::Js, mixed_src, 1, 17);
    assert!(
        mixed_sig.contains("ascending?: boolean")
            && mixed_sig.contains("tag: T")
            && !mixed_sig.contains("open property"),
        "unexpected mixed destructured signature: {mixed_sig}"
    );

    let nested_src = "export function cfg({ sort: { ascending = false } = {} } = {}) { return !ascending; }\nvoid cfg();\nvoid cfg({});\nvoid cfg({ sort: { ascending: true } });\n";
    let (nd, ns) = check_single(
        "/ddm2.mjs",
        FileKind::Js,
        nested_src,
        CheckOptions::default(),
    );
    assert!(errors_of(&nd).is_empty(), "got: {nd:?}");
    assert_eq!(ns.any, 0);
    let nested_sig = explain_type_at("/ddm2.mjs", FileKind::Js, nested_src, 1, 17);
    assert!(
        nested_sig.contains("ascending?: boolean") && !nested_sig.contains("open property"),
        "unexpected nested destructured signature: {nested_sig}"
    );

    let arr_src = "export function pair([limit = 10, label] = []) { return { limit, label }; }\nvoid pair();\nvoid pair([5, 'ok']);\n";
    let (ad, as_) = check_single("/ddm3.mjs", FileKind::Js, arr_src, CheckOptions::default());
    assert!(errors_of(&ad).is_empty(), "got: {ad:?}");
    assert_eq!(as_.any, 0);
    let limit_ty = explain_type_at("/ddm3.mjs", FileKind::Js, arr_src, 1, 23);
    assert_eq!(
        limit_ty, "number",
        "expected limit: number, got: {limit_ty}"
    );

    let local_src = "const { ascending = false } = {};\nconst ok = !ascending;\nvoid ok;\n";
    let (ld, ls) = check_single(
        "/ddm4.mjs",
        FileKind::Js,
        local_src,
        CheckOptions::default(),
    );
    assert!(errors_of(&ld).is_empty(), "got: {ld:?}");
    assert_eq!(ls.any, 0);
    let local_ty = explain_type_at("/ddm4.mjs", FileKind::Js, local_src, 1, 9);
    assert_eq!(
        local_ty, "boolean",
        "expected local destructured ascending: boolean, got: {local_ty}"
    );

    let jsdoc_ok = "/** @param {{ ascending?: boolean | \"auto\" }} [opts] */\nexport function f({ ascending = false } = {}) { return ascending; }\nvoid f();\nvoid f({ ascending: 'auto' });\n";
    let (jd, js) = check_single("/ddm5.mjs", FileKind::Js, jsdoc_ok, CheckOptions::default());
    assert!(errors_of(&jd).is_empty(), "got: {jd:?}");
    assert_eq!(js.any, 0);
    let jsdoc_asc = explain_type_at("/ddm5.mjs", FileKind::Js, jsdoc_ok, 2, 21);
    assert!(
        jsdoc_asc.contains("boolean")
            && jsdoc_asc.contains("\"auto\"")
            && !jsdoc_asc.contains("open property"),
        "expected boolean | \"auto\" without open property, got: {jsdoc_asc}"
    );

    let jsdoc_bad = "/** @param {{ ascending?: number }} [opts] */\nexport function f({ ascending = false } = {}) { return ascending; }\n";
    let (jbd, _) = check_single(
        "/ddm6.mjs",
        FileKind::Js,
        jsdoc_bad,
        CheckOptions::default(),
    );
    assert!(
        jbd.iter().any(|d| d.code == "type-mismatch"),
        "mismatched JSDoc default false vs number must fail, got: {jbd:?}"
    );

    let strict_src = "export function f({ ascending = false } = {}) { return !ascending; }\n";
    let (sd, ss) = check_single(
        "/ddm7.mjs",
        FileKind::Js,
        strict_src,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors_of(&sd).is_empty(),
        "strict mode should pass, got: {sd:?}"
    );
    assert_eq!(ss.any, 0);
}

#[test]
fn jsdoc_positional_params_with_ast_rest_forwarding() {
    let src_ok = "\
/**
 * @param {string} name
 * @param {number | null} [width=null]
 * @param {number | null} [height=null]
 * @param {object} [options={}]
 * @param {boolean} [options.autoUpdate=true]
 */
function target(name, width = null, height = null, options = {}) {
  return { name, width, height, options };
}
/**
 * @param {string} name
 * @param {number | null} [width=null]
 * @param {number | null} [height=null]
 * @param {object} [options={}]
 * @param {boolean} [options.autoUpdate=true]
 */
export const wrap = (name, ...params) => target(name, ...params);
const r1 = wrap('a', 512, 512);
const r2 = wrap('a', null, null, { autoUpdate: false });
void r1; void r2;
";
    let (diags, stats) = check_single(
        "/rest_doc.mjs",
        FileKind::Js,
        src_ok,
        CheckOptions::default(),
    );
    assert!(
        errors_of(&diags).is_empty(),
        "valid wrap calls should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let wrap_sig = explain_type_at("/rest_doc.mjs", FileKind::Js, src_ok, 18, 14);
    assert!(
        wrap_sig.contains("name: string")
            && wrap_sig.contains("width?: number | null")
            && wrap_sig.contains("height?: number | null")
            && wrap_sig.contains("options?: { autoUpdate?: boolean"),
        "expected positional JSDoc params on rest-forwarded wrap, got: {wrap_sig}"
    );

    for (label, bad_call) in [
        ("primitive options", "void wrap('a', 512, 512, 999);"),
        ("bad width", "void wrap('a', 'bad-width', 512);"),
    ] {
        let src_bad = format!("{src_ok}\n{bad_call}\n");
        let (bd, _) = check_single(
            "/rest_doc_bad.mjs",
            FileKind::Js,
            &src_bad,
            CheckOptions::default(),
        );
        assert!(
            bd.iter().any(|d| d.code == "type-mismatch"),
            "{label} must emit type-mismatch, got: {bd:?}"
        );
    }
}
