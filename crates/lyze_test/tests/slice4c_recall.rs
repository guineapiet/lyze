use std::path::PathBuf;

use lyze_check::{CheckOptions, Severity, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_js(src: &str, options: CheckOptions) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/main.js"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    check_file_with_options(&db, file, options)
}

fn check_multi_js(
    files: &[(&str, &str)],
    entry: &str,
    options: CheckOptions,
) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let mut entry_file = None;
    for &(path, src) in files {
        let f = db.set_file(PathBuf::from(path), FileKind::Js, src, Durability::LOW);
        if path == entry {
            entry_file = Some(f);
        }
    }
    check_file_with_options(&db, entry_file.unwrap(), options)
}

fn check_multi_html(
    files: &[(&str, FileKind, &str)],
    entry: &str,
    options: CheckOptions,
) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let mut entry_file = None;
    for &(path, kind, src) in files {
        let f = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
        if path == entry {
            entry_file = Some(f);
        }
    }
    check_file_with_options(&db, entry_file.unwrap(), options)
}

fn error_codes(diags: &[lyze_check::Diagnostic]) -> Vec<&'static str> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code)
        .collect()
}

fn strict_null_opts() -> CheckOptions {
    CheckOptions {
        strict_null: true,
        ..CheckOptions::default()
    }
}

fn strict_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        ..CheckOptions::default()
    }
}

#[test]
fn map_has_access_path_narrows_get_in_strict_null() {
    let valid = r#"
/**
 * @param {Map<string, { name: string }>} cache
 * @param {{ id: string }} item
 */
function lookup(cache, item) {
    if (cache.has(item.id)) {
        return cache.get(item.id).name;
    }
    return "";
}
"#;
    assert!(
        error_codes(&check_js(valid, strict_null_opts())).is_empty(),
        "{:?}",
        check_js(valid, strict_null_opts())
    );
    assert!(
        error_codes(&check_js(valid, strict_opts())).is_empty(),
        "{:?}",
        check_js(valid, strict_opts())
    );

    let unguarded = r#"
/**
 * @param {Map<string, { name: string }>} cache
 * @param {{ id: string }} item
 */
function lookup(cache, item) {
    return cache.get(item.id).name;
}
"#;
    assert!(
        error_codes(&check_js(unguarded, strict_null_opts())).contains(&"nullable-access"),
        "{:?}",
        check_js(unguarded, strict_null_opts())
    );

    let deleted = r#"
/**
 * @param {Map<string, { name: string }>} cache
 * @param {{ id: string }} item
 */
function lookup(cache, item) {
    if (cache.has(item.id)) {
        cache.delete(item.id);
        return cache.get(item.id).name;
    }
    return "";
}
"#;
    assert!(
        error_codes(&check_js(deleted, strict_null_opts())).contains(&"nullable-access"),
        "{:?}",
        check_js(deleted, strict_null_opts())
    );
}

#[test]
fn sacred_jsdoc_param_arity_preserved() {
    let bad = r#"
class Doc {
    /**
     * @param {number} index
     * @param {string} text
     */
    insertText(index, text) {
        if (text) {
            return index + text.length;
        }
        return index;
    }
}
const doc = new Doc();
doc.insertText(0);
"#;
    assert!(
        error_codes(&check_js(bad, CheckOptions::default())).contains(&"wrong-arity"),
        "{:?}",
        check_js(bad, CheckOptions::default())
    );

    let bad_unused_param = r#"
/** @param {unknown} input */
function parse(input) {
    return input;
}
parse();
"#;
    assert!(
        error_codes(&check_js(bad_unused_param, CheckOptions::default())).contains(&"wrong-arity"),
        "{:?}",
        check_js(bad_unused_param, CheckOptions::default())
    );

    let ok_optional = r#"
/**
 * @param {number} index
 * @param {string} [text]
 */
function insert(index, text) {
    return text ? index + text.length : index;
}
insert(0);
"#;
    assert!(
        error_codes(&check_js(ok_optional, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok_optional, CheckOptions::default())
    );
}

#[test]
fn pure_js_assert_guard_helper_in_strict() {
    let src = r#"
function assertString(v) {
    if (typeof v !== "string") {
        throw new TypeError("expected string");
    }
}
/** @param {unknown} raw */
function use(raw) {
    assertString(raw);
    return raw.toUpperCase();
}
"#;
    let diags = check_js(src, strict_opts());
    assert!(error_codes(&diags).is_empty(), "{diags:?}");
}

#[test]
fn object_freeze_prevents_extension_across_modules() {
    let diags = check_multi_js(
        &[
            (
                "/test/phases.js",
                "export const HOOK_PHASES = Object.freeze({ INIT: 'init', RUN: 'run' });\n",
            ),
            (
                "/test/main.js",
                "import { HOOK_PHASES } from './phases.js';\nHOOK_PHASES.NEW_PHASE = 'bad';\n",
            ),
        ],
        "/test/main.js",
        CheckOptions::default(),
    );
    assert!(
        error_codes(&diags).contains(&"readonly-assign"),
        "{diags:?}"
    );

    let ok_read = check_multi_js(
        &[
            (
                "/test/phases.js",
                "export const HOOK_PHASES = Object.freeze({ INIT: 'init', RUN: 'run' });\n",
            ),
            (
                "/test/main.js",
                "import { HOOK_PHASES } from './phases.js';\nconst x = HOOK_PHASES.INIT;\n",
            ),
        ],
        "/test/main.js",
        CheckOptions::default(),
    );
    assert!(error_codes(&ok_read).is_empty(), "{ok_read:?}");
}

#[test]
fn fn_call_and_apply_check_arguments() {
    let bad_call = r#"
/** @param {number} n @returns {string} */
function encodeVLQ(n) {
    return String(n);
}
encodeVLQ.call(null, "bad");
"#;
    assert!(
        error_codes(&check_js(bad_call, CheckOptions::default())).contains(&"type-mismatch"),
        "{:?}",
        check_js(bad_call, CheckOptions::default())
    );

    let bad_apply = r#"
/** @param {number} n @returns {string} */
function encodeVLQ(n) {
    return String(n);
}
encodeVLQ.apply(null, ["bad"]);
"#;
    assert!(
        error_codes(&check_js(bad_apply, CheckOptions::default())).contains(&"type-mismatch"),
        "{:?}",
        check_js(bad_apply, CheckOptions::default())
    );

    let ok = r#"
/** @param {number} n @returns {string} */
function encodeVLQ(n) {
    return String(n);
}
const a = encodeVLQ.call(null, 42);
const b = encodeVLQ.apply(null, [42]);
"#;
    assert!(
        error_codes(&check_js(ok, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok, CheckOptions::default())
    );
}

#[test]
fn typed_stdlib_property_assignment_checks() {
    let bad_enum = r#"
const ctx = new AudioContext();
const osc = ctx.createOscillator();
osc.type = "super-saw";
"#;
    assert!(
        error_codes(&check_js(bad_enum, CheckOptions::default())).contains(&"type-mismatch"),
        "{:?}",
        check_js(bad_enum, CheckOptions::default())
    );

    let bad_num = r#"
const ctx = new AudioContext();
const analyser = ctx.createAnalyser();
analyser.fftSize = "1024";
"#;
    assert!(
        error_codes(&check_js(bad_num, CheckOptions::default())).contains(&"type-mismatch"),
        "{:?}",
        check_js(bad_num, CheckOptions::default())
    );

    let ok = r#"
const ctx = new AudioContext();
const osc = ctx.createOscillator();
osc.type = "sawtooth";
const analyser = ctx.createAnalyser();
analyser.fftSize = 1024;
"#;
    assert!(
        error_codes(&check_js(ok, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok, CheckOptions::default())
    );
}

#[test]
fn class_static_block_checks_compound_assign() {
    let bad = r#"
class SynthBox {
    static count = 0;
    static {
        SynthBox.count += "oops";
    }
}
"#;
    assert!(
        error_codes(&check_js(bad, CheckOptions::default())).contains(&"type-mismatch"),
        "{:?}",
        check_js(bad, CheckOptions::default())
    );

    let ok = r#"
class SynthBox {
    static count = 0;
    static {
        SynthBox.count += 1;
    }
}
"#;
    assert!(
        error_codes(&check_js(ok, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok, CheckOptions::default())
    );
}

#[test]
fn for_of_non_iterable_primitive_detected() {
    let bad = r#"
async function run() {
    for await (const x of 123) {
        console.log(x);
    }
}
"#;
    assert!(
        error_codes(&check_js(bad, CheckOptions::default())).contains(&"type-mismatch"),
        "{:?}",
        check_js(bad, CheckOptions::default())
    );

    let ok = r#"
function run() {
    for (const x of [1, 2, 3]) {
        console.log(x);
    }
}
"#;
    assert!(
        error_codes(&check_js(ok, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok, CheckOptions::default())
    );
}

#[test]
fn weak_collections_and_proxy_reject_primitives() {
    let bad = r#"
const wm = new WeakMap();
wm.set("bad", 1);
const ws = new WeakSet();
ws.add(42);
const wr = new WeakRef("bad");
const p = new Proxy("target", {});
"#;
    let diags = check_js(bad, CheckOptions::default());
    let mismatches = error_codes(&diags)
        .into_iter()
        .filter(|&c| c == "type-mismatch")
        .count();
    assert!(mismatches >= 4, "{diags:?}");

    let ok = r#"
const k = {};
const wm = new WeakMap();
wm.set(k, 1);
const ws = new WeakSet();
ws.add(k);
const wr = new WeakRef(k);
const p = new Proxy(k, {});
"#;
    assert!(
        error_codes(&check_js(ok, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok, CheckOptions::default())
    );
}

#[test]
fn es6_class_unknown_method_and_typo_in_default_mode() {
    let bad = r#"
class ShaderGraph {
    constructor() {
        this.length = 0;
    }
    compile() {
        return true;
    }
}
const g = new ShaderGraph();
g.nonExistentMethod(42);
const n = g.lengh;
"#;
    let diags = check_js(bad, CheckOptions::default());
    let not_found = error_codes(&diags)
        .into_iter()
        .filter(|&c| c == "property-not-found")
        .count();
    assert_eq!(not_found, 2, "{diags:?}");

    let ok = r#"
class ShaderGraph {
    constructor() {
        this.length = 0;
    }
    compile() {
        return true;
    }
}
const g = new ShaderGraph();
g.compile();
const n = g.length;
"#;
    assert!(
        error_codes(&check_js(ok, CheckOptions::default())).is_empty(),
        "{:?}",
        check_js(ok, CheckOptions::default())
    );

    let typo_with_stdlib_base = r#"
class CollabDoc extends EventTarget {
    getText() {
        return "";
    }
    get length() {
        return 0;
    }
}
const doc = new CollabDoc();
doc.getTxt();
const l = doc.lengh;
"#;
    let typo_diags = check_js(typo_with_stdlib_base, CheckOptions::default());
    let typo_hits: Vec<_> = typo_diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "property-not-found")
        .collect();
    assert_eq!(typo_hits.len(), 2, "{typo_diags:?}");
    for hit in typo_hits {
        assert!(
            hit.help
                .as_deref()
                .is_some_and(|h| h.contains("Did you mean")),
            "{hit:?}"
        );
    }
}

#[test]
fn html_external_defer_iife_window_globals_harvested() {
    let diags = check_multi_html(
        &[
            (
                "/test/telemetry.js",
                FileKind::Js,
                "(function(g) {\n  g.TELEMETRY = { track(name) { return name; } };\n})(window);\n",
            ),
            (
                "/test/index.html",
                FileKind::Html,
                "<!doctype html><html><head><script defer src=\"./telemetry.js\"></script></head><body><script type=\"module\">window.TELEMETRY.track(\"boot\");</script></body></html>",
            ),
        ],
        "/test/index.html",
        CheckOptions::default(),
    );
    assert!(error_codes(&diags).is_empty(), "{diags:?}");
}
