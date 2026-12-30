use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::{TextSpan, unit_hir};
use lyze_ide::{code_actions, diagnostics, hover, signature_help};
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn check_js(src: &str, strict: bool) -> Vec<lyze_types::TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d8.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts).diagnostics
}

fn check_js_full(src: &str, strict: bool) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d8.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let opts = CheckOptions {
        strict,
        ..CheckOptions::default()
    };
    check_file_with_options(&db, file, opts)
}

#[test]
fn d8_ctor_explicit_type_not_collapsed_by_preseed() {
    let src = r#"
/** @typedef {"closed" | "open" | "half-open"} CircuitStateValue */
const CircuitState = {
    CLOSED: /** @type {"closed"} */ ("closed"),
    OPEN: /** @type {"open"} */ ("open"),
    HALF_OPEN: /** @type {"half-open"} */ ("half-open"),
};
class Breaker {
    constructor() {
        /** @private @type {CircuitStateValue} */
        this._state = CircuitState.CLOSED;
    }
    /** @returns {CircuitStateValue} */
    getState() {
        return this._state;
    }
}
const b = new Breaker();
/** @type {CircuitStateValue} */
const s = b.getState();
console.log(s);
"#;
    let diags = check_js(src, true);
    let mismatches: Vec<_> = diags
        .iter()
        .filter(|d| d.code == TypeDiagCode::TypeMismatch)
        .collect();
    assert!(
        mismatches.is_empty(),
        "expected no TypeMismatch with explicit @type on this._state, got: {mismatches:?}"
    );
}

#[test]
fn d8_object_literal_explicit_cast_preserves_literal() {
    let src = r#"
/** @typedef {{ status: "fulfilled", value: number } | { status: "rejected", reason: string }} Outcome */
/** @returns {Outcome} */
function ok() {
    return { status: /** @type {"fulfilled"} */ ("fulfilled"), value: 42 };
}
console.log(ok());
"#;
    let diags = check_js(src, true);
    let mismatches: Vec<_> = diags
        .iter()
        .filter(|d| d.code == TypeDiagCode::TypeMismatch)
        .collect();
    assert!(
        mismatches.is_empty(),
        "expected literal cast inside object literal to be preserved, got: {mismatches:?}"
    );
}

#[test]
fn d8_uncontextualized_object_method_this_open_in_default_closed_in_strict() {
    let src = r#"
function register(plugin) {
    return plugin;
}
register({
    renderer: {
        heading(tokens) {
            return this.parser.parseInline(tokens);
        }
    }
});
"#;
    let default_diags = check_js(src, false);
    assert!(
        !default_diags
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound && d.message.contains("parser")),
        "default mode should treat uncontextualized object method `this` as open, got: {default_diags:?}"
    );
    let strict_diags = check_js(src, true);
    assert!(
        strict_diags
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound && d.message.contains("parser")),
        "strict mode should report PropertyNotFound on uncontextualized object method `this.parser`, got: {strict_diags:?}"
    );
}

#[test]
fn d8_optional_chain_else_does_not_over_narrow() {
    let src = r#"
/** @param {{ prop: boolean } | undefined} x */
function check(x) {
    if (x?.prop) {
        return x.prop;
    } else {
        /** @type {{ prop: boolean } | undefined} */
        const still = x;
        return still;
    }
}
console.log(check({ prop: false }));
"#;
    let diags = check_js(src, true);
    let mismatches: Vec<_> = diags
        .iter()
        .filter(|d| d.code == TypeDiagCode::TypeMismatch)
        .collect();
    assert!(
        mismatches.is_empty(),
        "else branch of `if (x?.prop)` must not over-narrow x away from {{ prop: boolean }}, got: {mismatches:?}"
    );
    let src_bad = r#"
/** @param {{ prop: boolean } | undefined} x */
function bad(x) {
    if (x?.prop) {
        return x.prop;
    } else {
        return x.prop;
    }
}
console.log(bad({ prop: false }));
"#;
    let bad_diags = check_js(src_bad, true);
    assert!(
        bad_diags
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "else branch of `if (x?.prop)` must still warn that x may be undefined, got: {bad_diags:?}"
    );
}

#[test]
fn d8_equality_early_return_does_not_collapse_to_never() {
    let src = r#"
/** @param {number} a @param {number} b */
function addDiff(a, b) {
    if (a === b) return 0;
    return a + b;
}
console.log(addDiff(1, 2));
"#;
    let diags = check_js(src, true);
    assert!(
        diags.is_empty(),
        "expected no diagnostics for `if (a === b) return; a + b;`, got: {diags:?}"
    );
}

#[test]
fn d8_instanceof_or_else_negation_preserves_wide_type() {
    let src = r#"
class A { a = 1; }
class B { b = 2; }
class C { c = 3; }
/** @param {A | B | C} x */
function handle(x) {
    if (x instanceof A || x instanceof B) {
        return 1;
    } else {
        return x.c;
    }
}
console.log(handle(new C()));
"#;
    let diags = check_js(src, true);
    assert!(
        diags.is_empty(),
        "expected `!(x instanceof A || x instanceof B)` to narrow to C cleanly, got: {diags:?}"
    );
}

#[test]
fn d8_instanceof_or_else_with_unknown_does_not_collapse_to_never() {
    let src = r#"
class A {}
class B {}
/** @param {unknown} x */
function handle(x) {
    if (x instanceof A || x instanceof B) {
        return 1;
    } else {
        /** @type {unknown} */
        const rest = x;
        return rest;
    }
}
console.log(handle(42));
"#;
    let diags = check_js(src, true);
    assert!(
        diags.is_empty(),
        "expected no diagnostics when negating instanceof union on unknown, got: {diags:?}"
    );
}

#[test]
fn d8_assert_equal_null_does_not_narrow_non_nullish() {
    let src = r#"
import assert from "node:assert";
/** @param {string | null} x */
function checkNull(x) {
    assert.equal(x, null);
    return x.length;
}
console.log(checkNull(null));
"#;
    let diags = check_js(src, true);
    assert!(
        diags.iter().any(|d| d.code == TypeDiagCode::NullableAccess),
        "assert.equal(x, null) must NOT falsely narrow x to non-nullish, got: {diags:?}"
    );
}

#[test]
fn d8_malformed_unclosed_script_tag_no_panic() {
    let html = "<!doctype html><html><body><script type=\"module\">const x = foo.";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/unclosed.html"),
        FileKind::Html,
        Arc::from(html),
        Durability::LOW,
    );
    let _ = diagnostics(&db, file, CheckOptions::default());
    for off in [0, 30, html.len() as u32] {
        let _ = hover(&db, file, off);
        let _ = signature_help(&db, file, off);
        let _ = code_actions(&db, file, TextSpan::new(off, off), CheckOptions::default());
    }
}

#[test]
fn d8_malformed_unclosed_member_call_eof_no_panic() {
    let src =
        "const state = { dungeon: { findPath(a, b) { return a + b; } } };\nstate.dungeon.findPath(";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/eof_call.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let _ = diagnostics(&db, file, CheckOptions::default());
    let eof = src.len() as u32;
    let _ = hover(&db, file, eof);
    let _ = signature_help(&db, file, eof);
    let _ = code_actions(&db, file, TextSpan::new(eof, eof), CheckOptions::default());
}

#[test]
fn d8_emoji_utf8_offsets_in_js_code_actions() {
    let src = "/** @param {{ prop: number } | null} maybe */\nfunction f(maybe) {\n  const emoji = \"🚀🎉\";\n  return emoji + String(maybe.prop);\n}\nconsole.log(f(null));\n";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/emoji.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let diags = diagnostics(&db, file, opts);
    let nullable = diags
        .iter()
        .find(|d| d.code == "nullable-access")
        .expect("expected nullable-access diagnostic");
    let actions = code_actions(&db, file, nullable.span, opts);
    for act in &actions {
        for edit in &act.edits {
            let s = edit.span.start as usize;
            let e = edit.span.end as usize;
            assert!(
                src.is_char_boundary(s) && src.is_char_boundary(e) && s <= e && e <= src.len(),
                "invalid UTF-8 edit span {s}..{e} in action `{}`",
                act.title
            );
            let mut patched = src.to_string();
            patched.replace_range(s..e, &edit.new_text);
            assert!(patched.contains("emoji"));
        }
    }
}

#[test]
fn d8_emoji_utf8_offsets_in_html_code_actions() {
    let html = "<p>Hello 🚀🎉</p>\n<script>\nconst unusedRocket = \"🚀\";\n/** @param {{ prop: number } | null} maybe */\nfunction g(maybe) { return maybe.prop; }\nconsole.log(g(null));\n</script>\n";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/emoji.html"),
        FileKind::Html,
        Arc::from(html),
        Durability::LOW,
    );
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let diags = diagnostics(&db, file, opts);
    assert!(!diags.is_empty(), "expected diagnostics in emoji.html");
    for d in &diags {
        let s = d.span.start as usize;
        let e = d.span.end as usize;
        assert!(
            html.is_char_boundary(s) && html.is_char_boundary(e) && s <= e && e <= html.len(),
            "invalid UTF-8 diagnostic span {s}..{e} for `{}`",
            d.code
        );
        let actions = code_actions(&db, file, d.span, opts);
        for act in &actions {
            for edit in &act.edits {
                let es = edit.span.start as usize;
                let ee = edit.span.end as usize;
                assert!(
                    html.is_char_boundary(es)
                        && html.is_char_boundary(ee)
                        && es <= ee
                        && ee <= html.len(),
                    "invalid UTF-8 edit span {es}..{ee} in action `{}`",
                    act.title
                );
            }
        }
    }
}

#[test]
fn d8_cyclic_typedef_and_cyclic_dts_reexport_terminate() {
    let src = r#"
/** @typedef {Bad | { next: Bad }} Bad */
/** @param {Bad} b */
function walk(b) {
    return b;
}
console.log(walk({ next: 1 }));
"#;
    let _ = check_js(src, true);

    let mut db = RootDatabase::new();
    let _a = db.set_file(
        PathBuf::from("/test/cyc_a.d.ts"),
        FileKind::Dts,
        Arc::from("export * from './cyc_b';\nexport const fromA: number;\n"),
        Durability::LOW,
    );
    let _b = db.set_file(
        PathBuf::from("/test/cyc_b.d.ts"),
        FileKind::Dts,
        Arc::from("export * from './cyc_a';\nexport const fromB: string;\n"),
        Durability::LOW,
    );
    let main = db.set_file(
        PathBuf::from("/test/cyc_main.js"),
        FileKind::Js,
        Arc::from("import { fromA, fromB } from './cyc_a';\nconsole.log(fromA + fromB);\n"),
        Durability::LOW,
    );
    let _ = check_file_with_options(&db, main, CheckOptions::default());
}

#[test]
fn d8_cli_and_lsp_diagnostics_parity_js_and_html() {
    let js_src = r#"
async function getData() { return 1; }
if (getData()) {
    console.log("oops");
}
const parsed = JSON.parse("{bad");
const root = Math.sqrt(-1);
const obj = { start: 1 };
console.log(parsed, root, obj.strt);
"#;
    let html_src = format!("<script type=\"module\">\n{js_src}</script>\n");

    let mut db = RootDatabase::new();
    let js_file = db.set_file(
        PathBuf::from("/test/parity.js"),
        FileKind::Js,
        Arc::from(js_src),
        Durability::LOW,
    );
    let html_file = db.set_file(
        PathBuf::from("/test/parity.html"),
        FileKind::Html,
        Arc::from(html_src),
        Durability::LOW,
    );
    let opts = CheckOptions::default();

    let js_cli = check_file_with_options(&db, js_file, opts);
    let js_lsp = diagnostics(&db, js_file, opts);
    assert_eq!(js_cli, js_lsp, "CLI and LSP diagnostics diverged for .js");

    let html_cli = check_file_with_options(&db, html_file, opts);
    let html_lsp = diagnostics(&db, html_file, opts);
    assert_eq!(
        html_cli, html_lsp,
        "CLI and LSP diagnostics diverged for .html"
    );

    assert!(
        js_cli.iter().any(|d| d.code == "misused-promise"),
        "expected misused-promise in {js_cli:?}"
    );
    assert!(
        js_cli.iter().any(|d| d.code == "property-not-found"
            && d.help.as_deref() == Some("Did you mean `start`?")),
        "expected Did you mean hint in {js_cli:?}"
    );
    assert!(
        html_cli.iter().any(|d| d.code == "misused-promise"),
        "expected misused-promise in html {html_cli:?}"
    );
    assert_eq!(
        js_cli
            .iter()
            .map(|d| (d.code, d.message.clone(), d.help.clone()))
            .collect::<Vec<_>>(),
        html_cli
            .iter()
            .map(|d| (d.code, d.message.clone(), d.help.clone()))
            .collect::<Vec<_>>(),
        ".js and .html diagnostics should match on code/message/help"
    );
    let _ = check_js_full(js_src, false);
}
