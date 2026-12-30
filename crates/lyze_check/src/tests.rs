use lyze_db::{Durability, RootDatabase};

use super::*;

fn slice(text: &str, span: TextSpan) -> &str {
    &text[span.start as usize..span.end as usize]
}

#[test]
fn valid_and_invalid_js_jsx_dts_files() {
    let mut db = RootDatabase::new();

    let _foo_js = db
        .set_file_from_path(
            "foo.js",
            "export function foo(x = 0) { return x; }",
            Durability::LOW,
        )
        .unwrap();
    let valid_js = db
        .set_file_from_path(
            "valid.js",
            "import { foo } from './foo.js'; export const x = foo(1);",
            Durability::LOW,
        )
        .unwrap();
    assert!(check_file(&db, valid_js).is_empty());

    let valid_cjs = db
        .set_file_from_path(
            "valid.cjs",
            "var x = 1; module.exports = x;",
            Durability::LOW,
        )
        .unwrap();
    assert!(check_file(&db, valid_cjs).is_empty());

    let invalid_js = db
        .set_file_from_path("invalid.js", "const x = ;", Durability::LOW)
        .unwrap();
    let diags = check_file(&db, invalid_js);
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].code, "js-syntax");
    assert_eq!(diags[0].severity, Severity::Error);
    assert_eq!(slice("const x = ;", diags[0].span), ";");

    let valid_jsx = db
        .set_file_from_path(
            "App.jsx",
            "export const App = () => <div>Hello</div>;",
            Durability::LOW,
        )
        .unwrap();
    assert!(check_file(&db, valid_jsx).is_empty());

    let invalid_jsx = db
        .set_file_from_path(
            "Broken.jsx",
            "export const App = () => <div>;",
            Durability::LOW,
        )
        .unwrap();
    assert!(!check_file(&db, invalid_jsx).is_empty());

    let valid_dts = db
        .set_file_from_path(
            "types.d.ts",
            "export declare function greet(name: string): string;",
            Durability::HIGH,
        )
        .unwrap();
    assert!(check_file(&db, valid_dts).is_empty());

    let invalid_dts = db
        .set_file_from_path(
            "bad.d.ts",
            "export declare function greet(name: ): string;",
            Durability::HIGH,
        )
        .unwrap();
    assert!(!check_file(&db, invalid_dts).is_empty());
}

#[test]
fn html_classic_vs_module_top_level_await_and_span_remapping() {
    let mut db = RootDatabase::new();

    let classic = "<script>const x = await fetch('/api');</script>";
    let classic_file = db
        .set_file_from_path("classic.html", classic, Durability::LOW)
        .unwrap();
    let classic_diags = check_file(&db, classic_file);
    assert!(
        !classic_diags.is_empty(),
        "top-level await must be rejected in classic <script>"
    );
    assert_eq!(classic_diags[0].code, "js-syntax");
    assert_eq!(classic_diags[0].severity, Severity::Error);
    assert!(
        classic_diags[0].span.start >= "<script>".len() as u32,
        "expected remapped host offset, got {:?}",
        classic_diags[0].span
    );

    let module = r#"<script type="module">export const x = await fetch('/api').catch(() => null);</script>"#;
    let module_file = db
        .set_file_from_path("module.html", module, Durability::LOW)
        .unwrap();
    assert!(
        check_file(&db, module_file).is_empty(),
        "top-level await must be allowed in <script type=\"module\">"
    );

    let err_html = "<div>ok</div>\n<script>\nconst y = ;\n</script>";
    let err_file = db
        .set_file_from_path("err.html", err_html, Durability::LOW)
        .unwrap();
    let err_diags = check_file(&db, err_file);
    assert_eq!(err_diags.len(), 1);
    assert_eq!(slice(err_html, err_diags[0].span), ";");
}

#[test]
fn html_ignores_importmap_and_template_and_reports_unclosed_script() {
    let mut db = RootDatabase::new();

    let _ext_js = db
        .set_file_from_path("/ext.js", "var extVal = 1;", Durability::LOW)
        .unwrap();
    let html = concat!(
        r#"<script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#,
        r#"<template><script>const broken = ;</script></template>"#,
        r#"<script type="application/json">{ not js }</script>"#,
        r#"<script src="./ext.js">const ignored = ;</script>"#,
    );
    let file = db
        .set_file_from_path("/ignored.html", html, Durability::LOW)
        .unwrap();
    assert!(check_file(&db, file).is_empty());

    let unclosed = "<div>hi</div><script>const x = 1;";
    let unclosed_file = db
        .set_file_from_path("unclosed.html", unclosed, Durability::LOW)
        .unwrap();
    let diags = check_file(&db, unclosed_file);
    assert_eq!(diags.len(), 1);
    assert_eq!(diags[0].code, "html-syntax");
    assert_eq!(diags[0].severity, Severity::Error);
}

#[test]
fn unresolved_reference_and_typeof_exemption() {
    let mut db = RootDatabase::new();
    let file = db
        .set_file_from_path(
            "unresolved.js",
            "const a = unknownThing;\nconst b = typeof anotherMissing;\nexport { a, b };\n",
            Durability::LOW,
        )
        .unwrap();
    let diags = check_file(&db, file);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, "unresolved-reference");
    assert_eq!(diags[0].severity, Severity::Error);
    assert!(diags[0].message.contains("unknownThing"));

    let cjs_file = db
        .set_file_from_path(
            "cjs.cjs",
            "const el = window;\nmodule.exports = el;\n",
            Durability::LOW,
        )
        .unwrap();
    let cjs_diags = check_file(&db, cjs_file);
    assert_eq!(cjs_diags.len(), 1, "{cjs_diags:?}");
    assert_eq!(cjs_diags[0].code, "unresolved-reference");
    assert!(cjs_diags[0].message.contains("window"));

    let html_file = db
        .set_file_from_path(
            "node_in_html.html",
            "<script>console.log(process);</script>",
            Durability::LOW,
        )
        .unwrap();
    let html_diags = check_file(&db, html_file);
    assert_eq!(html_diags.len(), 1, "{html_diags:?}");
    assert_eq!(html_diags[0].code, "unresolved-reference");
    assert!(html_diags[0].message.contains("process"));
}

#[test]
fn unused_binding_rules() {
    let mut db = RootDatabase::new();
    let src = concat!(
        "export const exported = 1;\n",
        "const _ignored = 2;\n",
        "const unusedLocal = 3;\n",
        "export function fn(a, b, unusedTrailing) { return b; }\n",
        "export function withCatch() { try { return 1; } catch (err) { return 0; } }\n",
    );
    let file = db
        .set_file_from_path("unused.mjs", src, Durability::LOW)
        .unwrap();
    let diags = check_file(&db, file);
    let names: Vec<&str> = diags
        .iter()
        .filter(|d| d.code == "unused-binding" && d.severity == Severity::Warning)
        .map(|d| slice(src, d.span))
        .collect();
    assert_eq!(names, vec!["unusedLocal", "unusedTrailing"], "{diags:?}");

    let classic_html = db
        .set_file_from_path(
            "classic_unused.html",
            "<script>const globalVal = 1;</script>",
            Durability::LOW,
        )
        .unwrap();
    assert!(check_file(&db, classic_html).is_empty());
}

#[test]
fn tdz_violation_vs_closure() {
    let mut db = RootDatabase::new();
    let src = concat!(
        "export const f = () => later;\n",
        "const later = 1;\n",
        "console.log(before);\n",
        "let before = 2;\n",
        "f();\n",
    );
    let file = db
        .set_file_from_path("tdz.mjs", src, Durability::LOW)
        .unwrap();
    let diags = check_file(&db, file);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, "tdz-violation");
    assert_eq!(diags[0].severity, Severity::Error);
    assert!(diags[0].message.contains("before"));
}

#[test]
fn redeclared_binding_intra_unit_and_cross_script() {
    let mut db = RootDatabase::new();
    let intra = db
        .set_file_from_path(
            "intra.js",
            "let dup = 1;\nlet dup = 2;\nexport { dup };\n",
            Durability::LOW,
        )
        .unwrap();
    let intra_diags = check_file(&db, intra);
    assert_eq!(intra_diags.len(), 1, "{intra_diags:?}");
    assert_eq!(intra_diags[0].code, "redeclared-binding");
    assert_eq!(intra_diags[0].severity, Severity::Error);
    assert_eq!(intra_diags[0].labels.len(), 1);
    assert_eq!(
        intra_diags[0].labels[0].message.as_deref(),
        Some("previously declared here")
    );
    assert!(intra_diags[0].span.start > intra_diags[0].labels[0].span.start);

    let cross_html = "<script>const shared = 1;</script><script>var shared = 2;</script>";
    let cross_file = db
        .set_file_from_path("cross.html", cross_html, Durability::LOW)
        .unwrap();
    let cross_diags = check_file(&db, cross_file);
    assert_eq!(cross_diags.len(), 1, "{cross_diags:?}");
    assert_eq!(cross_diags[0].code, "redeclared-binding");
    assert_eq!(cross_diags[0].severity, Severity::Error);
    assert_eq!(cross_diags[0].labels.len(), 1);
    assert_eq!(
        cross_diags[0].labels[0].message.as_deref(),
        Some("previously declared here")
    );

    let restricted_html = "<script>let window = 1;</script>";
    let restricted_file = db
        .set_file_from_path("restricted.html", restricted_html, Durability::LOW)
        .unwrap();
    let restricted_diags = check_file(&db, restricted_file);
    assert_eq!(restricted_diags.len(), 1, "{restricted_diags:?}");
    assert_eq!(restricted_diags[0].code, "redeclared-binding");
    assert!(restricted_diags[0].message.contains("window"));
}

#[test]
fn unreachable_code_warning() {
    let mut db = RootDatabase::new();
    let file = db
        .set_file_from_path(
            "dead.mjs",
            "export function f() { return 1; console.log(2); }\n",
            Durability::LOW,
        )
        .unwrap();
    let diags = check_file(&db, file);
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code, "unreachable-code");
    assert_eq!(diags[0].severity, Severity::Warning);
}

#[test]
fn importmap_invalid_diagnostics() {
    let mut db = RootDatabase::new();

    let bad_json = r#"<script type="importmap">{ invalid }</script>"#;
    let bad_file = db
        .set_file_from_path("bad_map.html", bad_json, Durability::LOW)
        .unwrap();
    let bad_diags = check_file(&db, bad_file);
    assert!(
        bad_diags
            .iter()
            .any(|d| d.code == "importmap-invalid" && d.severity == Severity::Error),
        "{bad_diags:?}"
    );

    let slash_warn =
        r#"<script type="importmap">{ "imports": { "pkg/": "./vendor/pkg" } }</script>"#;
    let slash_file = db
        .set_file_from_path("slash_map.html", slash_warn, Durability::LOW)
        .unwrap();
    let slash_diags = check_file(&db, slash_file);
    assert_eq!(slash_diags.len(), 1, "{slash_diags:?}");
    assert_eq!(slash_diags[0].code, "importmap-invalid");
    assert_eq!(slash_diags[0].severity, Severity::Warning);

    let ext_map = r#"<script type="importmap" src="./map.json"></script>"#;
    let ext_file = db
        .set_file_from_path("ext_map.html", ext_map, Durability::LOW)
        .unwrap();
    let ext_diags = check_file(&db, ext_file);
    assert_eq!(ext_diags.len(), 1, "{ext_diags:?}");
    assert_eq!(ext_diags[0].code, "importmap-invalid");
    assert_eq!(ext_diags[0].severity, Severity::Error);
    assert_eq!(slice(ext_map, ext_diags[0].span), "./map.json");

    let late_base = concat!(
        r#"<script type="importmap">{ "imports": { "a": "./a.js" } }</script>"#,
        r#"<base href="/app/">"#,
    );
    let late_file = db
        .set_file_from_path("late_base.html", late_base, Durability::LOW)
        .unwrap();
    let late_diags = check_file(&db, late_file);
    assert_eq!(late_diags.len(), 1, "{late_diags:?}");
    assert_eq!(late_diags[0].code, "importmap-invalid");
    assert_eq!(late_diags[0].severity, Severity::Warning);
    assert!(late_diags[0].message.contains("base href"));
}

#[test]
fn html_two_phase_blocking_vs_defer_and_module_and_external_suppression() {
    let mut db = RootDatabase::new();

    let _deferred = db
        .set_file_from_path("/deferred.js", "var fromDeferred = 1;", Durability::LOW)
        .unwrap();
    let ordering = concat!(
        r#"<script defer src="./deferred.js"></script>"#,
        r#"<script>console.log(fromDeferred);</script>"#,
        r#"<script type="module">console.log(fromDeferred);</script>"#,
    );
    let ordering_file = db
        .set_file_from_path("/ordering.html", ordering, Durability::LOW)
        .unwrap();
    let ordering_diags = check_file(&db, ordering_file);
    assert_eq!(ordering_diags.len(), 1, "{ordering_diags:?}");
    assert_eq!(ordering_diags[0].code, "unresolved-reference");
    assert!(ordering_diags[0].message.contains("fromDeferred"));

    let inline_defer = concat!(
        r#"<script defer>const inlineDeferred = 1;</script>"#,
        r#"<script>console.log(inlineDeferred);</script>"#,
    );
    let inline_defer_file = db
        .set_file_from_path("/inline_defer.html", inline_defer, Durability::LOW)
        .unwrap();
    assert!(check_file(&db, inline_defer_file).is_empty());

    let _lib = db
        .set_file_from_path("/lib.js", "var fromLib = 1;", Durability::LOW)
        .unwrap();
    let with_external =
        r#"<script src="./lib.js"></script><script>console.log(fromLib);</script>"#;
    let with_external_file = db
        .set_file_from_path("/ext.html", with_external, Durability::LOW)
        .unwrap();
    assert!(check_file(&db, with_external_file).is_empty());

    let nomodule_isolated = concat!(
        r#"<script nomodule>const legacyOnly = 1;</script>"#,
        r#"<script>console.log(legacyOnly);</script>"#,
    );
    let nomodule_file = db
        .set_file_from_path("nomodule.html", nomodule_isolated, Durability::LOW)
        .unwrap();
    let nomodule_diags = check_file(&db, nomodule_file);
    assert_eq!(nomodule_diags.len(), 1, "{nomodule_diags:?}");
    assert_eq!(nomodule_diags[0].code, "unresolved-reference");
    assert!(nomodule_diags[0].message.contains("legacyOnly"));
}
