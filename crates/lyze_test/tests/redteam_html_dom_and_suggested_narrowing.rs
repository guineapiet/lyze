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
fn redteam_closed_local_helpers_escapes_poly_and_strict() {
    let poly =
        "function id(x) { return x; }\nexport const a = id(1);\nexport const b = id(\"hi\");\n";
    let (diags, stats) = check_single("/rt/id.js", FileKind::Js, poly, CheckOptions::default());
    assert!(errors(&diags).is_empty(), "unexpected errors: {diags:?}");
    assert_eq!(stats.any, 0);
    assert_eq!(
        explain_type_at("/rt/id.js", FileKind::Js, poly, 1, 10),
        "(x: T1) => T1"
    );

    let (typo, _) = check_single(
        "/rt/typo.js",
        FileKind::Js,
        "function useEl(el) { return el.setAtribute(\"a\", \"b\"); }\nconst d = document.createElement(\"div\");\nuseEl(d);\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&typo).is_empty(),
        "expected typo error inside helper"
    );

    let (win_esc, _) = check_single(
        "/rt/win.js",
        FileKind::Js,
        "function f(x) { return x; }\nwindow.f = f;\nexport const r = f(1);\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&win_esc).is_empty(),
        "unexpected window escape error: {win_esc:?}"
    );

    let (arr_esc, _) = check_single(
        "/rt/arr.js",
        FileKind::Js,
        "function f(x) { return x; }\nexport const handlers = [f];\nexport const r = f(1);\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&arr_esc).is_empty(),
        "unexpected array escape error: {arr_esc:?}"
    );

    let (ret_esc, _) = check_single(
        "/rt/ret.js",
        FileKind::Js,
        "export function make() {\n  function f(x) { return x; }\n  f(1);\n  return f;\n}\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&ret_esc).is_empty(),
        "unexpected nested return escape error: {ret_esc:?}"
    );

    let multi_html = "<!DOCTYPE html><html><body><script>\nfunction f(x) { return x; }\nconsole.log(f(1));\n</script><script>\nconsole.log(f(\"hello\").toUpperCase());\n</script></body></html>";
    let (multi_diags, _) = check_single(
        "/rt/multi.html",
        FileKind::Html,
        multi_html,
        CheckOptions::default(),
    );
    assert!(
        errors(&multi_diags).is_empty(),
        "unexpected multi-script error: {multi_diags:?}"
    );

    let (guarded, _) = check_single(
        "/rt/guard.js",
        FileKind::Js,
        "function fmt(x) {\n  if (typeof x === \"string\") return x.toUpperCase();\n  return String(x);\n}\nexport const a = fmt(\"hi\");\nexport const b = fmt(42);\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&guarded).is_empty(),
        "unexpected guarded error: {guarded:?}"
    );

    let (strict_bad, _) = check_single(
        "/rt/strict.js",
        FileKind::Js,
        "export function f(x) { return x.toUpperCase(); }\nf(\"hi\");\n",
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        !errors(&strict_bad).is_empty(),
        "expected strict error on unannotated param"
    );
}

#[test]
fn redteam_html_dom_skeleton_template_scoped_and_unsupported_selectors() {
    let strict_null = CheckOptions {
        strict_null: true,
        ..CheckOptions::default()
    };

    let void_html = "<!DOCTYPE html><html><body><section class=\"card\"><br><hr><input type=\"text\"><img src=\"a.png\"><textarea></textarea></section><script>\nconst card = document.querySelector(\".card\");\nconsole.log(card.tagName);\n</script></body></html>";
    let (void_diags, _) = check_single("/rt/void.html", FileKind::Html, void_html, strict_null);
    assert!(
        errors(&void_diags).is_empty(),
        "void tags broke card non-null proof: {void_diags:?}"
    );

    let tpl_html = "<!DOCTYPE html><html><body><template><div id=\"ghost\"></div></template><script>\nconst g = document.querySelector(\"#ghost\");\nconsole.log(g.textContent);\n</script></body></html>";
    let (tpl_diags, _) = check_single("/rt/tpl.html", FileKind::Html, tpl_html, strict_null);
    assert!(
        errors(&tpl_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "template element must stay inert: {tpl_diags:?}"
    );

    let scoped_html = "<!DOCTYPE html><html><body><section class=\"card\"><textarea></textarea></section><section class=\"card\"><textarea></textarea></section><section class=\"card\"><p>no</p></section><script>\ndocument.querySelectorAll(\".card\").forEach((root) => {\n  const ta = root.querySelector(\"textarea\");\n  console.log(ta.value);\n});\n</script></body></html>";
    let (scoped_diags, _) =
        check_single("/rt/scoped.html", FileKind::Html, scoped_html, strict_null);
    assert!(
        errors(&scoped_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "missing textarea on 3rd card must emit nullable-access: {scoped_diags:?}"
    );

    let head_block = "<!DOCTYPE html><html><head><script>\nconst el = document.querySelector(\"#later\");\nconsole.log(el.textContent);\n</script></head><body><div id=\"later\">hi</div></body></html>";
    let (hb_diags, _) = check_single("/rt/hb.html", FileKind::Html, head_block, strict_null);
    assert!(
        errors(&hb_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "blocking head script must stay nullable: {hb_diags:?}"
    );

    let head_defer = "<!DOCTYPE html><html><head><script defer>\nconst el = document.querySelector(\"#later\");\nconsole.log(el.textContent);\n</script></head><body><div id=\"later\">hi</div></body></html>";
    let (hd_diags, _) = check_single("/rt/hd.html", FileKind::Html, head_defer, strict_null);
    assert!(
        errors(&hd_diags).is_empty(),
        "defer head script should see body: {hd_diags:?}"
    );

    for sel in [
        "div:nth-child(2)",
        "div + span",
        "div ~ span",
        "div:not(.x)",
        "[data-step=\"foo",
        "",
        "div::before",
    ] {
        let html = format!(
            "<!DOCTYPE html><html><body><div><span>hi</span></div><script>\nconst el = document.querySelector({sel:?});\nconsole.log(el.textContent);\n</script></body></html>"
        );
        let (diags, _) = check_single("/rt/sel.html", FileKind::Html, &html, strict_null);
        assert!(
            errors(&diags)
                .iter()
                .any(|d| d.code == "nullable-access" || d.code == "always-throws"),
            "unsupported selector {sel:?} must not prove non-null: {diags:?}"
        );
    }
}

#[test]
fn redteam_dataset_filereader_onload_and_split_pop() {
    let strict_null = CheckOptions {
        strict_null: true,
        ..CheckOptions::default()
    };

    let ds_html = "<!DOCTYPE html><html><body><div id=\"x\"></div><script>\nconst el = document.getElementById(\"x\");\nif (el) { const v = el.dataset.foo; console.log(v); }\n</script></body></html>";
    assert_eq!(
        explain_type_at("/rt/ds.html", FileKind::Html, ds_html, 3, 17),
        "string | undefined"
    );

    let fr_onload = "<!DOCTYPE html><html><body><script>\nconst r = new FileReader();\nr.onload = (e) => {\n  /** @type {string} */\n  const s = e.target.result;\n  console.log(s);\n};\n</script></body></html>";
    let (fr_diags, _) = check_single("/rt/fr_onload.html", FileKind::Html, fr_onload, strict_null);
    assert!(
        errors(&fr_diags).iter().any(|d| d.code == "type-mismatch"),
        "FileReader onload e.target.result must require narrowing: {fr_diags:?}"
    );

    let fr_ev = "<!DOCTYPE html><html><body><script>\nconst r = new FileReader();\nr.addEventListener(\"load\", (e) => {\n  /** @type {string} */\n  const s = e.target.result;\n  console.log(s);\n});\n</script></body></html>";
    let (fe_diags, _) = check_single("/rt/fr_ev.html", FileKind::Html, fr_ev, strict_null);
    assert!(
        errors(&fe_diags).iter().any(|d| d.code == "type-mismatch"),
        "FileReader addEventListener e.target.result must require narrowing: {fe_diags:?}"
    );

    for (name, src) in [
        (
            "empty",
            "export const x = \"abc\".split(\"\").pop().toLowerCase();\n",
        ),
        (
            "dynamic",
            "/** @param {string} s @param {string} sep */\nexport function f(s, sep) { return s.split(sep).pop().toLowerCase(); }\n",
        ),
        (
            "limit0",
            "export const x = \"a.b\".split(\".\", 0).pop().toLowerCase();\n",
        ),
        (
            "regex_empty",
            "export const x = \"aaa\".split(/a*/).pop().toLowerCase();\n",
        ),
    ] {
        let (diags, _) = check_single(&format!("/rt/sp_{name}.js"), FileKind::Js, src, strict_null);
        assert!(
            errors(&diags).iter().any(|d| d.code == "nullable-access"),
            "split().pop() case {name} must emit nullable-access: {diags:?}"
        );
    }
}

#[test]
fn redteam_cannot_infer_type_and_zero_any_unannotated() {
    let structural = "export function render(el) { return el.split(\"\\n\"); }\n";
    let sig = explain_type_at("/rt/str.js", FileKind::Js, structural, 1, 17);
    assert!(
        !sig.contains("any /* unannotated */"),
        "unexpected any label: {sig}"
    );
    let (s_diags, s_stats) = check_single(
        "/rt/str.js",
        FileKind::Js,
        structural,
        CheckOptions::default(),
    );
    assert!(
        !s_diags.iter().any(|d| d.code == "cannot-infer-type"),
        "structural param should not warn cannot-infer-type: {s_diags:?}"
    );
    assert_eq!(s_stats.any, 0);

    let opaque = "export function f(x) { return x + 1; }\n";
    let (o_diags, o_stats) = check_single(
        "/rt/opaque.js",
        FileKind::Js,
        opaque,
        CheckOptions::default(),
    );
    assert!(
        o_diags
            .iter()
            .any(|d| d.code == "cannot-infer-type" && d.severity == Severity::Warning),
        "expected cannot-infer-type warning: {o_diags:?}"
    );
    assert_eq!(o_stats.any, 0);
    let opaque_sig = explain_type_at("/rt/opaque.js", FileKind::Js, opaque, 1, 17);
    assert!(
        !opaque_sig.contains("any /* unannotated */"),
        "unexpected any label: {opaque_sig}"
    );

    let (iso_diags, _) = check_single(
        "/rt/iso.js",
        FileKind::Js,
        "function solve(input) { return input.split(\"\\n\").map(l => l.trim()); }\nexport const out = solve({ split: () => [\" a \"] });\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&iso_diags).is_empty(),
        "IDE suggested narrowing must not break valid structural callers: {iso_diags:?}"
    );
}
