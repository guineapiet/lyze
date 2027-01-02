use std::path::PathBuf;

use lyze_check::{CheckOptions, Diagnostic, Severity, check_file_with_options_and_stats};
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
    let sf = entry_file.expect("entry file must exist");
    check_file_with_options_and_stats(&db, sf, opts)
}

fn errors(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn html_static_dom_dataset_and_selector_non_null() {
    let ok_html = r#"<!doctype html>
<html>
  <body>
    <section class="card" data-order="asc">
      <textarea></textarea>
      <pre data-step="counts"></pre>
    </section>
    <section class="card" data-order="desc">
      <textarea></textarea>
      <pre data-step="counts"></pre>
    </section>
    <script>
      const first = document.querySelector(".card");
      const asc = first.dataset.order === "asc";
      first.dataset.invalid = "true";
      delete first.dataset.invalid;
      void asc;

      const cards = document.querySelectorAll(".card");
      cards.forEach((root) => {
        const inputEl = root.querySelector("textarea");
        const countsEl = root.querySelector('[data-step="counts"]');
        const rows = inputEl.value.split("\n").length;
        inputEl.rows = rows;
        countsEl.textContent = String(rows);
      });

      for (const root of cards) {
        const countsEl = root.querySelector('[data-step="counts"]');
        countsEl.textContent = root.dataset.order || "";
      }
    </script>
  </body>
</html>
"#;
    let (diags, stats) = check_single(
        "/dom/walkthrough_ok.html",
        FileKind::Html,
        ok_html,
        CheckOptions::default(),
    );
    assert!(errors(&diags).is_empty(), "unexpected errors: {diags:?}");
    assert_eq!(stats.any, 0, "unexpected any taint: {stats:?}");

    let (strict_diags, _) = check_single(
        "/dom/walkthrough_ok.html",
        FileKind::Html,
        ok_html,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors(&strict_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected --strict to require null checks on static DOM selectors, got {strict_diags:?}"
    );

    let bad_dataset_html = r#"<!doctype html>
<html>
  <body>
    <section class="card" data-order="asc"></section>
    <script>
      const card = document.querySelector(".card");
      const order = card.dataset.order;
      if (order) {
        order.toFixed(2);
      }
      card.dataset.invalid = {};
    </script>
  </body>
</html>
"#;
    let (bad_diags, _) = check_single(
        "/dom/walkthrough_bad.html",
        FileKind::Html,
        bad_dataset_html,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_diags)
            .iter()
            .any(|d| d.code == "property-not-found"),
        "expected property-not-found on dataset.order.toFixed(2), got {bad_diags:?}"
    );
    assert!(
        errors(&bad_diags).iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch on dataset.invalid = {{}}, got {bad_diags:?}"
    );
}

#[test]
fn html_dom_selector_respects_missing_child_template_and_script_phase() {
    let missing_child_html = r#"<!doctype html>
<html>
  <body>
    <section class="card"><span class="present"></span></section>
    <section class="card"></section>
    <script>
      document.querySelectorAll(".card").forEach((root) => {
        const el = root.querySelector(".present");
        void el.textContent;
      });
    </script>
  </body>
</html>
"#;
    let (mc_diags, _) = check_single(
        "/dom/missing_child.html",
        FileKind::Html,
        missing_child_html,
        CheckOptions::default(),
    );
    assert!(
        errors(&mc_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected nullable-access when one .card lacks .present, got {mc_diags:?}"
    );

    let tpl_html = r#"<!doctype html>
<html>
  <body>
    <template><span class="tpl"></span></template>
    <script>
      const el = document.querySelector(".tpl");
      void el.textContent;
    </script>
  </body>
</html>
"#;
    let (tpl_diags, _) = check_single(
        "/dom/tpl.html",
        FileKind::Html,
        tpl_html,
        CheckOptions::default(),
    );
    assert!(
        errors(&tpl_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected nullable-access for element inside <template>, got {tpl_diags:?}"
    );

    let pre_body_classic = r#"<!doctype html>
<html>
  <head>
    <script>
      const el = document.querySelector(".late");
      void el.textContent;
    </script>
  </head>
  <body>
    <div class="late"></div>
  </body>
</html>
"#;
    let (pre_diags, _) = check_single(
        "/dom/pre_body.html",
        FileKind::Html,
        pre_body_classic,
        CheckOptions::default(),
    );
    assert!(
        errors(&pre_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected nullable-access for pre-body classic script, got {pre_diags:?}"
    );

    let pre_body_module = r#"<!doctype html>
<html>
  <head>
    <script type="module">
      const el = document.querySelector(".late");
      void el.textContent;
    </script>
  </head>
  <body>
    <div class="late"></div>
  </body>
</html>
"#;
    let (mod_diags, mod_stats) = check_single(
        "/dom/pre_body_mod.html",
        FileKind::Html,
        pre_body_module,
        CheckOptions::default(),
    );
    assert!(
        errors(&mod_diags).is_empty(),
        "expected deferred module script to see .late, got {mod_diags:?}"
    );
    assert_eq!(mod_stats.any, 0);
}

#[test]
fn cannot_infer_type_warning_and_typed_resolution() {
    let uninferred_src =
        "export function opaque(flag, x) {\n  if (flag) return x.toUpperCase();\n  return '';\n}\n";
    let (diags, stats) = check_single(
        "/infer/opaque.js",
        FileKind::Js,
        uninferred_src,
        CheckOptions::default(),
    );
    assert_eq!(stats.any, 0, "must not produce explicit any: {stats:?}");
    assert!(
        diags
            .iter()
            .any(|d| d.severity == Severity::Warning && d.code == "cannot-infer-type"),
        "expected cannot-infer-type warning in default mode, got {diags:?}"
    );

    let mut db = RootDatabase::default();
    let sf = db.set_file(
        PathBuf::from("/infer/opaque.js"),
        FileKind::Js,
        uninferred_src,
        Durability::LOW,
    );
    let hir = lyze_hir::unit_hir(&db, lyze_db::JsUnit::Standalone(sf));
    let typed = lyze_types::infer_unit(&hir, &lyze_types::InferOptions::default());
    let opaque_b = hir
        .bindings
        .iter()
        .position(|b| b.name.as_ref() == "opaque")
        .expect("opaque binding");
    let sig = typed.store.display(typed.binding_types[opaque_b]);
    assert!(
        sig.contains("unknown /* cannot infer */"),
        "expected unknown /* cannot infer */ display, got {sig}"
    );
    assert!(
        !sig.contains("any /* unannotated */"),
        "legacy any /* unannotated */ must not appear, got {sig}"
    );

    let (strict_diags, _) = check_single(
        "/infer/opaque.js",
        FileKind::Js,
        uninferred_src,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        !errors(&strict_diags).is_empty(),
        "expected --strict to report error on opaque, got {strict_diags:?}"
    );

    let typed_src = "/** @param {boolean} flag @param {string} x @returns {string} */\nexport function clear(flag, x) {\n  if (flag) return x.toUpperCase();\n  return '';\n}\nexport const ok = clear(true, 'hi');\n";
    let (clear_diags, clear_stats) = check_single(
        "/infer/clear.js",
        FileKind::Js,
        typed_src,
        CheckOptions::default(),
    );
    assert!(
        clear_diags.is_empty(),
        "expected 0 diagnostics, got {clear_diags:?}"
    );
    assert_eq!(clear_stats.any, 0);

    let bad_src = format!("{typed_src}export const bad = clear(true, 42);\n");
    let (bad_diags, _) = check_single(
        "/infer/clear_bad.js",
        FileKind::Js,
        &bad_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_diags).iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch on bad call, got {bad_diags:?}"
    );
}

#[test]
fn html_importmap_and_module_dataset_interaction() {
    let files = [
        (
            "/app/dom_util.js",
            FileKind::Js,
            "/** @param {HTMLElement} el @returns {boolean} */\nexport function isAscending(el) {\n  return el.dataset.order === 'asc';\n}\n",
        ),
        (
            "/app/index.html",
            FileKind::Html,
            r#"<!doctype html>
<html>
  <head>
    <script type="importmap">
      { "imports": { "dom-util": "./dom_util.js" } }
    </script>
  </head>
  <body>
    <section class="panel" data-order="asc"></section>
    <script type="module">
      import { isAscending } from "dom-util";
      const panel = document.querySelector(".panel");
      const ok = isAscending(panel);
      void ok;
    </script>
  </body>
</html>
"#,
        ),
    ];
    let (ok_diags, ok_stats) = check_project(&files, "/app/index.html", CheckOptions::default());
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_files = [
        files[0],
        (
            "/app/index.html",
            FileKind::Html,
            r#"<!doctype html>
<html>
  <head>
    <script type="importmap">
      { "imports": { "dom-util": "./dom_util.js" } }
    </script>
  </head>
  <body>
    <section class="panel" data-order="asc"></section>
    <script type="module">
      import { isAscending } from "dom-util";
      isAscending(123);
    </script>
  </body>
</html>
"#,
        ),
    ];
    let (bad_diags, _) = check_project(&bad_files, "/app/index.html", CheckOptions::default());
    assert!(
        errors(&bad_diags).iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch for isAscending(123), got {bad_diags:?}"
    );
}

#[test]
fn closed_local_helper_rule_3b_keeps_body_diagnostics_live() {
    let html = r#"<!doctype html>
<html>
  <body>
    <section class="walkthrough">
      <textarea></textarea>
    </section>
    <script>
      function initWalkthrough(root) {
        const inputEl = root.querySelector("textarea");
        inputEl.setAtribute("aria-invalid", "false");
      }
      for (const el of document.querySelectorAll(".walkthrough")) {
        initWalkthrough(el);
      }
    </script>
  </body>
</html>
"#;
    let (diags, _) = check_single(
        "/dom/typo_local_helper.html",
        FileKind::Html,
        html,
        CheckOptions::default(),
    );
    assert!(
        errors(&diags)
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("setAtribute")),
        "expected property-not-found on misspelled setAtribute inside closed local helper, got {diags:?}"
    );
}

#[test]
fn rule_3b_outer_read_flow_env_join_and_uninit_negative() {
    let ok_src = r#"
let _ray = null;
function useRay(k) {
    return _ray.x + k;
}
/** @param {{ x: number }} r */
export function run(r) {
    _ray = r;
    return useRay(1);
}
"#;
    let (ok_diags, ok_stats) = check_single(
        "/rule3b/outer_read_ok.js",
        FileKind::Js,
        ok_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors when _ray is initialized before every call site: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_src = r#"
/** @type {{ x: number } | null} */
let _ray = null;
function useRay(k) {
    return _ray.x + k;
}
export function runUninit() {
    return useRay(2);
}
/** @param {{ x: number }} r */
export function runInit(r) {
    _ray = r;
    return useRay(1);
}
"#;
    let (bad_diags, _) = check_single(
        "/rule3b/outer_read_bad.js",
        FileKind::Js,
        bad_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected nullable-access when one call site leaves _ray uninitialized, got {bad_diags:?}"
    );
}

#[test]
fn rule_3b_skips_runtime_guarded_multi_type_param() {
    let src = r#"
function resolveBallColor(colors) {
    if (colors !== undefined && colors !== null) {
        if (colors.isColor === true) {
            return colors.r;
        }
        if (Array.isArray(colors)) {
            return colors.length;
        }
    }
    return 0;
}
export const a = resolveBallColor({ isColor: true, r: 1 });
"#;
    let (diags, stats) = check_single(
        "/rule3b/runtime_guard.js",
        FileKind::Js,
        src,
        CheckOptions::default(),
    );
    assert!(errors(&diags).is_empty(), "unexpected errors: {diags:?}");
    assert_eq!(stats.any, 0);
}

#[test]
fn parent_node_query_selector_all_style_and_negative() {
    let ok_src = r#"
/** @param {Document} xml */
export function parseStyles(xml) {
    xml.querySelectorAll("style").forEach((s) => {
        void s.sheet;
    });
}
"#;
    let (ok_diags, ok_stats) = check_single(
        "/dom/style_qsa_ok.js",
        FileKind::Js,
        ok_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_src = r#"
/** @param {Document} xml */
export function parseStylesBad(xml) {
    xml.querySelectorAll("style").forEach((s) => {
        void s.nonExistent;
    });
}
"#;
    let (bad_diags, _) = check_single(
        "/dom/style_qsa_bad.js",
        FileKind::Js,
        bad_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_diags)
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("nonExistent")),
        "expected property-not-found on HTMLStyleElement.nonExistent, got {bad_diags:?}"
    );
}

#[test]
fn union_of_objects_empty_array_prop_assign_and_push() {
    let ok_src = r##"
/**
 * @param {string} href
 * @param {number[]} offsets
 */
export function buildEntry(href, offsets) {
    const entry = { stops: null, href: null };
    if (href.startsWith("#")) {
        entry.href = href.substring(1);
    }
    if (offsets.length > 0) {
        entry.stops = [];
        for (const offset of offsets) {
            entry.stops.push({ offset });
        }
        return entry.stops.length;
    }
    return 0;
}
"##;
    let (ok_diags, ok_stats) = check_single(
        "/union/stops_ok.js",
        FileKind::Js,
        ok_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_src = r##"
/**
 * @param {string} href
 * @param {number[]} offsets
 */
export function buildEntryBad(href, offsets) {
    const entry = { stops: null, href: null };
    if (href.startsWith("#")) {
        entry.href = href.substring(1);
    }
    if (offsets.length > 0) {
        entry.stops = [];
        for (const offset of offsets) {
            entry.stops.push({ offset });
        }
    }
    return entry.stops.length;
}
"##;
    let (bad_diags, _) = check_single(
        "/union/stops_bad.js",
        FileKind::Js,
        bad_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_diags)
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected nullable-access reading entry.stops.length outside if, got {bad_diags:?}"
    );
}

#[test]
fn string_split_non_empty_inline_pop_and_negatives() {
    let ok_src = r#"
/** @param {string} s */
export function ok(s) {
    const a = s.split(".").pop().toLowerCase();
    const b = s.split().pop().toLowerCase();
    return a + b;
}
"#;
    let (ok_diags, ok_stats) = check_single(
        "/split/ok.js",
        FileKind::Js,
        ok_src,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "expected 0 errors under --strict for non-empty/0-arg split().pop(), got {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_empty_delim = r#"
/** @param {string} s */
export function badEmpty(s) {
    return s.split("").pop().toLowerCase();
}
"#;
    let (bad1, _) = check_single(
        "/split/bad_empty.js",
        FileKind::Js,
        bad_empty_delim,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad1).iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on s.split('').pop().toLowerCase(), got {bad1:?}"
    );

    let bad_limit_zero = r#"
/** @param {string} s */
export function badLimit(s) {
    return s.split(".", 0).pop().toLowerCase();
}
"#;
    let (bad2, _) = check_single(
        "/split/bad_limit.js",
        FileKind::Js,
        bad_limit_zero,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad2).iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on s.split('.', 0).pop().toLowerCase(), got {bad2:?}"
    );
}

#[test]
fn file_reader_progress_event_target_and_unnarrowed_result_negative() {
    let ok_src = r#"
/** @param {HTMLImageElement} img */
export function readImage(img) {
    const reader = new FileReader();
    reader.addEventListener("load", (e) => {
        if (typeof e.target.result === "string") {
            img.src = e.target.result;
        }
    });
}
"#;
    let (ok_diags, ok_stats) =
        check_single("/fr/ok.js", FileKind::Js, ok_src, CheckOptions::default());
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors for narrowed FileReader load event: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_src = r#"
/** @param {HTMLImageElement} img */
export function readImageBad(img) {
    const reader = new FileReader();
    reader.addEventListener("load", (e) => {
        img.src = e.target.result;
    });
}
"#;
    let (bad_diags, _) = check_single("/fr/bad.js", FileKind::Js, bad_src, CheckOptions::default());
    assert!(
        errors(&bad_diags).iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch on unnarrowed img.src = e.target.result, got {bad_diags:?}"
    );
}

#[test]
fn leaf_dom_event_handler_target_specialization_and_container_negative() {
    let ok_src = r#"
export function wireControls() {
    const input = document.createElement("input");
    input.onchange = (e) => {
        const v = e.target.value;
        void v.toLowerCase();
    };
    input.addEventListener("change", (e) => {
        void e.target.checked;
    });
}
"#;
    let (ok_diags, ok_stats) = check_single(
        "/dom/leaf_ev_ok.js",
        FileKind::Js,
        ok_src,
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected errors for leaf input onchange/addEventListener: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let bad_leaf = r#"
export function wireBadLeaf() {
    const input = document.createElement("input");
    input.onchange = (e) => {
        void e.target.nonExistentProp;
    };
}
"#;
    let (bad_leaf_diags, _) = check_single(
        "/dom/leaf_ev_bad.js",
        FileKind::Js,
        bad_leaf,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_leaf_diags)
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("nonExistentProp")),
        "expected property-not-found on input.onchange e.target.nonExistentProp, got {bad_leaf_diags:?}"
    );

    let bad_container = r#"
export function wireContainer() {
    const div = document.createElement("div");
    div.onclick = (e) => {
        void e.target.value;
    };
}
"#;
    let (bad_cont_diags, _) = check_single(
        "/dom/container_ev_bad.js",
        FileKind::Js,
        bad_container,
        CheckOptions::default(),
    );
    assert!(
        errors(&bad_cont_diags)
            .iter()
            .any(|d| d.code == "nullable-access" || d.code == "property-not-found"),
        "expected nullable-access/property-not-found on container div.onclick e.target.value, got {bad_cont_diags:?}"
    );
}
