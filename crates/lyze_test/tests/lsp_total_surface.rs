use std::path::PathBuf;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase, SourceFile};
use lyze_hir::TextSpan;
use lyze_ide::{
    CodeAction, TextEdit, code_actions, completions, document_symbols, find_references,
    goto_definition, hover, inlay_hints, prepare_rename, rename, signature_help,
};

fn apply_edits(text: &str, edits: &[TextEdit]) -> String {
    let mut sorted: Vec<&TextEdit> = edits.iter().collect();
    sorted.sort_by(|a, b| {
        b.span
            .start
            .cmp(&a.span.start)
            .then_with(|| b.span.end.cmp(&a.span.end))
    });
    let mut out = text.to_string();
    for edit in sorted {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.new_text,
        );
    }
    out
}

fn count_code(db: &RootDatabase, file: SourceFile, opts: CheckOptions, code: &str) -> usize {
    check_file_with_options(db, file, opts)
        .into_iter()
        .filter(|d| d.code == code)
        .count()
}

fn assert_action_sound(
    name: &str,
    path: &str,
    source: &str,
    target_range: TextSpan,
    action_substr: &str,
    opts: CheckOptions,
    expected_cleared_code: Option<&str>,
) -> String {
    let kind = if path.ends_with(".html") {
        FileKind::Html
    } else {
        FileKind::Js
    };
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from(path), kind, source.into());
    let before_unresolved = count_code(&db, file, opts, "unresolved-reference");
    let actions: Vec<CodeAction> = code_actions(&db, file, target_range, opts);
    let action = actions
        .iter()
        .find(|a| a.title.contains(action_substr))
        .unwrap_or_else(|| {
            let titles: Vec<&str> = actions.iter().map(|a| a.title.as_str()).collect();
            panic!("{name}: expected action containing `{action_substr}`, got {titles:?}")
        });
    let after_src = apply_edits(source, &action.edits);
    let db2 = RootDatabase::new();
    let file2 = SourceFile::new(&db2, PathBuf::from(path), kind, after_src.as_str().into());
    let after_syntax = count_code(&db2, file2, opts, "js-syntax");
    let after_unresolved = count_code(&db2, file2, opts, "unresolved-reference");
    assert_eq!(
        after_syntax, 0,
        "{name}: js-syntax errors after applying `{}`:\n{after_src}",
        action.title
    );
    assert!(
        after_unresolved <= before_unresolved,
        "{name}: unresolved-reference increased {before_unresolved} -> {after_unresolved}:\n{after_src}"
    );
    if let Some(code) = expected_cleared_code {
        assert_eq!(
            count_code(&db2, file2, opts, code),
            0,
            "{name}: expected `{code}` to be cleared after `{}`:\n{after_src}",
            action.title
        );
    }
    after_src
}

fn rspan_of(source: &str, needle: &str) -> TextSpan {
    let start = source
        .rfind(needle)
        .unwrap_or_else(|| panic!("needle not found: {needle}"));
    TextSpan::new(start as u32, (start + needle.len()) as u32)
}

fn span_of(source: &str, needle: &str) -> TextSpan {
    let start = source
        .find(needle)
        .unwrap_or_else(|| panic!("needle not found: {needle}"));
    TextSpan::new(start as u32, (start + needle.len()) as u32)
}

#[test]
fn code_action_soundness_matrix() {
    let opts = CheckOptions::default();

    let nullable_src = "/** @param {{ name: string } | null} user */\nexport function f(user) {\n  return user.name;\n}\n";
    let nullable_out = assert_action_sound(
        "nullable-access",
        "/m/nullable.js",
        nullable_src,
        span_of(nullable_src, "user.name"),
        "optional chaining",
        opts,
        Some("nullable-access"),
    );
    assert!(nullable_out.contains("user?.name"), "{nullable_out}");

    let fp_async =
        "async function ping() { return true; }\nexport async function run() {\n  ping();\n}\n";
    let fp_async_out = assert_action_sound(
        "floating-promise-await",
        "/m/fp_async.js",
        fp_async,
        span_of(fp_async, "ping();"),
        "Await promise",
        opts,
        Some("floating-promise"),
    );
    assert!(fp_async_out.contains("await ping()"), "{fp_async_out}");

    let fp_sync = "async function ping() { return true; }\nexport function run() {\n  ping();\n}\n";
    let fp_sync_out = assert_action_sound(
        "floating-promise-void",
        "/m/fp_sync.js",
        fp_sync,
        span_of(fp_sync, "ping();"),
        "void",
        opts,
        Some("floating-promise"),
    );
    assert!(fp_sync_out.contains("void ping()"), "{fp_sync_out}");

    let unused_src = "export function run() {\n  const tempVal = 1;\n  return 0;\n}\n";
    let unused_out = assert_action_sound(
        "unused-binding",
        "/m/unused.js",
        unused_src,
        span_of(unused_src, "tempVal"),
        "Prefix unused",
        opts,
        Some("unused-binding"),
    );
    assert!(unused_out.contains("_tempVal"), "{unused_out}");

    let unbound_src = "class Box {\n  v = 1;\n  read() { return this.v; }\n}\nconst b = new Box();\n[1, 2].map(b.read);\n";
    let unbound_out = assert_action_sound(
        "unbound-method",
        "/m/unbound.js",
        unbound_src,
        span_of(unbound_src, "b.read"),
        ".bind(",
        opts,
        Some("unbound-method"),
    );
    assert!(unbound_out.contains("b.read.bind(b)"), "{unbound_out}");

    let strict_opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };

    let throw_plain = "/** @throws {RangeError} */\nfunction risky(raw) { return new Array(raw); }\nfunction caller() { return risky(-1); }\ncaller();\n";
    let throw_plain_out = assert_action_sound(
        "may-throw-plain",
        "/m/throw_plain.js",
        throw_plain,
        rspan_of(throw_plain, "caller()"),
        "try { ... } catch",
        strict_opts,
        Some("may-throw"),
    );
    assert!(throw_plain_out.contains("try {"), "{throw_plain_out}");

    let throw_const = "/** @throws {RangeError} */\nfunction risky(raw) { return new Array(raw); }\nfunction caller() { return risky(-1); }\nconst parsed = caller();\nexport { parsed };\n";
    let throw_const_out = assert_action_sound(
        "may-throw-const",
        "/m/throw_const.js",
        throw_const,
        rspan_of(throw_const, "caller()"),
        "try { ... } catch",
        strict_opts,
        Some("may-throw"),
    );
    assert!(throw_const_out.contains("let parsed;"), "{throw_const_out}");

    let throw_export = "/** @throws {RangeError} */\nfunction risky(raw) { return new Array(raw); }\nfunction caller() { return risky(-1); }\nexport const parsed = caller();\n";
    let throw_export_out = assert_action_sound(
        "may-throw-export-const",
        "/m/throw_export.js",
        throw_export,
        rspan_of(throw_export, "caller()"),
        "try { ... } catch",
        strict_opts,
        Some("may-throw"),
    );
    assert!(
        throw_export_out.contains("export { parsed };"),
        "{throw_export_out}"
    );
    assert!(
        !throw_export_out.contains("try {\n  export "),
        "{throw_export_out}"
    );

    let throw_multiline = "/** @throws {RangeError} */\nfunction risky(raw) { return new Array(raw); }\nfunction caller(x) { return risky(x); }\nconst parsed = caller(\n  -1\n);\nexport { parsed };\n";
    let throw_multiline_out = assert_action_sound(
        "may-throw-multiline",
        "/m/throw_multiline.js",
        throw_multiline,
        rspan_of(throw_multiline, "caller("),
        "try { ... } catch",
        strict_opts,
        Some("may-throw"),
    );
    assert!(
        throw_multiline_out.contains("let parsed;"),
        "{throw_multiline_out}"
    );

    let typo_prop = "const cfg = { timeoutMs: 100 };\nexport const t = cfg.timeoutM;\n";
    let typo_prop_out = assert_action_sound(
        "property-typo-field",
        "/m/typo_prop.js",
        typo_prop,
        span_of(typo_prop, "cfg.timeoutM"),
        "timeoutMs",
        opts,
        Some("property-not-found"),
    );
    assert!(typo_prop_out.contains("cfg.timeoutMs"), "{typo_prop_out}");

    let typo_call = "const doc = { getText() { return 'hi'; } };\nexport const t = doc.getTxt();\n";
    let typo_call_out = assert_action_sound(
        "property-typo-call",
        "/m/typo_call.js",
        typo_call,
        span_of(typo_call, "doc.getTxt()"),
        "getText",
        opts,
        Some("property-not-found"),
    );
    assert!(typo_call_out.contains("doc.getText()"), "{typo_call_out}");

    let jsdoc_src = "export function addValues(a, b) {\n  return a + b;\n}\n";
    let jsdoc_out = assert_action_sound(
        "jsdoc-js",
        "/m/jsdoc.js",
        jsdoc_src,
        span_of(jsdoc_src, "addValues"),
        "Add inferred JSDoc annotation",
        opts,
        None,
    );
    assert!(jsdoc_out.contains("@param {any} a"), "{jsdoc_out}");
    assert!(!jsdoc_out.contains("/* unannotated */"), "{jsdoc_out}");

    let db2 = RootDatabase::new();
    let f2 = SourceFile::new(
        &db2,
        PathBuf::from("/m/jsdoc.js"),
        FileKind::Js,
        jsdoc_out.as_str().into(),
    );
    let second_actions = code_actions(&db2, f2, span_of(&jsdoc_out, "addValues"), opts);
    assert!(
        !second_actions
            .iter()
            .any(|a| a.title.contains("Add inferred JSDoc annotation")),
        "duplicate JSDoc action offered: {second_actions:?}"
    );

    let jsdoc_html = "<!doctype html><html><body><script type=\"module\">\nexport function mul(x, y) {\n  return x * y;\n}\n</script></body></html>\n";
    let jsdoc_html_out = assert_action_sound(
        "jsdoc-html",
        "/m/jsdoc.html",
        jsdoc_html,
        span_of(jsdoc_html, "mul"),
        "Add inferred JSDoc annotation",
        opts,
        None,
    );
    assert!(
        jsdoc_html_out.contains("@param {number | bigint} x"),
        "{jsdoc_html_out}"
    );
    assert!(
        !jsdoc_html_out.contains("/* unannotated */"),
        "{jsdoc_html_out}"
    );
}

#[test]
fn regex_poisoned_multifile_js_and_html_lsp_surface() {
    let mut db = RootDatabase::new();

    let chart_src = r#"function escapeAttr(s) {
  return String(s).replace(/"/g, '&quot;').replace(/can't/g, 'cannot');
}
export class SvgChartRenderer {
  buildChartModel(spec, options) {
    return { title: escapeAttr(spec.title), options };
  }
  createSvgElement(doc, spec) {
    const model = this.buildChartModel(spec, { compact: true });
    const tmpl = `chart:${model.title}`;
    return { doc, tmpl };
  }
}
"#;
    let service_src = r#"const re = /foo"bar/;
export class RpcServer {
  register(name, handler) {
    return { name, handler, re };
  }
}
export function createTaskPlatform() {
  const server = new RpcServer();
  server.register("ping", () => "pong");
  return server;
}
"#;
    let html_src = r#"<!doctype html>
<html>
<head>
<script type="importmap">
{
  "imports": {
    "chart": "./chart.js",
    "service": "./service.js"
  }
}
</script>
</head>
<body>
<script type="module">
import { SvgChartRenderer } from "chart";
import { createTaskPlatform } from "service";
const renderer = new SvgChartRenderer();
const el = renderer.createSvgElement(document, { title: "Demo" });
const platform = createTaskPlatform();
/** @param {Element | undefined} node */
function inspect(node) {
  return node.textContent;
}
export { el, platform, inspect };
</script>
</body>
</html>
"#;

    let chart_file = db.set_file(
        PathBuf::from("/ws/chart.js"),
        FileKind::Js,
        chart_src,
        Durability::LOW,
    );
    let service_file = db.set_file(
        PathBuf::from("/ws/service.js"),
        FileKind::Js,
        service_src,
        Durability::LOW,
    );
    let html_file = db.set_file(
        PathBuf::from("/ws/index.html"),
        FileKind::Html,
        html_src,
        Durability::LOW,
    );

    let sig_pos = chart_src.find("this.buildChartModel(spec, ").unwrap()
        + "this.buildChartModel(spec, ".len();
    let sig = signature_help(&db, chart_file, sig_pos as u32)
        .expect("signature_help on this.buildChartModel after quote regex");
    assert!(
        sig.signatures[0].label.contains("spec") && sig.signatures[0].label.contains("options"),
        "wrong signature: {:?}",
        sig.signatures[0]
    );
    assert_eq!(sig.active_parameter, 1);

    let truncated_service = service_src.replace(
        "server.register(\"ping\", () => \"pong\");",
        "server.register(\"ping\", ",
    );
    let db_mid = RootDatabase::new();
    let service_mid = SourceFile::new(
        &db_mid,
        PathBuf::from("/ws/service.js"),
        FileKind::Js,
        truncated_service.as_str().into(),
    );
    let mid_pos = truncated_service
        .find("server.register(\"ping\", ")
        .unwrap()
        + "server.register(\"ping\", ".len();
    let mid_sig = signature_help(&db_mid, service_mid, mid_pos as u32)
        .expect("mid-keystroke signature_help on server.register(");
    assert!(
        mid_sig.signatures[0].label.contains("name")
            && mid_sig.signatures[0].label.contains("handler"),
        "wrong mid-keystroke signature: {:?}",
        mid_sig.signatures[0]
    );
    assert_eq!(mid_sig.active_parameter, 1);

    let def_pos = html_src.find("createSvgElement(").unwrap() + 2;
    let def = goto_definition(&db, html_file, def_pos as u32)
        .expect("cross-importmap goto_definition on renderer.createSvgElement");
    assert_eq!(def.path, PathBuf::from("/ws/chart.js"));
    let expected_def_start = chart_src.find("createSvgElement(doc").unwrap() as u32;
    assert_eq!(def.span.start, expected_def_start);

    let import_spec_pos = html_src.find("\"chart\"").unwrap() + 2;
    let import_hover =
        hover(&db, html_file, import_spec_pos as u32).expect("hover on import specifier");
    assert!(
        import_hover.contents.contains("chart.js"),
        "unexpected import hover: {}",
        import_hover.contents
    );

    let fn_decl_pos = service_src.find("createTaskPlatform").unwrap() + 3;
    let fn_hover = hover(&db, service_file, fn_decl_pos as u32)
        .expect("hover on exported function declaration");
    assert!(
        fn_hover.contents.contains("createTaskPlatform"),
        "unexpected fn hover: {}",
        fn_hover.contents
    );

    let method_decl_pos = chart_src.find("buildChartModel(spec").unwrap() + 3;
    let method_hover =
        hover(&db, chart_file, method_decl_pos as u32).expect("hover on class method declaration");
    assert!(
        method_hover.contents.contains("buildChartModel"),
        "unexpected method hover: {}",
        method_hover.contents
    );

    let comp_html = html_src.replace("return node.textContent;", "return node.;");
    let db_comp = RootDatabase::new();
    let html_comp = SourceFile::new(
        &db_comp,
        PathBuf::from("/ws/index.html"),
        FileKind::Html,
        comp_html.as_str().into(),
    );
    let comp_pos = comp_html.find("node.;").unwrap() + "node.".len();
    let items = completions(&db_comp, html_comp, comp_pos as u32);
    assert!(
        !items.is_empty(),
        "expected completions for nullable Element | undefined"
    );
    let first = &items[0].label;
    assert!(
        first.bytes().any(|b| b.is_ascii_lowercase()),
        "expected lowercase/camelCase member ranked ahead of ALL_CAPS constants, got first={first:?}"
    );

    let class_ref_pos = chart_src.find("SvgChartRenderer").unwrap() + 3;
    let refs = find_references(&db, chart_file, class_ref_pos as u32);
    assert!(!refs.is_empty());

    let prep = prepare_rename(&db, chart_file, class_ref_pos as u32);
    assert_eq!(
        prep.as_ref().map(|p| p.placeholder.as_ref()),
        Some("SvgChartRenderer")
    );
    let edits =
        rename(&db, chart_file, class_ref_pos as u32, "RenamedChart").expect("rename edits");
    assert!(edits.contains_key(&PathBuf::from("/ws/chart.js")));
    assert!(edits.contains_key(&PathBuf::from("/ws/index.html")));

    let hints = inlay_hints(&db, html_file, None);
    assert!(!hints.is_empty());

    let syms = document_symbols(&db, chart_file);
    assert!(syms.iter().any(|s| s.name == "SvgChartRenderer"));
}
