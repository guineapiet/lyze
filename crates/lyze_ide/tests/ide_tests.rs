use std::path::PathBuf;

use lyze_db::{Durability, RootDatabase, SourceFile};
use lyze_hir::TextSpan;
use lyze_ide::{
    CheckOptions, CompletionKind, InlayHintKind, SymbolKind, completions, diagnostics,
    document_symbols, find_references, goto_definition, hover, inlay_hints, signature_help,
};

struct Fixture {
    db: RootDatabase,
    cursor_file: SourceFile,
    cursor_offset: u32,
}

fn fixture(spec: &str) -> Fixture {
    let mut db = RootDatabase::new();
    let mut current_path: Option<String> = None;
    let mut current_lines: Vec<&str> = Vec::new();
    let mut cursor: Option<(SourceFile, u32)> = None;

    let flush = |db: &mut RootDatabase,
                 path: Option<String>,
                 lines: &mut Vec<&str>,
                 cursor: &mut Option<(SourceFile, u32)>| {
        let Some(p) = path else {
            lines.clear();
            return;
        };
        let mut text = lines.join("\n");
        lines.clear();
        let marker_offset = text.find("$0").map(|idx| {
            text.replace_range(idx..idx + 2, "");
            idx as u32
        });
        let file = db
            .set_file_from_path(&p, text.as_str(), Durability::LOW)
            .unwrap();
        if let Some(off) = marker_offset {
            *cursor = Some((file, off));
        }
    };

    for line in spec.lines() {
        let marker = concat!("/", "/", "- ");
        if let Some(path) = line.strip_prefix(marker) {
            flush(
                &mut db,
                current_path.take(),
                &mut current_lines,
                &mut cursor,
            );
            current_path = Some(path.trim().to_string());
        } else {
            current_lines.push(line);
        }
    }
    flush(
        &mut db,
        current_path.take(),
        &mut current_lines,
        &mut cursor,
    );

    let (cursor_file, cursor_offset) = cursor.expect("fixture must contain $0 cursor marker");
    Fixture {
        db,
        cursor_file,
        cursor_offset,
    }
}

fn fixture_file(spec: &str, target_path: &str) -> (RootDatabase, SourceFile) {
    let mut db = RootDatabase::new();
    let marker = concat!("/", "/", "- ");
    let mut current_path: Option<String> = None;
    let mut current_lines: Vec<&str> = Vec::new();
    let mut target = None;

    let flush = |db: &mut RootDatabase,
                 path: Option<String>,
                 lines: &mut Vec<&str>,
                 target: &mut Option<SourceFile>| {
        let Some(p) = path else {
            lines.clear();
            return;
        };
        let text = lines.join("\n");
        lines.clear();
        let file = db
            .set_file_from_path(&p, text.as_str(), Durability::LOW)
            .unwrap();
        if p == target_path {
            *target = Some(file);
        }
    };

    for line in spec.lines() {
        if let Some(path) = line.strip_prefix(marker) {
            flush(
                &mut db,
                current_path.take(),
                &mut current_lines,
                &mut target,
            );
            current_path = Some(path.trim().to_string());
        } else {
            current_lines.push(line);
        }
    }
    flush(
        &mut db,
        current_path.take(),
        &mut current_lines,
        &mut target,
    );

    (db, target.expect("target file not found in fixture"))
}

#[test]
fn diagnostics_parity_with_check() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "const el = document.querySelector('input');\n",
        "el.val$0ue;\n",
    ));
    let ide_diags = diagnostics(&f.db, f.cursor_file, CheckOptions::default());
    let check_diags =
        lyze_check::check_file_with_options(&f.db, f.cursor_file, CheckOptions::default());
    assert_eq!(ide_diags, check_diags);
    assert_eq!(ide_diags.len(), 1);
    assert_eq!(ide_diags[0].code, "nullable-access");
}

#[test]
fn hover_js_var_function_and_expression() {
    let f_var = fixture(concat!("/", "/", "- /main.js\n", "const count$0 = 42;\n",));
    let h = hover(&f_var.db, f_var.cursor_file, f_var.cursor_offset).unwrap();
    assert_eq!(h.contents, "```js\n(const) count: 42\n```");

    let f_fn = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "function greet$0() { return 'hi'; }\n",
    ));
    let h2 = hover(&f_fn.db, f_fn.cursor_file, f_fn.cursor_offset).unwrap();
    assert_eq!(h2.contents, "```js\n(function) greet: () => string\n```");

    let f_expr = fixture(concat!("/", "/", "- /main.js\n", "const x = 1 $0+ 2;\n",));
    let h3 = hover(&f_expr.db, f_expr.cursor_file, f_expr.cursor_offset).unwrap();
    assert_eq!(h3.contents, "```js\n3\n```");
}

#[test]
fn hover_html_script_src_importmap_inline_and_markup() {
    let f_inline = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<div>hello</div>\n",
        "<script>const title$0 = 'lyze';</script>\n",
    ));
    let h = hover(&f_inline.db, f_inline.cursor_file, f_inline.cursor_offset).unwrap();
    assert_eq!(h.contents, "```js\n(const) title: \"lyze\"\n```");

    let f_src = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "var ok = 1;\n",
        "/",
        "/",
        "- /index.html\n",
        r#"<script src="./ap$0p.js"></script>"#,
        "\n",
    ));
    let h_src = hover(&f_src.db, f_src.cursor_file, f_src.cursor_offset).unwrap();
    assert!(h_src.contents.contains("/app.js"), "{h_src:?}");

    let f_map = fixture(concat!(
        "/",
        "/",
        "- /vendor/lib.js\n",
        "export const x = 1;\n",
        "/",
        "/",
        "- /index.html\n",
        r#"<script type="importmap">{ "imports": { "lib": "./vendor/$0lib.js" } }</script>"#,
        "\n",
    ));
    let h_map = hover(&f_map.db, f_map.cursor_file, f_map.cursor_offset).unwrap();
    assert!(h_map.contents.contains("/vendor/lib.js"), "{h_map:?}");

    let f_markup = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<div class=\"box\">hel$0lo</div>\n",
        "<script>const x = 1;</script>\n",
    ));
    assert!(hover(&f_markup.db, f_markup.cursor_file, f_markup.cursor_offset).is_none());
}

#[test]
fn goto_definition_local_esm_html_src_importmap_and_classic_global() {
    let f_local = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const value = 10;\n",
        "const copy = val$0ue;\n",
    ));
    let loc = goto_definition(&f_local.db, f_local.cursor_file, f_local.cursor_offset).unwrap();
    assert_eq!(loc.path, PathBuf::from("/main.js"));
    assert_eq!(
        &f_local
            .db
            .file_for_path(&loc.path)
            .unwrap()
            .text(&f_local.db)[loc.span.start as usize..loc.span.end as usize],
        "value"
    );

    let f_esm = fixture(concat!(
        "/",
        "/",
        "- /math.js\n",
        "export function add(a, b) { return a + b; }\n",
        "/",
        "/",
        "- /main.js\n",
        "import { add } from './math.js';\n",
        "add$0(1, 2);\n",
    ));
    let loc_esm = goto_definition(&f_esm.db, f_esm.cursor_file, f_esm.cursor_offset).unwrap();
    assert_eq!(loc_esm.path, PathBuf::from("/math.js"));
    let math_text = f_esm
        .db
        .file_for_path(&loc_esm.path)
        .unwrap()
        .text(&f_esm.db);
    assert_eq!(
        &math_text[loc_esm.span.start as usize..loc_esm.span.end as usize],
        "add"
    );

    let f_src = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "var ready = true;\n",
        "/",
        "/",
        "- /index.html\n",
        r#"<script src="./a$0pp.js"></script>"#,
        "\n",
    ));
    let loc_src = goto_definition(&f_src.db, f_src.cursor_file, f_src.cursor_offset).unwrap();
    assert_eq!(loc_src.path, PathBuf::from("/app.js"));
    assert_eq!(loc_src.span, TextSpan::new(0, 0));

    let f_map = fixture(concat!(
        "/",
        "/",
        "- /lib/util.js\n",
        "export const util = 1;\n",
        "/",
        "/",
        "- /index.html\n",
        r#"<script type="importmap">{ "imports": { "util": "./lib/$0util.js" } }</script>"#,
        "\n",
    ));
    let loc_map = goto_definition(&f_map.db, f_map.cursor_file, f_map.cursor_offset).unwrap();
    assert_eq!(loc_map.path, PathBuf::from("/lib/util.js"));
    assert_eq!(loc_map.span, TextSpan::new(0, 0));

    let f_global = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>const shared = 123;</script>\n",
        "<script>console.log(sha$0red);</script>\n",
    ));
    let loc_global =
        goto_definition(&f_global.db, f_global.cursor_file, f_global.cursor_offset).unwrap();
    assert_eq!(loc_global.path, PathBuf::from("/index.html"));
    let html_text = f_global.cursor_file.text(&f_global.db);
    assert_eq!(
        &html_text[loc_global.span.start as usize..loc_global.span.end as usize],
        "shared"
    );
}

#[test]
fn inlay_hints_js_and_html_and_range_filter() {
    let (db_js, js_file) = fixture_file(
        concat!(
            "/",
            "/",
            "- /main.js\n",
            "const n = 42;\n",
            "let msg = 'hi';\n",
            "function f(x) { const y = x; return y; }\n",
        ),
        "/main.js",
    );
    let hints = inlay_hints(&db_js, js_file, None);
    let labels: Vec<&str> = hints.iter().map(|h| h.label.as_str()).collect();
    assert_eq!(labels, vec![": 42", ": \"hi\""]);
    assert!(hints.iter().all(|h| h.kind == InlayHintKind::Type));

    let first_only = inlay_hints(&db_js, js_file, Some(TextSpan::new(0, 10)));
    assert_eq!(first_only.len(), 1);
    assert_eq!(first_only[0].label, ": 42");

    let (db_html, html_file) = fixture_file(
        concat!(
            "/",
            "/",
            "- /index.html\n",
            "<h1>hi</h1>\n",
            "<script>const count = 7;</script>\n",
        ),
        "/index.html",
    );
    let html_hints = inlay_hints(&db_html, html_file, None);
    assert_eq!(html_hints.len(), 1);
    assert_eq!(html_hints[0].label, ": 7");
    let text = html_file.text(&db_html);
    assert_eq!(
        &text[..html_hints[0].offset as usize],
        "<h1>hi</h1>\n<script>const count"
    );
}

#[test]
fn completions_broken_member_dot_identifier_script_src_and_markup() {
    let f_el = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const el = document.querySelector('input');\n",
        "el.$0\n",
    ));
    let el_items = completions(&f_el.db, f_el.cursor_file, f_el.cursor_offset);
    let el_labels: Vec<&str> = el_items.iter().map(|i| i.label.as_str()).collect();
    assert!(el_labels.contains(&"value"), "{el_labels:?}");
    assert!(el_labels.contains(&"checked"), "{el_labels:?}");
    assert!(el_labels.contains(&"focus"), "{el_labels:?}");
    assert!(
        el_items
            .iter()
            .any(|i| i.label == "focus" && i.kind == CompletionKind::Method)
    );
    assert!(
        el_items
            .iter()
            .any(|i| i.label == "value" && i.kind == CompletionKind::Property)
    );

    let f_arr = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const arr = [1, 2, 3];\n",
        "arr.$0\n",
    ));
    let arr_items = completions(&f_arr.db, f_arr.cursor_file, f_arr.cursor_offset);
    let arr_labels: Vec<&str> = arr_items.iter().map(|i| i.label.as_str()).collect();
    assert!(arr_labels.contains(&"map"), "{arr_labels:?}");
    assert!(arr_labels.contains(&"filter"), "{arr_labels:?}");
    assert!(arr_labels.contains(&"push"), "{arr_labels:?}");

    let f_ident = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const myCounter = 1;\n",
        "myC$0\n",
    ));
    let ident_items = completions(&f_ident.db, f_ident.cursor_file, f_ident.cursor_offset);
    assert!(ident_items.iter().any(|i| i.label == "myCounter"));

    let f_doc = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>document.qu$0</script>\n",
    ));
    let doc_items = completions(&f_doc.db, f_doc.cursor_file, f_doc.cursor_offset);
    let doc_labels: Vec<&str> = doc_items.iter().map(|i| i.label.as_str()).collect();
    assert!(doc_labels.contains(&"querySelector"), "{doc_labels:?}");
    assert!(doc_labels.contains(&"querySelectorAll"), "{doc_labels:?}");

    let f_src = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "var a = 1;\n",
        "/",
        "/",
        "- /helper.mjs\n",
        "export const h = 1;\n",
        "/",
        "/",
        "- /index.html\n",
        r#"<script src="./$0"></script>"#,
        "\n",
    ));
    let src_items = completions(&f_src.db, f_src.cursor_file, f_src.cursor_offset);
    let src_labels: Vec<&str> = src_items.iter().map(|i| i.label.as_str()).collect();
    assert!(src_labels.contains(&"./app.js"), "{src_labels:?}");
    assert!(src_labels.contains(&"./helper.mjs"), "{src_labels:?}");
    assert!(src_items.iter().all(|i| i.kind == CompletionKind::File));

    let f_markup = fixture(concat!("/", "/", "- /index.html\n", "<div>$0</div>\n",));
    assert!(completions(&f_markup.db, f_markup.cursor_file, f_markup.cursor_offset).is_empty());
}

#[test]
fn find_references_local_html_cross_script_and_cross_file() {
    let f_local = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const item$0 = 1;\n",
        "const a = item + item;\n",
    ));
    let local_refs = find_references(&f_local.db, f_local.cursor_file, f_local.cursor_offset);
    assert_eq!(local_refs.len(), 3, "{local_refs:?}");

    let f_html = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>const total$0 = 1;</script>\n",
        "<script>console.log(total + total);</script>\n",
    ));
    let html_refs = find_references(&f_html.db, f_html.cursor_file, f_html.cursor_offset);
    assert_eq!(html_refs.len(), 3, "{html_refs:?}");

    let f_cross = fixture(concat!(
        "/",
        "/",
        "- /lib.js\n",
        "export function helper$0() { return 1; }\n",
        "/",
        "/",
        "- /main.js\n",
        "import { helper } from './lib.js';\n",
        "helper();\n",
    ));
    let cross_refs = find_references(&f_cross.db, f_cross.cursor_file, f_cross.cursor_offset);
    assert_eq!(cross_refs.len(), 3, "{cross_refs:?}");
    assert!(cross_refs.iter().any(|l| l.path == *"/lib.js"));
    assert_eq!(
        cross_refs.iter().filter(|l| l.path == *"/main.js").count(),
        2
    );
}

#[test]
fn document_symbols_js_and_html() {
    let (db_js, js_file) = fixture_file(
        concat!(
            "/",
            "/",
            "- /main.js\n",
            "const version = 1;\n",
            "function init() {}\n",
            "class App {}\n",
        ),
        "/main.js",
    );
    let syms = document_symbols(&db_js, js_file);
    let summary: Vec<(&str, SymbolKind)> = syms.iter().map(|s| (s.name.as_str(), s.kind)).collect();
    assert_eq!(
        summary,
        vec![
            ("version", SymbolKind::Variable),
            ("init", SymbolKind::Function),
            ("App", SymbolKind::Class),
        ]
    );

    let (db_html, html_file) = fixture_file(
        concat!(
            "/",
            "/",
            "- /index.html\n",
            "<script>const a = 1;</script>\n",
            "<script type=\"module\">function run() {}</script>\n",
        ),
        "/index.html",
    );
    let html_syms = document_symbols(&db_html, html_file);
    let html_summary: Vec<(&str, SymbolKind)> = html_syms
        .iter()
        .map(|s| (s.name.as_str(), s.kind))
        .collect();
    assert_eq!(
        html_summary,
        vec![("a", SymbolKind::Variable), ("run", SymbolKind::Function)]
    );
}

#[test]
fn hover_jsdoc_summary_and_deprecated_local_imported_and_html() {
    let f_local = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "/",
        "**\n",
        " * Adds two numbers.\n",
        " * @param {number} a\n",
        " * @param {number} b\n",
        " * @returns {number}\n",
        " * @deprecated Use sum instead\n",
        " *",
        "/\n",
        "function add$0(a, b) { return a + b; }\n",
    ));
    let h_local = hover(&f_local.db, f_local.cursor_file, f_local.cursor_offset).unwrap();
    assert!(
        h_local.contents.contains("Adds two numbers."),
        "{h_local:?}"
    );
    assert!(
        h_local.contents.contains("**Deprecated:** Use sum instead"),
        "{h_local:?}"
    );

    let f_import = fixture(concat!(
        "/",
        "/",
        "- /math.js\n",
        "/",
        "**\n",
        " * Multiplies values.\n",
        " * @param {number} a\n",
        " * @param {number} b\n",
        " * @returns {number}\n",
        " * @deprecated\n",
        " *",
        "/\n",
        "export function mul(a, b) { return a * b; }\n",
        "/",
        "/",
        "- /main.js\n",
        "import { mul } from './math.js';\n",
        "mul$0(2, 3);\n",
    ));
    let h_import = hover(&f_import.db, f_import.cursor_file, f_import.cursor_offset).unwrap();
    assert!(
        h_import.contents.contains("Multiplies values."),
        "{h_import:?}"
    );
    assert!(h_import.contents.contains("**Deprecated**"), "{h_import:?}");

    let f_html = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>\n",
        "/",
        "**\n",
        " * Greets a user.\n",
        " * @deprecated Use hello\n",
        " *",
        "/\n",
        "function greet() { return 'hi'; }\n",
        "gre$0et();\n",
        "</script>\n",
    ));
    let h_html = hover(&f_html.db, f_html.cursor_file, f_html.cursor_offset).unwrap();
    assert!(h_html.contents.contains("Greets a user."), "{h_html:?}");
    assert!(
        h_html.contents.contains("**Deprecated:** Use hello"),
        "{h_html:?}"
    );
}

#[test]
fn signature_help_local_jsdoc_and_html_overloaded_dom() {
    let f_local = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "/",
        "**\n",
        " * Adds two numbers.\n",
        " * @param {number} a\n",
        " * @param {number} b\n",
        " * @returns {number}\n",
        " *",
        "/\n",
        "function add(a, b) { return a + b; }\n",
        "add(1, $0\n",
    ));
    let sh = signature_help(&f_local.db, f_local.cursor_file, f_local.cursor_offset).unwrap();
    assert_eq!(sh.active_parameter, 1);
    assert_eq!(sh.signatures.len(), 1);
    assert_eq!(sh.signatures[0].label, "(a: number, b: number) => number");
    assert_eq!(
        sh.signatures[0].documentation.as_deref(),
        Some("Adds two numbers.")
    );
    assert_eq!(sh.signatures[0].params.len(), 2);
    assert_eq!(sh.signatures[0].params[0].label, "a: number");
    assert_eq!(sh.signatures[0].params[1].label, "b: number");

    let f_nested = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "function add(a, b) { return a + b; }\n",
        "add('a, b', $0\n",
    ));
    let sh_nested =
        signature_help(&f_nested.db, f_nested.cursor_file, f_nested.cursor_offset).unwrap();
    assert_eq!(sh_nested.active_parameter, 1);

    let f_html = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>document.querySelector($0</script>\n",
    ));
    let sh_html = signature_help(&f_html.db, f_html.cursor_file, f_html.cursor_offset).unwrap();
    assert!(
        sh_html.signatures.len() > 1,
        "expected overloaded querySelector signatures, got: {sh_html:?}"
    );
    assert_eq!(sh_html.active_parameter, 0);

    let f_markup = fixture(concat!("/", "/", "- /index.html\n", "<div>($0</div>\n",));
    assert!(signature_help(&f_markup.db, f_markup.cursor_file, f_markup.cursor_offset).is_none());
}

#[test]
fn chained_member_and_call_result_and_this_completions() {
    let f_chain = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const a = { b: { alpha: 1, beta: 'x' } };\n",
        "a.b.$0\n",
    ));
    let chain_items = completions(&f_chain.db, f_chain.cursor_file, f_chain.cursor_offset);
    let chain_labels: Vec<&str> = chain_items.iter().map(|i| i.label.as_str()).collect();
    assert!(chain_labels.contains(&"alpha"), "{chain_labels:?}");
    assert!(chain_labels.contains(&"beta"), "{chain_labels:?}");

    let f_call = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "document.querySelector(\"input\")?.$0\n",
    ));
    let call_items = completions(&f_call.db, f_call.cursor_file, f_call.cursor_offset);
    let call_labels: Vec<&str> = call_items.iter().map(|i| i.label.as_str()).collect();
    assert!(call_labels.contains(&"value"), "{call_labels:?}");
    assert!(call_labels.contains(&"checked"), "{call_labels:?}");
    assert!(call_labels.contains(&"focus"), "{call_labels:?}");
    assert!(call_labels.contains(&"style"), "{call_labels:?}");

    let f_call_html = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>document.querySelector(\"input\")?.$0</script>\n",
    ));
    let call_html_items = completions(
        &f_call_html.db,
        f_call_html.cursor_file,
        f_call_html.cursor_offset,
    );
    let call_html_labels: Vec<&str> = call_html_items.iter().map(|i| i.label.as_str()).collect();
    assert!(call_html_labels.contains(&"value"), "{call_html_labels:?}");
    assert!(call_html_labels.contains(&"focus"), "{call_html_labels:?}");

    let f_this = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "class C {\n",
        "  foo = 1;\n",
        "  bar() {\n",
        "    this.$0\n",
        "  }\n",
        "}\n",
    ));
    let this_items = completions(&f_this.db, f_this.cursor_file, f_this.cursor_offset);
    let this_labels: Vec<&str> = this_items.iter().map(|i| i.label.as_str()).collect();
    assert!(this_labels.contains(&"foo"), "{this_labels:?}");
    assert!(this_labels.contains(&"bar"), "{this_labels:?}");
}

#[test]
fn html_script_completion_with_earlier_syntax_error() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>\n",
        "const bad = ;\n",
        "const obj = { alpha: 1, beta: 2 };\n",
        "obj.$0\n",
        "</script>\n",
    ));
    let items = completions(&f.db, f.cursor_file, f.cursor_offset);
    let labels: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
    assert!(labels.contains(&"alpha"), "{labels:?}");
    assert!(labels.contains(&"beta"), "{labels:?}");
}

#[test]
fn goto_definition_chained_reexports_named_and_default() {
    let f_named = fixture(concat!(
        "/",
        "/",
        "- /c.js\n",
        "export function target() { return 42; }\n",
        "/",
        "/",
        "- /b.js\n",
        "export { target } from './c.js';\n",
        "/",
        "/",
        "- /a.js\n",
        "import { target } from './b.js';\n",
        "tar$0get();\n",
    ));
    let loc_named =
        goto_definition(&f_named.db, f_named.cursor_file, f_named.cursor_offset).unwrap();
    assert_eq!(loc_named.path, PathBuf::from("/c.js"));
    let c_text = f_named
        .db
        .file_for_path(&loc_named.path)
        .unwrap()
        .text(&f_named.db);
    assert_eq!(
        &c_text[loc_named.span.start as usize..loc_named.span.end as usize],
        "target"
    );

    let f_star = fixture(concat!(
        "/",
        "/",
        "- /c.js\n",
        "export const deep = 99;\n",
        "/",
        "/",
        "- /b.js\n",
        "export * from './c.js';\n",
        "/",
        "/",
        "- /a.js\n",
        "import { deep } from './b.js';\n",
        "de$0ep;\n",
    ));
    let loc_star = goto_definition(&f_star.db, f_star.cursor_file, f_star.cursor_offset).unwrap();
    assert_eq!(loc_star.path, PathBuf::from("/c.js"));

    let f_default = fixture(concat!(
        "/",
        "/",
        "- /c.js\n",
        "export default function main() { return 1; }\n",
        "/",
        "/",
        "- /b.js\n",
        "export { default } from './c.js';\n",
        "/",
        "/",
        "- /a.js\n",
        "import main from './b.js';\n",
        "ma$0in();\n",
    ));
    let loc_default = goto_definition(
        &f_default.db,
        f_default.cursor_file,
        f_default.cursor_offset,
    )
    .unwrap();
    assert_eq!(loc_default.path, PathBuf::from("/c.js"));
}

#[test]
fn hover_arr_map_and_importmap_key() {
    let f_map = fixture(concat!(
        "/",
        "/",
        "- /main.js\n",
        "const arr = [1, 2, 3];\n",
        "const m = arr.m$0ap(x => x * 2);\n",
    ));
    let h_map = hover(&f_map.db, f_map.cursor_file, f_map.cursor_offset).unwrap();
    assert!(
        !h_map.contents.contains("unknown"),
        "expected method signature, got: {h_map:?}"
    );
    assert!(
        h_map.contents.contains("=>"),
        "expected function signature, got: {h_map:?}"
    );

    let f_im = fixture(concat!(
        "/",
        "/",
        "- /vendor/lib.js\n",
        "export const x = 1;\n",
        "/",
        "/",
        "- /index.html\n",
        r#"<script type="importmap">{ "imports": { "l$0ib": "./vendor/lib.js" } }</script>"#,
        "\n",
    ));
    let h_im = hover(&f_im.db, f_im.cursor_file, f_im.cursor_offset).unwrap();
    assert!(h_im.contents.contains("/vendor/lib.js"), "{h_im:?}");
}

#[test]
fn hover_flow_sensitive_guards_and_dual_view_lifecycle() {
    let f_a = fixture(concat!(
        "/",
        "/",
        "- /add.js\n",
        "function add(a, b) {\n",
        "  if (typeof a !== 'string' || typeof b !== 'string') throw new TypeError();\n",
        "  return a$0 + b;\n",
        "}\n",
    ));
    let h_a = hover(&f_a.db, f_a.cursor_file, f_a.cursor_offset).unwrap();
    assert!(
        h_a.contents.contains("(param) a: string"),
        "expected narrowed flow hover for a, got: {h_a:?}"
    );

    let f_b = fixture(concat!(
        "/",
        "/",
        "- /add.js\n",
        "function add(a, b) {\n",
        "  if (typeof a !== 'string' || typeof b !== 'string') throw new TypeError();\n",
        "  return a + b$0;\n",
        "}\n",
    ));
    let h_b = hover(&f_b.db, f_b.cursor_file, f_b.cursor_offset).unwrap();
    assert!(
        h_b.contents.contains("(param) b: string"),
        "expected narrowed flow hover for b, got: {h_b:?}"
    );

    let f_decl = fixture(concat!(
        "/",
        "/",
        "- /life.js\n",
        "let x$0 = null;\n",
        "x = 'hello';\n",
        "console.log(x.length);\n",
    ));
    let h_decl = hover(&f_decl.db, f_decl.cursor_file, f_decl.cursor_offset).unwrap();
    assert_eq!(
        h_decl.contents,
        "```js\n(let) x: null (\"hello\" | null)\n```"
    );

    let f_use = fixture(concat!(
        "/",
        "/",
        "- /life.js\n",
        "let x = null;\n",
        "x = 'hello';\n",
        "console.log(x$0.length);\n",
    ));
    let h_use = hover(&f_use.db, f_use.cursor_file, f_use.cursor_offset).unwrap();
    assert_eq!(
        h_use.contents,
        "```js\n(let) x: \"hello\" (\"hello\" | null)\n```"
    );

    let hints = inlay_hints(&f_use.db, f_use.cursor_file, None);
    assert_eq!(hints.len(), 1);
    assert_eq!(hints[0].label, ": \"hello\" | null");
}

#[test]
fn slice3_hover_and_signature_help_throw_display() {
    let f_fn = fixture(concat!(
        "/",
        "/",
        "- /div.js\n",
        "function div$0ide(a, b) {\n",
        "  if (b === 0) throw new RangeError('zero');\n",
        "  return a / b;\n",
        "}\n",
        "divide(10, 2);\n",
    ));
    let h_fn = hover(&f_fn.db, f_fn.cursor_file, f_fn.cursor_offset).unwrap();
    assert!(
        h_fn.contents.contains("may throw: RangeError"),
        "expected may throw in fn hover, got: {}",
        h_fn.contents
    );

    let f_sig = fixture(concat!(
        "/",
        "/",
        "- /div.js\n",
        "function divide(a, b) {\n",
        "  if (b === 0) throw new RangeError('zero');\n",
        "  return a / b;\n",
        "}\n",
        "divide($0);\n",
    ));
    let sig = signature_help(&f_sig.db, f_sig.cursor_file, f_sig.cursor_offset).unwrap();
    let doc = sig.signatures[0].documentation.as_deref().unwrap_or("");
    assert!(
        doc.contains("may throw: RangeError"),
        "expected may throw in signatureHelp doc, got: {doc}"
    );
}

#[test]
fn wave_a_user_scenario_hover_add_divide_another_scale() {
    let f_add = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function ad$0d(a, b) {\n",
        "  if (typeof a !== 'string' || typeof b !== 'string') throw new TypeError('str');\n",
        "  return a + b;\n",
        "}\n",
    ));
    let h_add = hover(&f_add.db, f_add.cursor_file, f_add.cursor_offset).unwrap();
    assert_eq!(
        h_add.contents,
        "```js\n(function) add: (a: string, b: string) => string\n```"
    );

    let f_div = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function div$0ide(a, b) {\n",
        "  if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('num');\n",
        "  if (b === 0) throw new RangeError('zero');\n",
        "  return a / b;\n",
        "}\n",
    ));
    let h_div = hover(&f_div.db, f_div.cursor_file, f_div.cursor_offset).unwrap();
    assert_eq!(
        h_div.contents,
        "```js\n(function) divide: (a: number, b: number (!= 0)) => number\n// may throw: RangeError\n```"
    );

    let f_other = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function divide(a, b) {\n",
        "  if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('num');\n",
        "  if (b === 0) throw new RangeError('zero');\n",
        "  return a / b;\n",
        "}\n",
        "function another$0Function(a, b) {\n",
        "  if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('num');\n",
        "  if (b === 0) return 0;\n",
        "  return divide(a, b);\n",
        "}\n",
    ));
    let h_other = hover(&f_other.db, f_other.cursor_file, f_other.cursor_offset).unwrap();
    assert!(
        !h_other.contents.contains("RangeError"),
        "anotherFunction should discharge RangeError, got: {}",
        h_other.contents
    );
    assert!(
        !h_other.contents.contains("TypeError"),
        "anotherFunction should omit GuardCheck TypeError, got: {}",
        h_other.contents
    );

    let f_scale = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function sc$0ale(b) {\n",
        "  if (b > 10 || b < 0) throw new RangeError('range');\n",
        "  b = b * 10;\n",
        "  return b;\n",
        "}\n",
    ));
    let h_scale = hover(&f_scale.db, f_scale.cursor_file, f_scale.cursor_offset).unwrap();
    assert_eq!(
        h_scale.contents,
        "```js\n(function) scale: (b: number ([0, 10])) => number ([0, 100])\n// may throw: RangeError\n```"
    );
}

#[test]
fn call_site_hover_on_callee_identifier_reflects_discharged_throws() {
    let f_safe = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function div(a, b) {\n",
        "  if (b === 0) throw new RangeError('b cannot be 0');\n",
        "  return a / b;\n",
        "}\n",
        "const y2 = Math.random() + 0.5;\n",
        "const ok = d$0iv(1, y2);\n",
    ));
    let h_safe = hover(&f_safe.db, f_safe.cursor_file, f_safe.cursor_offset).unwrap();
    assert!(
        h_safe.contents.contains("// throws: never"),
        "expected call-site throws: never, got: {}",
        h_safe.contents
    );
    assert!(
        !h_safe.contents.contains("may throw"),
        "should not show declared may throw when discharged, got: {}",
        h_safe.contents
    );

    let f_may = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function div(a, b) {\n",
        "  if (b === 0) throw new RangeError('b cannot be 0');\n",
        "  return a / b;\n",
        "}\n",
        "const y = Math.random() - 0.5;\n",
        "const bad = d$0iv(1, y);\n",
    ));
    let h_may = hover(&f_may.db, f_may.cursor_file, f_may.cursor_offset).unwrap();
    assert!(
        h_may.contents.contains("// may throw: RangeError"),
        "expected call-site may throw: RangeError, got: {}",
        h_may.contents
    );

    let f_clean = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function add(a, b) {\n",
        "  return a + b;\n",
        "}\n",
        "const z = a$0dd(1, 2);\n",
    ));
    let h_clean = hover(&f_clean.db, f_clean.cursor_file, f_clean.cursor_offset).unwrap();
    assert!(
        !h_clean.contents.contains("throws:"),
        "non-throwing function call should not add throws line, got: {}",
        h_clean.contents
    );
}

#[test]
fn hover_range_error_in_js_shows_mdn_docstring() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function div(a, b) {\n",
        "  if (b === 0) throw new Range$0Error('b cannot be 0');\n",
        "  return a / b;\n",
        "}\n",
    ));
    let h = hover(&f.db, f.cursor_file, f.cursor_offset).expect("expected hover on RangeError");
    assert!(
        !h.contents.contains("unknown"),
        "expected non-unknown hover for RangeError, got: {}",
        h.contents
    );
    assert!(
        h.contents.contains("RangeError"),
        "expected RangeError in hover, got: {}",
        h.contents
    );
    assert!(
        h.contents.contains("developer.mozilla.org"),
        "expected MDN link in RangeError hover, got: {}",
        h.contents
    );
}

#[test]
fn hover_range_error_in_html_module_shows_mdn_docstring() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<!doctype html><html><body><script type=\"module\">\n",
        "throw new Range$0Error('bad value');\n",
        "</script></body></html>\n",
    ));
    let h = hover(&f.db, f.cursor_file, f.cursor_offset).expect("expected hover on RangeError");
    assert!(
        !h.contents.contains("unknown"),
        "expected non-unknown hover for RangeError, got: {}",
        h.contents
    );
    assert!(
        h.contents.contains("RangeError"),
        "expected RangeError in hover, got: {}",
        h.contents
    );
    assert!(
        h.contents.contains("developer.mozilla.org"),
        "expected MDN link in RangeError hover, got: {}",
        h.contents
    );
}

#[test]
fn hover_canvas_members_in_html_show_mdn_docstrings() {
    let f_ctx = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<!doctype html><html><body><script>\n",
        "const canvas = document.createElement('canvas');\n",
        "canvas.get$0Context('2d');\n",
        "</script></body></html>\n",
    ));
    let h_ctx = hover(&f_ctx.db, f_ctx.cursor_file, f_ctx.cursor_offset)
        .expect("expected hover on getContext");
    assert!(
        h_ctx.contents.contains("developer.mozilla.org"),
        "expected MDN link in getContext hover, got: {}",
        h_ctx.contents
    );

    let f_ev = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<!doctype html><html><body><script>\n",
        "const canvas = document.createElement('canvas');\n",
        "canvas.add$0EventListener('click', () => {});\n",
        "</script></body></html>\n",
    ));
    let h_ev = hover(&f_ev.db, f_ev.cursor_file, f_ev.cursor_offset)
        .expect("expected hover on addEventListener");
    assert!(
        h_ev.contents.contains("developer.mozilla.org"),
        "expected MDN link in addEventListener hover, got: {}",
        h_ev.contents
    );
}

#[test]
fn goto_def_builtins_materializes_dts_with_exact_span() {
    for (src, expected_word) in [
        ("throw new Range$0Error('x');\n", "RangeError"),
        ("document.query$0Selector('div');\n", "querySelector"),
        (
            "const canvas = document.createElement('canvas');\ncanvas.add$0EventListener('click', () => {});\n",
            "addEventListener",
        ),
    ] {
        let spec = format!(
            "{}{}{}- /index.html\n<script>\n{src}</script>\n",
            "/", "/", ""
        );
        let f = fixture(&spec);
        let loc = goto_definition(&f.db, f.cursor_file, f.cursor_offset)
            .unwrap_or_else(|| panic!("expected goto_definition for {expected_word}"));
        let text = std::fs::read_to_string(&loc.path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", loc.path.display()));
        let slice = &text[loc.span.start as usize..loc.span.end as usize];
        assert!(
            slice.contains(expected_word),
            "expected {expected_word} in def slice, got: {slice}"
        );
    }
}

#[test]
fn signature_help_builtins_include_mdn_documentation() {
    let f_err = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "throw new RangeError($0);\n",
    ));
    let sig_err = signature_help(&f_err.db, f_err.cursor_file, f_err.cursor_offset)
        .expect("expected signature help for new RangeError(");
    assert!(
        !sig_err.signatures.is_empty(),
        "expected at least one signature for RangeError"
    );
    let doc_err = sig_err.signatures[0].documentation.as_deref().unwrap_or("");
    assert!(
        doc_err.contains("developer.mozilla.org"),
        "expected MDN doc in RangeError signature help, got: {doc_err}"
    );

    let f_qs = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>\n",
        "document.querySelector($0);\n",
        "</script>\n",
    ));
    let sig_qs = signature_help(&f_qs.db, f_qs.cursor_file, f_qs.cursor_offset)
        .expect("expected signature help for document.querySelector(");
    assert!(
        !sig_qs.signatures.is_empty(),
        "expected at least one signature for querySelector"
    );
    let doc_qs = sig_qs.signatures[0].documentation.as_deref().unwrap_or("");
    assert!(
        doc_qs.contains("developer.mozilla.org"),
        "expected MDN doc in querySelector signature help, got: {doc_qs}"
    );
}

#[test]
fn completions_canvas_members_include_mdn_documentation() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script>\n",
        "const canvas = document.createElement('canvas');\n",
        "canvas.$0\n",
        "</script>\n",
    ));
    let items = completions(&f.db, f.cursor_file, f.cursor_offset);
    for expected in ["getContext", "width", "height", "addEventListener"] {
        let item = items
            .iter()
            .find(|i| i.label == expected)
            .unwrap_or_else(|| panic!("missing canvas completion {expected}"));
        let doc = item.documentation.as_deref().unwrap_or("");
        assert!(
            !doc.is_empty(),
            "expected non-empty documentation for canvas.{expected}"
        );
    }
}

#[test]
fn hover_and_signature_help_display_may_reject_and_may_throw() {
    let f_fetch = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "const p = fet$0ch('/api');\n",
    ));
    let h_fetch = hover(&f_fetch.db, f_fetch.cursor_file, f_fetch.cursor_offset)
        .expect("expected hover for fetch");
    assert!(
        h_fetch
            .contents
            .contains("// may reject: AbortError | NotAllowedError | TypeError"),
        "expected may reject line in fetch hover, got:\n{}",
        h_fetch.contents
    );
    assert!(
        h_fetch.contents.contains("developer.mozilla.org"),
        "expected MDN reference in fetch hover, got:\n{}",
        h_fetch.contents
    );

    let f_sig = fixture(concat!("/", "/", "- /app.js\n", "fetch($0);\n",));
    let sig_fetch = signature_help(&f_sig.db, f_sig.cursor_file, f_sig.cursor_offset)
        .expect("expected signature help for fetch(");
    let doc_fetch = sig_fetch.signatures[0]
        .documentation
        .as_deref()
        .unwrap_or("");
    assert!(
        doc_fetch.contains("may reject: AbortError | NotAllowedError | TypeError"),
        "expected may reject in fetch signature help, got:\n{doc_fetch}"
    );
    assert!(
        doc_fetch.contains("developer.mozilla.org"),
        "expected MDN ref in fetch signature help, got:\n{doc_fetch}"
    );

    let f_async = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "async function get$0Data() {\n",
        "  const res = await fetch('/api');\n",
        "  return res.json();\n",
        "}\n",
    ));
    let h_async = hover(&f_async.db, f_async.cursor_file, f_async.cursor_offset)
        .expect("expected hover for getData");
    assert!(
        h_async
            .contents
            .contains("// may reject: AbortError | NotAllowedError | SyntaxError | TypeError"),
        "expected propagated may reject on getData hover, got:\n{}",
        h_async.contents
    );

    let f_json = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "function parseRaw(raw) { return JSON.par$0se(raw); }\n",
    ));
    let h_json = hover(&f_json.db, f_json.cursor_file, f_json.cursor_offset)
        .expect("expected hover for JSON.parse");
    assert!(
        h_json.contents.contains("// may throw: SyntaxError"),
        "expected may throw on JSON.parse hover, got:\n{}",
        h_json.contents
    );
}

#[test]
fn abort_signal_timeout_html_diagnostics_hover_gd_completions() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /index.html\n",
        "<script type=\"module\">\n",
        "  try {\n",
        "    const res = await fetch(\"https://google.com\", { signal: AbortSignal.time$0out(5000) });\n",
        "    console.log(res);\n",
        "  } catch (e) {\n",
        "    console.error(e);\n",
        "  }\n",
        "</script>\n",
    ));
    let diags = diagnostics(&f.db, f.cursor_file, CheckOptions::default());
    assert!(
        diags.is_empty(),
        "expected zero diagnostics on fetch+AbortSignal.timeout HTML snippet, got: {diags:?}"
    );

    let h = hover(&f.db, f.cursor_file, f.cursor_offset)
        .expect("expected hover on AbortSignal.timeout");
    assert!(
        h.contents.contains("AbortSignal"),
        "expected AbortSignal in hover, got:\n{}",
        h.contents
    );
    assert!(
        h.contents.contains("AbortSignal/timeout_static"),
        "expected MDN AbortSignal/timeout_static link in hover, got:\n{}",
        h.contents
    );

    let loc = goto_definition(&f.db, f.cursor_file, f.cursor_offset)
        .expect("expected goto_definition on AbortSignal.timeout");
    assert!(
        loc.path.ends_with("lib.dom.d.ts"),
        "expected lib.dom.d.ts, got: {}",
        loc.path.display()
    );
    let content = std::fs::read_to_string(&loc.path).expect("failed to read lib.dom.d.ts");
    let slice = &content[loc.span.start as usize..loc.span.end as usize];
    assert!(
        slice.contains("timeout"),
        "expected timeout in def slice: {slice}"
    );

    let f_comp = fixture(concat!("/", "/", "- /app.js\n", "AbortSignal.$0\n"));
    let items = completions(&f_comp.db, f_comp.cursor_file, f_comp.cursor_offset);
    for expected in ["timeout", "abort", "any"] {
        let item = items
            .iter()
            .find(|i| i.label == expected)
            .unwrap_or_else(|| panic!("missing completion {expected} on AbortSignal."));
        let doc = item.documentation.as_deref().unwrap_or("");
        assert!(
            doc.contains("developer.mozilla.org"),
            "expected MDN doc for AbortSignal.{expected}, got: {doc}"
        );
    }

    let f_bad = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "AbortSignal.doesNot$0Exist();\n"
    ));
    let bad_diags = diagnostics(&f_bad.db, f_bad.cursor_file, CheckOptions::default());
    assert!(
        bad_diags.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found for AbortSignal.doesNotExist(), got: {bad_diags:?}"
    );
}

#[test]
fn fetch_with_abort_signal_timeout_hover_refines_rejects() {
    let f = fixture(concat!(
        "/",
        "/",
        "- /app.js\n",
        "await fet$0ch(\"https://google.com\", { signal: AbortSignal.timeout(5000) });\n"
    ));
    let h = hover(&f.db, f.cursor_file, f.cursor_offset).expect("expected hover on fetch");
    assert!(
        h.contents
            .contains("// may reject: NotAllowedError | TimeoutError | TypeError"),
        "expected refined may reject hover, got:\n{}",
        h.contents
    );
}
