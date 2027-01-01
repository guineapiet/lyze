use std::path::PathBuf;

use lyze_db::{Durability, FileKind, RootDatabase, SourceFile};
use lyze_hir::TextSpan;

use crate::{
    CheckOptions, CodeActionKind, TextEdit, code_actions, completions, find_references,
    goto_definition, hover, rename, signature_help,
};

fn apply_edits(src: &str, edits: &[TextEdit]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|a| std::cmp::Reverse(a.span.start));
    let mut out = src.to_string();
    for e in sorted {
        out.replace_range(e.span.start as usize..e.span.end as usize, &e.new_text);
    }
    out
}

#[test]
fn utf8_multibyte_offsets_never_panic() {
    let text = "const café = \"🚀\";\nconsole.log(café.toUpperCase());\nconst arr = [1, 2];\narr.map((x) => x + 1);\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/utf8.js"), FileKind::Js, text.into());
    for offset in 0..=(text.len() as u32) {
        let _ = completions(&db, file, offset);
        let _ = hover(&db, file, offset);
        let _ = goto_definition(&db, file, offset);
        let _ = find_references(&db, file, offset);
        let _ = signature_help(&db, file, offset);
    }
}

#[test]
fn class_member_hover_method_getter_setter_and_field() {
    let text = r#"class Dungeon {
    /** Tile count */
    width = 10;
    /** Finds a path between points */
    findPath(startX, startY) {
        return startX + startY;
    }
    get size() {
        return this.width;
    }
    set size(val) {
        this.width = val;
    }
    static create() {
        return new Dungeon();
    }
}
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/dungeon.js"), FileKind::Js, text.into());

    let method_off = text.find("findPath").unwrap() as u32;
    let h = hover(&db, file, method_off).expect("expected hover on class method");
    assert!(
        h.contents.contains("(method) Dungeon.findPath"),
        "got: {}",
        h.contents
    );
    assert!(
        h.contents.contains("Finds a path between points"),
        "got: {}",
        h.contents
    );

    let field_off = text.find("width =").unwrap() as u32;
    let h = hover(&db, file, field_off).expect("expected hover on class field");
    assert!(
        h.contents.contains("(property) Dungeon.width: number"),
        "got: {}",
        h.contents
    );
    assert!(h.contents.contains("Tile count"), "got: {}", h.contents);

    let getter_off = text.find("get size").unwrap() as u32 + 4;
    let h = hover(&db, file, getter_off).expect("expected hover on getter");
    assert!(
        h.contents.contains("(getter) Dungeon.size"),
        "got: {}",
        h.contents
    );

    let setter_off = text.find("set size").unwrap() as u32 + 4;
    let h = hover(&db, file, setter_off).expect("expected hover on setter");
    assert!(
        h.contents.contains("(setter) Dungeon.size"),
        "got: {}",
        h.contents
    );

    let static_off = text.find("create()").unwrap() as u32;
    let h = hover(&db, file, static_off).expect("expected hover on static method");
    assert!(
        h.contents.contains("(static method) Dungeon.create"),
        "got: {}",
        h.contents
    );
}

#[test]
fn signature_help_cross_file_lazy_nominal_and_this_method() {
    let mut db = RootDatabase::new();
    let dungeon_src = r#"export class Dungeon {
    /**
     * @param {number} startX
     * @param {number} startY
     * @returns {number}
     */
    findPath(startX, startY) {
        return startX + startY;
    }
    helper() {
        return this.findPath(1, 2);
    }
}
"#;
    let dungeon_file = db.set_file(
        PathBuf::from("/proj/dungeon.js"),
        FileKind::Js,
        dungeon_src,
        Durability::LOW,
    );

    let this_call_off =
        dungeon_src.find("this.findPath(1").unwrap() as u32 + "this.findPath(".len() as u32;
    let this_sig = signature_help(&db, dungeon_file, this_call_off)
        .expect("expected signatureHelp for this.findPath(");
    assert!(
        this_sig.signatures[0].label.contains("startX"),
        "got: {:?}",
        this_sig
    );

    let main_src = r#"import { Dungeon } from "./dungeon.js";
const state = { dungeon: new Dungeon() };
state.dungeon.findPath(1, 2);
"#;
    let main_file = db.set_file(
        PathBuf::from("/proj/main.js"),
        FileKind::Js,
        main_src,
        Durability::LOW,
    );
    let call_off = main_src.find("state.dungeon.findPath(1").unwrap() as u32
        + "state.dungeon.findPath(".len() as u32;
    let sig = signature_help(&db, main_file, call_off)
        .expect("expected signatureHelp for state.dungeon.findPath(");
    assert!(
        sig.signatures[0].label.contains("startX") && sig.signatures[0].label.contains("startY"),
        "got: {:?}",
        sig
    );
}

#[test]
fn code_actions_all_seven_on_js_and_html() {
    let opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };

    let nullable_src =
        "/** @param {{ name: string } | null} u */\nexport function f(u) { return u.name; }\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(
        &db,
        PathBuf::from("/n.js"),
        FileKind::Js,
        nullable_src.into(),
    );
    let u_pos = nullable_src.find("u.name").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(u_pos, u_pos + 1), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("nullable-access"))
        .expect("expected nullable-access quick fix");
    assert_eq!(fix.kind, CodeActionKind::QuickFix);
    assert!(fix.is_preferred);
    let patched = apply_edits(nullable_src, &fix.edits);
    assert!(patched.contains("u?.name"), "got: {patched}");
    let file2 = SourceFile::new(&db, PathBuf::from("/n2.js"), FileKind::Js, patched.into());
    assert!(
        !lyze_check::check_file_with_options(&db, file2, opts)
            .iter()
            .any(|d| d.code == "nullable-access")
    );

    let float_src = "async function run() {\n    fetch(\"https://example.com\");\n}\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/f.js"), FileKind::Js, float_src.into());
    let f_pos = float_src.find("fetch(").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(f_pos, f_pos + 5), opts);
    let await_fix = acts
        .iter()
        .find(|a| a.title.contains("await"))
        .expect("expected await quick fix");
    let void_fix = acts
        .iter()
        .find(|a| a.title.contains("void"))
        .expect("expected void quick fix");
    assert!(await_fix.is_preferred);
    assert!(apply_edits(float_src, &await_fix.edits).contains("await fetch("));
    assert!(apply_edits(float_src, &void_fix.edits).contains("void fetch("));

    let unused_src = "function f() { const unused = 42; }\nf();\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/u.js"), FileKind::Js, unused_src.into());
    let pos = unused_src.find("unused").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 1), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("unused-binding"))
        .expect("expected unused-binding quick fix");
    let patched = apply_edits(unused_src, &fix.edits);
    assert!(patched.contains("const _unused = 42;"), "got: {patched}");
    let file2 = SourceFile::new(&db, PathBuf::from("/u2.js"), FileKind::Js, patched.into());
    assert!(
        !lyze_check::check_file_with_options(&db, file2, opts)
            .iter()
            .any(|d| d.code == "unused-binding")
    );

    let unbound_src = r#"class Counter {
    count = 0;
    inc() {
        return this.count + 1;
    }
}
const c = new Counter();
[1, 2].map(c.inc);
"#;
    let db = RootDatabase::new();
    let file = SourceFile::new(
        &db,
        PathBuf::from("/ub.js"),
        FileKind::Js,
        unbound_src.into(),
    );
    let pos = unbound_src.find("c.inc").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 5), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("unbound-method"))
        .expect("expected unbound-method quick fix");
    let patched = apply_edits(unbound_src, &fix.edits);
    assert!(patched.contains("c.inc.bind(c)"), "got: {patched}");

    let throw_src = "/** @throws {RangeError} */\nfunction risky() {\n    return new Array(-1);\n}\nfunction caller() {\n    return risky();\n}\ncaller();\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/t.js"), FileKind::Js, throw_src.into());
    let pos = throw_src.rfind("caller()").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 8), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("may-throw"))
        .expect("expected may-throw quick fix");
    let patched = apply_edits(throw_src, &fix.edits);
    assert!(patched.contains("try {"), "got: {patched}");
    assert!(patched.contains("} catch (_err) {}"), "got: {patched}");

    let typo_src = "const s = { start: 1 };\nconsole.log(s.strt);\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/ty.js"), FileKind::Js, typo_src.into());
    let pos = typo_src.find("s.strt").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 6), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("property-not-found"))
        .expect("expected property-not-found typo fix");
    let patched = apply_edits(typo_src, &fix.edits);
    assert!(patched.contains("s.start"), "got: {patched}");
    let file2 = SourceFile::new(&db, PathBuf::from("/ty2.js"), FileKind::Js, patched.into());
    assert!(
        !lyze_check::check_file_with_options(&db, file2, opts)
            .iter()
            .any(|d| d.code == "property-not-found")
    );

    let jsdoc_src = "function add(a, b) {\n    return a + b;\n}\nconsole.log(add(1, 2));\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/j.js"), FileKind::Js, jsdoc_src.into());
    let pos = jsdoc_src.find("add").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 3), opts);
    let refactor = acts
        .iter()
        .find(|a| a.kind == CodeActionKind::Refactor)
        .expect("expected JSDoc refactor action");
    let patched = apply_edits(jsdoc_src, &refactor.edits);
    assert!(patched.contains("/**"), "got: {patched}");
    assert!(patched.contains("@param"), "got: {patched}");

    let html_src = "<html><body><script type=\"module\">\nconst s = { start: 1 };\nconsole.log(s.strt);\n</script></body></html>";
    let db = RootDatabase::new();
    let file = SourceFile::new(
        &db,
        PathBuf::from("/app.html"),
        FileKind::Html,
        html_src.into(),
    );
    let html_markup_acts = code_actions(&db, file, TextSpan::new(0, 6), opts);
    assert!(html_markup_acts.is_empty());
    let pos = html_src.find("s.strt").unwrap() as u32;
    let acts = code_actions(&db, file, TextSpan::new(pos, pos + 6), opts);
    let fix = acts
        .iter()
        .find(|a| a.diagnostic_code == Some("property-not-found"))
        .expect("expected typo fix inside HTML script");
    let patched = apply_edits(html_src, &fix.edits);
    assert!(patched.contains("s.start"), "got: {patched}");
}

#[test]
fn rename_shorthand_object_literal_inside_exported_function() {
    let src = "export function make(foo) {\n    const obj = { foo };\n    const { foo: bar } = obj;\n    const merged = { ...foo, a: 1, foo, b: 2, [foo]: 3 };\n    return { foo, bar, merged };\n}\n";
    let mut db = RootDatabase::new();
    let path = PathBuf::from("/proj/make.js");
    let file = db.set_file(path.clone(), FileKind::Js, src, Durability::LOW);
    let offset = src.find("foo)").unwrap() as u32;
    let edits = rename(&db, file, offset, "value").expect("expected rename edits");
    let patched = apply_edits(src, edits.get(&path).expect("expected edits for make.js"));
    assert!(
        patched.contains("export function make(value)"),
        "got:\n{patched}"
    );
    assert!(
        patched.contains("const obj = { foo: value };"),
        "got:\n{patched}"
    );
    assert!(
        patched.contains("const { foo: bar } = obj;"),
        "got:\n{patched}"
    );
    assert!(
        patched.contains("const merged = { ...value, a: 1, foo: value, b: 2, [value]: 3 };"),
        "got:\n{patched}"
    );
    assert!(
        patched.contains("return { foo: value, bar, merged };"),
        "got:\n{patched}"
    );
}

#[test]
fn rename_cross_file_from_html_module_import_and_siblings() {
    let mut db = RootDatabase::new();
    let mod_path = PathBuf::from("/proj/mod.js");
    let mod_src = "export function pointKey(x, y) { return `${x},${y}`; }\n";
    db.set_file(mod_path.clone(), FileKind::Js, mod_src, Durability::LOW);

    let sibling_path = PathBuf::from("/proj/sibling.js");
    let sibling_src = "import { pointKey } from './mod.js';\nexport const k = pointKey(1, 2);\n";
    db.set_file(
        sibling_path.clone(),
        FileKind::Js,
        sibling_src,
        Durability::LOW,
    );

    let html_path = PathBuf::from("/proj/index.html");
    let html_src = "<html><body><script type=\"module\">\nimport { pointKey } from './mod.js';\nconsole.log(pointKey(3, 4));\n</script></body></html>";
    let html_file = db.set_file(html_path.clone(), FileKind::Html, html_src, Durability::LOW);

    let offset = html_src.find("pointKey").unwrap() as u32;
    let edits = rename(&db, html_file, offset, "cellKey").expect("expected cross-file edits");

    let mod_patched = apply_edits(mod_src, edits.get(&mod_path).expect("mod.js edits"));
    let html_patched = apply_edits(html_src, edits.get(&html_path).expect("index.html edits"));
    let sibling_patched = apply_edits(
        sibling_src,
        edits.get(&sibling_path).expect("sibling.js edits"),
    );

    assert!(mod_patched.contains("function cellKey("), "{mod_patched}");
    assert!(
        html_patched.contains("import { cellKey } from './mod.js';"),
        "{html_patched}"
    );
    assert!(html_patched.contains("cellKey(3, 4)"), "{html_patched}");
    assert!(
        sibling_patched.contains("import { cellKey } from './mod.js';"),
        "{sibling_patched}"
    );
    assert!(
        sibling_patched.contains("cellKey(1, 2)"),
        "{sibling_patched}"
    );
}

#[test]
fn rename_cross_file_cjs_module_exports_and_esm_import() {
    let mut db = RootDatabase::new();
    let cjs_path = PathBuf::from("/proj/helper.cjs");
    let cjs_src = "function ensureStr(v) { return String(v); }\nmodule.exports = { ensureStr };\n";
    let cjs_file = db.set_file(cjs_path.clone(), FileKind::Js, cjs_src, Durability::LOW);

    let esm_path = PathBuf::from("/proj/app.mjs");
    let esm_src = "import { ensureStr } from './helper.cjs';\nconsole.log(ensureStr(1));\n";
    db.set_file(esm_path.clone(), FileKind::Js, esm_src, Durability::LOW);

    let consumer_cjs_path = PathBuf::from("/proj/cli.cjs");
    let consumer_cjs_src =
        "const { ensureStr } = require('./helper.cjs');\nconsole.log(ensureStr(2));\n";
    db.set_file(
        consumer_cjs_path.clone(),
        FileKind::Js,
        consumer_cjs_src,
        Durability::LOW,
    );

    let offset = cjs_src.find("ensureStr").unwrap() as u32;
    let edits = rename(&db, cjs_file, offset, "toStr").expect("expected CJS cross-file edits");

    let cjs_patched = apply_edits(cjs_src, edits.get(&cjs_path).expect("helper.cjs edits"));
    let esm_patched = apply_edits(esm_src, edits.get(&esm_path).expect("app.mjs edits"));
    let consumer_patched = apply_edits(
        consumer_cjs_src,
        edits.get(&consumer_cjs_path).expect("cli.cjs edits"),
    );

    assert!(cjs_patched.contains("function toStr(v)"), "{cjs_patched}");
    assert!(
        cjs_patched.contains("module.exports = { toStr };"),
        "{cjs_patched}"
    );
    assert!(
        esm_patched.contains("import { toStr } from './helper.cjs';"),
        "{esm_patched}"
    );
    assert!(esm_patched.contains("toStr(1)"), "{esm_patched}");
    assert!(
        consumer_patched.contains("const { toStr } = require('./helper.cjs');"),
        "{consumer_patched}"
    );
    assert!(consumer_patched.contains("toStr(2)"), "{consumer_patched}");
}

#[test]
fn rename_cross_file_jsdoc_import_type_reference() {
    let mut db = RootDatabase::new();
    let doc_path = PathBuf::from("/proj/document.js");
    let doc_src = "export class CollabDocument { constructor(id) { this.id = id; } }\n";
    let doc_file = db.set_file(doc_path.clone(), FileKind::Js, doc_src, Durability::LOW);

    let view_path = PathBuf::from("/proj/view.js");
    let view_src = "/** @typedef {import('./document.js').CollabDocument} Doc */\n/** @param {import('./document.js').CollabDocument} d */\nexport function render(d) { return d.id; }\n";
    db.set_file(view_path.clone(), FileKind::Js, view_src, Durability::LOW);

    let offset = doc_src.find("CollabDocument").unwrap() as u32;
    let edits = rename(&db, doc_file, offset, "SharedDocument").expect("expected edits");

    let doc_patched = apply_edits(doc_src, edits.get(&doc_path).expect("document.js edits"));
    let view_patched = apply_edits(view_src, edits.get(&view_path).expect("view.js edits"));

    assert!(
        doc_patched.contains("export class SharedDocument"),
        "{doc_patched}"
    );
    assert!(
        view_patched.contains("@typedef {import('./document.js').SharedDocument} Doc"),
        "{view_patched}"
    );
    assert!(
        view_patched.contains("@param {import('./document.js').SharedDocument} d"),
        "{view_patched}"
    );
}

#[test]
fn member_hover_has_no_duplicate_or_contradictory_throws_or_rejects() {
    let src = "const a = JSON.parse('{}');\nfunction parseDyn(dynamicStr) { return JSON.parse(dynamicStr); }\nasync function setOut(ctx) { await ctx.setSinkId('default'); }\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/hover_fx.js"), FileKind::Js, src.into());

    fn code_block(s: &str) -> &str {
        s.split("```").nth(1).unwrap_or(s)
    }

    let lit_off = src.find("parse('{}')").unwrap() as u32 + 1;
    let h_lit = hover(&db, file, lit_off).expect("hover on JSON.parse('{}')");
    let lit_code = code_block(&h_lit.contents);
    let lit_throw_mentions = lit_code.matches("throws").count()
        + lit_code.matches("may throw").count()
        + lit_code.matches("always throws").count();
    assert!(
        lit_throw_mentions <= 1,
        "duplicate/contradictory throw info on JSON.parse('{{}}'):\n{}",
        h_lit.contents
    );
    assert!(
        lit_code.contains("// throws: never") || lit_throw_mentions == 0,
        "unexpected throw info on JSON.parse('{{}}'):\n{}",
        h_lit.contents
    );

    let dyn_off = src.find("parse(dynamicStr)").unwrap() as u32 + 1;
    let h_dyn = hover(&db, file, dyn_off).expect("hover on JSON.parse(dynamicStr)");
    let dyn_code = code_block(&h_dyn.contents);
    let dyn_throw_mentions = dyn_code.matches("throws").count()
        + dyn_code.matches("may throw").count()
        + dyn_code.matches("always throws").count();
    assert!(
        dyn_throw_mentions <= 1,
        "duplicate throw info on JSON.parse(dynamicStr):\n{}",
        h_dyn.contents
    );

    let sink_off = src.find("setSinkId").unwrap() as u32 + 1;
    let h_sink = hover(&db, file, sink_off).expect("hover on ctx.setSinkId");
    let sink_code = code_block(&h_sink.contents);
    let sink_reject_mentions =
        sink_code.matches("rejects").count() + sink_code.matches("may reject").count();
    assert!(
        sink_reject_mentions <= 1,
        "duplicate reject info on ctx.setSinkId:\n{}",
        h_sink.contents
    );
}

#[test]
fn rename_local_object_property_and_method() {
    let src = "const o = { foo() { return 1; }, val: 2 };\nconst a = o.foo();\nconst b = o.val;\nvoid a; void b;\n";
    let db = RootDatabase::new();
    let path = PathBuf::from("/local_obj_rename.js");
    let file = SourceFile::new(&db, path.clone(), FileKind::Js, src.into());

    let foo_key_off = src.find("foo()").unwrap() as u32 + 1;
    let prep =
        crate::prepare_rename(&db, file, foo_key_off).expect("prepare_rename on object method");
    assert_eq!(prep.placeholder, "foo");
    let edits = rename(&db, file, foo_key_off, "bar").expect("rename object method foo -> bar");
    let patched = apply_edits(src, edits.get(&path).expect("edits for file"));
    assert!(
        patched.contains("bar() { return 1; }") && patched.contains("o.bar()"),
        "{patched}"
    );

    let val_use_off = src.find("o.val").unwrap() as u32 + 3;
    let val_edits = rename(&db, file, val_use_off, "count").expect("rename o.val -> o.count");
    let val_patched = apply_edits(src, val_edits.get(&path).expect("edits for file"));
    assert!(
        val_patched.contains("count: 2") && val_patched.contains("o.count"),
        "{val_patched}"
    );
}
