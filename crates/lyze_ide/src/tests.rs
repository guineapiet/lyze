use std::path::PathBuf;

use lyze_db::{Durability, FileKind, RootDatabase, SourceFile};
use lyze_hir::TextSpan;

use crate::{
    CheckOptions, CodeActionKind, TextEdit, code_actions, completions, find_references,
    goto_definition, hover, signature_help,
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
