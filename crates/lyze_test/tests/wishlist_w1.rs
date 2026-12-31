use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_ide::{CheckOptions, TextEdit, prepare_rename, rename, signature_help};

fn apply_edits(text: &str, edits: &[TextEdit]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|a| std::cmp::Reverse((a.span.start, a.span.end)));
    let mut out = text.to_string();
    for edit in sorted {
        out.replace_range(
            edit.span.start as usize..edit.span.end as usize,
            &edit.new_text,
        );
    }
    out
}

fn find_offset(text: &str, needle: &str) -> u32 {
    text.find(needle).expect("needle not found") as u32
}

#[test]
fn rename_rejects_invalid_identifiers_and_globals() {
    let mut db = RootDatabase::new();
    let src = "const alpha = 1;\nconsole.log(Math.max(alpha, 2));\n";
    let file = db.set_file(
        PathBuf::from("/proj/app.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );

    let alpha_off = find_offset(src, "alpha");
    for bad in [
        "", "1abc", "const", "return", "class", "let", "if", "a b", "foo-bar",
    ] {
        assert!(
            rename(&db, file, alpha_off, bad).is_none(),
            "expected invalid identifier `{bad}` to be rejected"
        );
    }

    let math_off = find_offset(src, "Math");
    assert!(prepare_rename(&db, file, math_off).is_none());
    assert!(rename(&db, file, math_off, "MyMath").is_none());
}

#[test]
fn rename_preserves_shorthand_object_and_destructuring() {
    let mut db = RootDatabase::new();
    let src = "\
function useVal(foo) {
  const obj = { foo, other: foo, ...foo };
  return obj;
}
function unpack({ foo = 10 }) {
  return foo + 1;
}
";
    let file = db.set_file(
        PathBuf::from("/proj/shorthand.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );

    let foo_param_off = find_offset(src, "foo");
    let edits = rename(&db, file, foo_param_off, "bar").expect("rename should succeed");
    let result = apply_edits(
        src,
        edits.get(&PathBuf::from("/proj/shorthand.js")).unwrap(),
    );
    assert!(result.contains("function useVal(bar)"), "got:\n{result}");
    assert!(
        result.contains("{ foo: bar, other: bar, ...bar }"),
        "got:\n{result}"
    );

    let unpack_foo_off = src.find("foo = 10").unwrap() as u32;
    let edits2 = rename(&db, file, unpack_foo_off, "baz").expect("rename should succeed");
    let result2 = apply_edits(
        src,
        edits2.get(&PathBuf::from("/proj/shorthand.js")).unwrap(),
    );
    assert!(
        result2.contains("function unpack({ foo: baz = 10 })"),
        "got:\n{result2}"
    );
    assert!(result2.contains("return baz + 1;"), "got:\n{result2}");
}

#[test]
fn rename_cross_file_esm_and_alias_preserved() {
    let mut db = RootDatabase::new();
    let mod_src =
        "export function greet(name) { return 'hi ' + name; }\nexport const x = greet('a');\n";
    let direct_src = "import { greet } from './mod.js';\nconsole.log(greet('world'));\n";
    let alias_src = "import { greet as sayHi } from './mod.js';\nconsole.log(sayHi('world'));\n";

    let mod_file = db.set_file(
        PathBuf::from("/proj/mod.js"),
        FileKind::Js,
        Arc::<str>::from(mod_src),
        Durability::LOW,
    );
    let _direct_file = db.set_file(
        PathBuf::from("/proj/direct.js"),
        FileKind::Js,
        Arc::<str>::from(direct_src),
        Durability::LOW,
    );
    let _alias_file = db.set_file(
        PathBuf::from("/proj/alias.js"),
        FileKind::Js,
        Arc::<str>::from(alias_src),
        Durability::LOW,
    );

    let off = find_offset(mod_src, "greet");
    let prep = prepare_rename(&db, mod_file, off).expect("prepare_rename should succeed");
    assert_eq!(prep.placeholder, "greet");

    let edits = rename(&db, mod_file, off, "welcome").expect("rename should succeed");
    let mod_out = apply_edits(mod_src, edits.get(&PathBuf::from("/proj/mod.js")).unwrap());
    let direct_out = apply_edits(
        direct_src,
        edits.get(&PathBuf::from("/proj/direct.js")).unwrap(),
    );
    let alias_out = apply_edits(
        alias_src,
        edits.get(&PathBuf::from("/proj/alias.js")).unwrap(),
    );

    assert_eq!(
        mod_out,
        "export function welcome(name) { return 'hi ' + name; }\nexport const x = welcome('a');\n"
    );
    assert_eq!(
        direct_out,
        "import { welcome } from './mod.js';\nconsole.log(welcome('world'));\n"
    );
    assert_eq!(
        alias_out,
        "import { welcome as sayHi } from './mod.js';\nconsole.log(sayHi('world'));\n"
    );
}

#[test]
fn rename_html_script_offsets_and_markup_returns_none() {
    let mut db = RootDatabase::new();
    let html = "<html><body><h1>Title</h1><script>\nconst count = 1;\nconsole.log(count);\n</script></body></html>";
    let file = db.set_file(
        PathBuf::from("/proj/index.html"),
        FileKind::Html,
        Arc::<str>::from(html),
        Durability::LOW,
    );

    let markup_off = find_offset(html, "Title");
    assert!(prepare_rename(&db, file, markup_off).is_none());
    assert!(rename(&db, file, markup_off, "Heading").is_none());

    let count_off = find_offset(html, "count");
    let prep = prepare_rename(&db, file, count_off).expect("prepare_rename inside <script>");
    assert_eq!(prep.placeholder, "count");
    assert_eq!(
        &html[prep.range.start as usize..prep.range.end as usize],
        "count"
    );

    let edits = rename(&db, file, count_off, "total").expect("rename inside <script>");
    let out = apply_edits(html, edits.get(&PathBuf::from("/proj/index.html")).unwrap());
    assert_eq!(
        out,
        "<html><body><h1>Title</h1><script>\nconst total = 1;\nconsole.log(total);\n</script></body></html>"
    );
}

#[test]
fn signature_help_returns_this_and_preserves_method_type_params() {
    let mut db = RootDatabase::new();
    let src = "\
class RpcServer {
  /**
   * @template I
   * @template O
   * @param {string} method
   * @param {(input: I) => O} handler
   * @returns {this}
   */
  register(method, handler) {
    return this;
  }
}
const server = new RpcServer();
server.register('ping', (x) => x);
";
    let file = db.set_file(
        PathBuf::from("/proj/rpc.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );

    let call_off = find_offset(src, "'ping'");
    let help = signature_help(&db, file, call_off).expect("signature_help should succeed");
    let label = &help.signatures[0].label;
    assert!(
        !label.contains("unmodeled .d.ts"),
        "expected @returns {{this}} to resolve to RpcServer, got: {label}"
    );
    assert!(
        label.contains("RpcServer"),
        "expected @returns {{this}} to display RpcServer, got: {label}"
    );
    assert!(
        !label.contains("any /* unresolved */"),
        "expected generic method params to stay T0/T1, got: {label}"
    );
}

#[test]
fn readonly_assign_preserves_binding_flow_type() {
    let mut db = RootDatabase::new();
    let src = "\
class Consumer {
  /** @readonly */
  get version() { return 3; }
}
const consumer = new Consumer();
consumer.version = 99;
";
    let file = db.set_file(
        PathBuf::from("/proj/ro.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );

    let diags = lyze_ide::diagnostics(&db, file, CheckOptions::default());
    assert!(
        diags.iter().any(|d| d.code == "readonly-assign"),
        "expected readonly-assign diagnostic, got: {diags:?}"
    );

    let off = src.rfind("consumer").unwrap() as u32;
    let hover = lyze_ide::hover(&db, file, off).expect("hover should succeed");
    assert!(
        hover.contents.contains("Consumer") && !hover.contents.contains(": unknown"),
        "expected consumer hover to preserve Consumer, got: {}",
        hover.contents
    );
}

#[test]
fn stdlib_writable_ctor_sigs_are_deduplicated() {
    let mut db = RootDatabase::new();
    let src = "import { Writable } from 'node:stream';\nexport const w = Writable;\n";
    let file = db.set_file(
        PathBuf::from("/proj/stream_test.mjs"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let off = find_offset(src, "Writable");
    let hover = lyze_ide::hover(&db, file, off).expect("hover should succeed");
    assert!(
        !hover.contents.contains("(+7 overloads)"),
        "expected Writable ctor overloads to be deduplicated, got:\n{}",
        hover.contents
    );
}

#[test]
fn semantic_checking_continues_past_early_error() {
    let mut db = RootDatabase::new();
    let src = "\
class Box {}
const box = new Box();
console.log(box.#secret);
const n = 42;
n.toUpperCase();
";
    let file = db.set_file(
        PathBuf::from("/proj/early.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );

    let diags = lyze_ide::diagnostics(&db, file, CheckOptions::default());
    let codes: Vec<&str> = diags.iter().map(|d| d.code).collect();
    assert!(
        codes.contains(&"js-syntax"),
        "expected early error js-syntax, got: {diags:?}"
    );
    assert!(
        codes.contains(&"property-not-found"),
        "expected semantic diagnostic property-not-found after early error, got: {diags:?}"
    );
}
