use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options, explain_file};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::{TextSpan, unit_hir};
use lyze_ide::code_actions;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn check_js(src: &str, strict: bool) -> Vec<lyze_types::TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_r1.js"),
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
        PathBuf::from("/test/wave_r1.js"),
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
fn r1_opaque_guards_do_not_hash_cons_to_false() {
    let src = r#"
const RE = /^([A-Z]+)(\d+)$/;
export function parsePair(s) {
  const m = RE.exec(s);
  if (!m) return null;
  if (Number.isNaN(Number(m[2]))) return null;
  return { col: m[1], row: Number(m[2]) };
}
const res = parsePair("A1");
if (res !== null) {
  const _col = res.col;
}
"#;
    let diags = check_js(src, false);
    assert!(
        diags.is_empty(),
        "expected no diagnostics for distinct opaque guards, got: {diags:#?}"
    );
}

#[test]
fn r1_switch_returns_preserved_in_summary() {
    let src = r#"
export function foldOp(op, a, b) {
  switch (op) {
    case '+':
      return a + b;
    case '-':
      return a - b;
    default:
      return null;
  }
}
export function checkFold(op) {
  const folded = foldOp(op, 1, 2);
  if (folded !== null) {
    const _x = folded + 1;
  }
}
"#;
    let diags = check_js(src, false);
    assert!(
        !diags
            .iter()
            .any(|d| d.code == TypeDiagCode::ImpossibleComparison),
        "expected switch default return null to prevent impossible-comparison, got: {diags:#?}"
    );
}

#[test]
fn r1_switch_non_null_return_still_catches_impossible_comparison() {
    let src = r#"
export function alwaysNum(x) {
  return x + 1;
}
const n = alwaysNum(1);
if (n === null) {
  const _bad = n;
}
"#;
    let diags = check_js(src, false);
    assert!(
        diags
            .iter()
            .any(|d| d.code == TypeDiagCode::ImpossibleComparison),
        "expected impossible-comparison on alwaysNum(1) === null, got: {diags:#?}"
    );
}

#[test]
fn r1_fs_promises_path_like_positive_and_negative() {
    let bad = r#"
import { readFile } from 'node:fs/promises';
await readFile(123);
"#;
    let bad_diags = check_js_full(bad, false);
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch for readFile(123), got: {bad_diags:#?}"
    );

    let good = r#"
import { readFile } from 'node:fs/promises';
await readFile('README.md', 'utf8');
await readFile(new URL('file:///tmp/test.txt'), 'utf8');
await readFile(new Uint8Array(4));
"#;
    let good_diags = check_js_full(good, false);
    assert!(
        !good_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected no type-mismatch for valid PathLike args, got: {good_diags:#?}"
    );
}

#[test]
fn r1_dts_transitive_import_and_export_equals() {
    let mut db = RootDatabase::new();
    let _types = db.set_file(
        PathBuf::from("/proj/node_modules/fakecolors/types.d.ts"),
        FileKind::Dts,
        Arc::from("export interface Colors { bold: (input: string) => string; }"),
        Durability::HIGH,
    );
    let _entry = db.set_file(
        PathBuf::from("/proj/node_modules/fakecolors/index.d.ts"),
        FileKind::Dts,
        Arc::from(
            "import { Colors } from './types';\ndeclare const pc: Colors & { createColors: (enabled?: boolean) => Colors };\nexport = pc;\n",
        ),
        Durability::HIGH,
    );
    let user = db.set_file(
        PathBuf::from("/proj/main.js"),
        FileKind::Js,
        Arc::from(
            "import pc from './node_modules/fakecolors/index.d.ts';\npc.bold('ok');\npc.nope('bad');\n",
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, user, CheckOptions::default());
    assert!(
        diags
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("nope")),
        "expected property-not-found for pc.nope, got: {diags:#?}"
    );
    assert!(
        !diags.iter().any(|d| d.message.contains("`bold`")),
        "expected pc.bold('ok') to be valid, got: {diags:#?}"
    );
}

#[test]
fn r1_es5_ctor_define_property_readonly_assign() {
    let src = r#"
function RouteMatch(pattern) {
  Object.defineProperty(this, 'pattern', { value: pattern, writable: false });
}
const m = new RouteMatch('/users/:id');
const _ok = m.pattern;
m.pattern = '/hacked';
"#;
    let diags = check_js(src, false);
    assert!(
        diags.iter().any(|d| d.code == TypeDiagCode::ReadonlyAssign),
        "expected readonly-assign for m.pattern mutation, got: {diags:#?}"
    );
}

#[test]
fn r1_code_action_wrap_try_catch_hoists_const_and_let() {
    let mut db = RootDatabase::new();
    let src = "/** @throws {RangeError} */\nfunction risky() { return 1; }\nconst json = risky();\nconsole.log(json);\n";
    let file = db.set_file(
        PathBuf::from("/test/hoist.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, file, CheckOptions::default());
    let may_throw = diags
        .iter()
        .find(|d| d.code == "may-throw")
        .expect("expected may-throw diagnostic");
    let actions = code_actions(&db, file, may_throw.span, CheckOptions::default());
    let wrap = actions
        .iter()
        .find(|a| a.title.contains("try"))
        .expect("expected wrap in try/catch code action");
    let edit = &wrap.edits[0];
    assert!(
        edit.new_text
            .contains("let json;\ntry {\n  json = risky();\n} catch (_err) {}"),
        "expected hoisted let declaration, got: {:?}",
        edit.new_text
    );

    let expr_src = "/** @throws {RangeError} */\nfunction risky() { return 1; }\nrisky();\n";
    let expr_file = db.set_file(
        PathBuf::from("/test/expr_wrap.js"),
        FileKind::Js,
        Arc::from(expr_src),
        Durability::LOW,
    );
    let expr_diags = check_file_with_options(&db, expr_file, CheckOptions::default());
    let expr_mt = expr_diags
        .iter()
        .find(|d| d.code == "may-throw")
        .expect("expected may-throw diagnostic");
    let expr_actions = code_actions(&db, expr_file, expr_mt.span, CheckOptions::default());
    let expr_wrap = expr_actions
        .iter()
        .find(|a| a.title.contains("try"))
        .expect("expected wrap in try/catch code action");
    assert_eq!(
        expr_wrap.edits[0].new_text,
        "try {\n  risky();\n} catch (_err) {}"
    );
    let _ = TextSpan::new(0, 0);
}

#[test]
fn r1_explain_snaps_to_class_member_line() {
    let mut db = RootDatabase::new();
    let src = "class Foo {\n  bar() {\n    return 1;\n  }\n}\n";
    let file = db.set_file(
        PathBuf::from("/test/explain_snap.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let report = explain_file(&db, file, Some((2, 0)), CheckOptions::default());
    let point = report.point.expect("expected snapped class member point");
    assert!(
        point.snippet.contains("bar"),
        "expected snippet to reference bar, got: {:?}",
        point.snippet
    );
}
