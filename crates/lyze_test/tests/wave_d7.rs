use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, explain_file};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn check_js(src: &str) -> Vec<lyze_types::TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d7.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &InferOptions::default()).diagnostics
}

#[test]
fn d7_property_typo_did_you_mean_suggestions() {
    let diags = check_js("const s = { start: 1 };\nconsole.log(s.strt);\n");
    let d = diags
        .iter()
        .find(|d| d.code == TypeDiagCode::PropertyNotFound)
        .expect("expected PropertyNotFound for s.strt");
    assert_eq!(
        d.help.as_deref(),
        Some("Did you mean `start`?"),
        "got: {d:?}"
    );

    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d7_strict.js"),
        FileKind::Js,
        Arc::from("class D { findPath() { return 1; } }\nconst d = new D();\nd.findPaht();\n"),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict: true,
        ..InferOptions::default()
    };
    let diags = infer_unit(&hir, &opts).diagnostics;
    let d = diags
        .iter()
        .find(|d| d.code == TypeDiagCode::PropertyNotFound)
        .expect("expected PropertyNotFound for d.findPaht");
    assert_eq!(
        d.help.as_deref(),
        Some("Did you mean `findPath`?"),
        "got: {d:?}"
    );

    let diags = check_js("const arr = [1, 2, 3];\nconsole.log(arr.lenght);\n");
    let d = diags
        .iter()
        .find(|d| d.code == TypeDiagCode::PropertyNotFound)
        .expect("expected PropertyNotFound for arr.lenght");
    assert_eq!(
        d.help.as_deref(),
        Some("Did you mean `length`?"),
        "got: {d:?}"
    );
}

#[test]
fn d7_explain_on_class_method_declaration() {
    let src = "class Dungeon {\n    findPath(startX, startY) {\n        return startX + startY;\n    }\n}\n";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/dungeon.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let report = explain_file(&db, file, Some((2, 6)), CheckOptions::default());
    let point = report
        .point
        .expect("expected point explain on class method");
    assert_eq!(point.snippet, "findPath");
    assert_eq!(point.hir_kind, "ClassMethod");
}
