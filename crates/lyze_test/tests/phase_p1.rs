use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, UnitInferenceResult, infer_unit};

fn infer_js(src: &str, opts: InferOptions) -> UnitInferenceResult {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &opts)
}

#[test]
fn p1_proxy_preserves_callable_via_type_param() {
    let res = infer_js(
        "const fn = (x) => x;\nconst p = new Proxy(fn, {});\nconst y = p(42);\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for callable Proxy, got: {:?}",
        res.diagnostics
    );
    assert!(
        res.store.stdlib_nominal_by_name("T").is_none(),
        "fake nominal type T should not be created"
    );
}

#[test]
fn p1_object_freeze_preserves_shape_and_stays_closed() {
    let res = infer_js(
        "const cfg = Object.freeze({ a: 1 });\nconst n = cfg.a;\ncfg.missing;\n",
        InferOptions::default(),
    );
    assert_eq!(
        res.diagnostics
            .iter()
            .filter(|d| d.code == TypeDiagCode::PropertyNotFound)
            .count(),
        1,
        "expected exactly one PropertyNotFound on frozen closed object, got: {:?}",
        res.diagnostics
    );
    let res_mut = infer_js(
        "const cfg = Object.freeze({ a: 1 });\ncfg.a = 2;\n",
        InferOptions::default(),
    );
    assert!(
        res_mut
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::AlwaysThrows),
        "expected AlwaysThrows when mutating frozen object, got: {:?}",
        res_mut.diagnostics
    );
}

#[test]
fn p1_open_vs_closed_objects() {
    let res_closed = infer_js(
        "const item = { count: 5 };\nconst x = item.missing;\n",
        InferOptions::default(),
    );
    assert!(
        res_closed
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound on closed non-empty object literal"
    );

    let res_open_empty = infer_js(
        "const o = {};\nconst x = o.missing;\n",
        InferOptions::default(),
    );
    assert!(
        res_open_empty.diagnostics.is_empty(),
        "expected no error on open empty object, got: {:?}",
        res_open_empty.diagnostics
    );

    let res_open_default = infer_js(
        "function f(opts = {}) { return opts.x; }\nf();\n",
        InferOptions::default(),
    );
    assert!(
        res_open_default.diagnostics.is_empty(),
        "expected no error on open default param object, got: {:?}",
        res_open_default.diagnostics
    );
}

#[test]
fn p1_non_cascade_on_property_not_found_and_not_callable() {
    let res_prop = infer_js(
        "/** @param {number} n */ function take(n) { return n; }\nconst obj = { count: 5 };\ntake(obj.missing);\n",
        InferOptions::default(),
    );
    assert_eq!(
        res_prop.diagnostics.len(),
        1,
        "expected only PropertyNotFound without cascading TypeMismatch, got: {:?}",
        res_prop.diagnostics
    );
    assert_eq!(res_prop.diagnostics[0].code, TypeDiagCode::PropertyNotFound);

    let res_call = infer_js(
        "/** @param {number} n */ function take(n) { return n; }\nconst x = 123;\ntake(x());\n",
        InferOptions::default(),
    );
    assert_eq!(
        res_call.diagnostics.len(),
        1,
        "expected only NotCallable without cascading TypeMismatch, got: {:?}",
        res_call.diagnostics
    );
    assert_eq!(res_call.diagnostics[0].code, TypeDiagCode::NotCallable);
}

#[test]
fn p1_class_empty_array_field_evolves_without_never_mismatch() {
    let res = infer_js(
        "class Bag {\n  constructor() { this.items = []; }\n  add(x) { this.items.push(x); }\n}\nconst b = new Bag();\nb.add(1);\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics when pushing to class empty array field, got: {:?}",
        res.diagnostics
    );
}
