use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{
    ExportedNominalDef, ExportedPropTy, ExportedTy, InferOptions, NominalKey, NominalOrigin,
    PropVisibility, TypeDiagCode, TypeStore, infer_unit,
};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z1.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
}

#[test]
fn z1d_static_string_and_numeric_object_keys() {
    let pos_src = r#"
const SIZES = { 'SCALAR': 1, 'VEC2': 2, 0: 'zero' };
const a = SIZES.SCALAR;
const b = SIZES['VEC2'];
const c = SIZES[0];
const d = a + b;
"#;
    let res = infer_js(pos_src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let neg_src = r#"
const SIZES = { 'SCALAR': 1, 'VEC2': 2 };
const bad = SIZES.MISSING;
"#;
    let neg_res = infer_js(neg_src, false);
    assert!(
        neg_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound for missing key on closed quoted-key object, got: {:?}",
        neg_res.diagnostics
    );
}

#[test]
fn z1a_import_nominal_arena_preserves_open_on_forward_ref() {
    let key_a = NominalKey {
        origin: NominalOrigin::Module {
            file_hash: 1,
            def_idx: 0,
        },
        name: Box::from("NodeA"),
    };
    let key_b = NominalKey {
        origin: NominalOrigin::Module {
            file_hash: 1,
            def_idx: 1,
        },
        name: Box::from("OpenNodeB"),
    };
    let key_c = NominalKey {
        origin: NominalOrigin::Module {
            file_hash: 1,
            def_idx: 2,
        },
        name: Box::from("ClosedNodeC"),
    };
    let defs = vec![
        ExportedNominalDef {
            key: key_a.clone(),
            parent: None,
            properties: vec![
                ExportedPropTy {
                    name: Box::from("b"),
                    ty: ExportedTy::Nominal(key_b.clone()),
                    optional: false,
                    readonly: false,
                    visibility: PropVisibility::Public,
                },
                ExportedPropTy {
                    name: Box::from("c"),
                    ty: ExportedTy::Nominal(key_c.clone()),
                    optional: false,
                    readonly: false,
                    visibility: PropVisibility::Public,
                },
            ],
            string_index: None,
            number_index: None,
            open: false,
            strict_closed: false,
            init_fields: Vec::new(),
            param_truthy_non_null_fields: Vec::new(),
            super_type_args: Vec::new(),
            alias_ty: None,
            abstract_methods: Vec::new(),
            explicit_void_methods: Vec::new(),
        },
        ExportedNominalDef {
            key: key_b,
            parent: None,
            properties: Vec::new(),
            string_index: None,
            number_index: None,
            open: true,
            strict_closed: false,
            init_fields: Vec::new(),
            param_truthy_non_null_fields: Vec::new(),
            super_type_args: Vec::new(),
            alias_ty: None,
            abstract_methods: Vec::new(),
            explicit_void_methods: Vec::new(),
        },
        ExportedNominalDef {
            key: key_c,
            parent: None,
            properties: Vec::new(),
            string_index: None,
            number_index: None,
            open: false,
            strict_closed: false,
            init_fields: Vec::new(),
            param_truthy_non_null_fields: Vec::new(),
            super_type_args: Vec::new(),
            alias_ty: None,
            abstract_methods: Vec::new(),
            explicit_void_methods: Vec::new(),
        },
    ];
    let src = r#"
/** @param {NodeA} a */
export function use(a) {
    const ok = a.b.anySwizzle;
    const bad = a.c.missing;
    return [ok, bad];
}
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/z1a_use.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        imported_nominals: defs.into_iter().map(std::sync::Arc::new).collect(),
        ..InferOptions::default()
    };
    let res = infer_unit(&hir, &opts);
    let prop_not_found: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::PropertyNotFound)
        .collect();
    assert!(
        prop_not_found.iter().any(|d| d.message.contains("missing")),
        "expected PropertyNotFound for closed forward nominal c.missing, got: {:?}",
        res.diagnostics
    );
    assert!(
        !prop_not_found
            .iter()
            .any(|d| d.message.contains("anySwizzle")),
        "open forward nominal b.anySwizzle must not emit PropertyNotFound, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn z1e_open_object_path_narrowing_stays_dynamic_open_prop() {
    let src = r#"
/** @param {number} n */
function takeNum(n) { return n; }

/** @param {Object} json */
export function read(json) {
    if (json.sheenColor !== undefined) {
        takeNum(json.sheenColor);
        return json.sheenColor;
    }
    return 0;
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "open object narrowed prop must not collapse to unknown: {:?}",
        res.diagnostics
    );
    let neg_src = r#"
/** @param {number} n */
function takeNum(n) { return n; }

/** @param {unknown} x */
export function checkUnknown(x) {
    if (x !== undefined) {
        takeNum(x);
    }
}
"#;
    let neg_res = infer_js(neg_src, true);
    assert!(
        neg_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::TypeMismatch),
        "strict unknown parameter must still emit TypeMismatch, got: {:?}",
        neg_res.diagnostics
    );
}

#[test]
fn z1c_pure_esm_no_dom_jsdoc_node_collision() {
    let esm_src = r#"
/** @param {Node} node */
export function update(node) {
    return node.getUpdateBeforeType(this);
}
"#;
    let mut db = RootDatabase::new();
    let esm_file = db.set_file(
        PathBuf::from("/test/NodeFrame.js"),
        FileKind::Js,
        Arc::from(esm_src),
        Durability::LOW,
    );
    let esm_diags = check_file_with_options(&db, esm_file, CheckOptions::default());
    assert!(
        esm_diags.iter().all(|d| d.code != "property-not-found"),
        "pure ESM without DOM usage must not resolve JSDoc Node to closed DOM Node: {:?}",
        esm_diags
    );

    let dom_src = r#"
/** @param {Node} node */
export function readDom(node) {
    const _doc = document;
    return node.notARealDomMethod();
}
"#;
    let dom_file = db.set_file(
        PathBuf::from("/test/dom_user.js"),
        FileKind::Js,
        Arc::from(dom_src),
        Durability::LOW,
    );
    let dom_diags = check_file_with_options(&db, dom_file, CheckOptions::default());
    assert!(
        dom_diags.iter().any(|d| d.code == "property-not-found"),
        "DOM-using file must still resolve JSDoc Node to DOM Node: {:?}",
        dom_diags
    );
}

#[test]
fn z1_typed_array_number_index_is_concrete_number() {
    let src = r#"
const arr = new Float32Array(16);
const x = arr[0];
const b = new BigInt64Array(4);
const y = b[0];
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let mut found_number = false;
    let mut found_bigint = false;
    for &tid in &res.binding_types {
        if tid == TypeStore::NUMBER {
            found_number = true;
        }
        if tid == TypeStore::BIGINT {
            found_bigint = true;
        }
    }
    assert!(
        found_number,
        "expected Float32Array[0] binding to be concrete number"
    );
    assert!(
        found_bigint,
        "expected BigInt64Array[0] binding to be concrete bigint"
    );
}
