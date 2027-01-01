use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_proof::{ProofMode, verify_unit_proof};
use lyze_types::{InferOptions, infer_unit};
use std::path::PathBuf;
use std::sync::Arc;

fn check_certified(path: &str, src: &str) -> Vec<String> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from(path),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let opts = CheckOptions {
        strict: false,
        strict_null: true,
        strict_throws: true,
        verify_invariants: true,
        certified: true,
    };
    check_file_with_options(&db, file, opts)
        .into_iter()
        .map(|d| d.code.to_string())
        .collect()
}

#[test]
fn certified_positive_valid_module_passes_cleanly() {
    let src = r#"
/**
 * @param {number} a
 * @param {number} b
 * @returns {number}
 */
export function add(a, b) {
  return a + b;
}

/** @type {(number | string)[]} */
export const fresh = [1, 2];

/**
 * @param {number[]} xs
 * @returns {number}
 */
export function firstOrZero(xs) {
  const v = xs[0];
  if (typeof v === "number") {
    return v;
  }
  return 0;
}
"#;
    let codes = check_certified("/cert_ok.js", src);
    assert!(codes.is_empty(), "expected 0 diagnostics, got {codes:?}");

    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/cert_ok.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(
        &hir,
        &InferOptions {
            strict: true,
            strict_null: true,
            strict_throws: true,
            certified: true,
            emit_proof_cert: true,
            ..Default::default()
        },
    );
    assert!(verify_unit_proof(&hir, &res, ProofMode::Certified).is_empty());
}

#[test]
fn certified_rejects_dynamic_escape_hatches() {
    let cases = [
        ("eval", r#"export const x = eval("1 + 1");"#),
        (
            "new Function",
            r#"export const f = new Function("return 1");"#,
        ),
        ("Function()", r#"export const f = Function("return 1");"#),
        ("with", r#"export function f(o) { with (o) { return 1; } }"#),
        ("Proxy", r#"export const p = new Proxy({}, {});"#),
        (
            "Proxy.revocable",
            r#"export const p = Proxy.revocable({}, {});"#,
        ),
        (
            "setTimeout string",
            r#"export const id = setTimeout("alert(1)", 0);"#,
        ),
        (
            "__proto__",
            r#"export function f(o) { o.__proto__ = null; }"#,
        ),
        (
            "Object.setPrototypeOf",
            r#"export function f(o) { Object.setPrototypeOf(o, null); }"#,
        ),
        (
            "Reflect.setPrototypeOf",
            r#"export function f(o) { Reflect.setPrototypeOf(o, null); }"#,
        ),
        (
            "Object.prototype mutation",
            r#"export function f() { Object.prototype.evil = 1; }"#,
        ),
        ("sloppy classic script", r#"const x = 1; const y = x + 2;"#),
    ];

    for (label, src) in cases {
        let codes = check_certified("/cert_escape.js", src);
        assert!(
            codes.iter().any(|c| c == "certified-dynamic-escape"),
            "case `{label}` expected certified-dynamic-escape, got {codes:?}"
        );
    }
}

#[test]
fn certified_rejects_strict_script_sloppy_only_when_missing_directive() {
    let strict_script = r#""use strict";
const x = 1;
const y = x + 2;
"#;
    let codes = check_certified("/strict_script.js", strict_script);
    assert!(
        !codes.iter().any(|c| c == "certified-dynamic-escape"),
        "expected strict script to pass directive check, got {codes:?}"
    );
}

#[test]
fn certified_rejects_gradual_downcast_from_any() {
    let src = r#"
/** @type {any} */
const raw = 1;
/** @type {number} */
export const n = raw;
"#;
    let codes = check_certified("/downcast.js", src);
    assert!(
        codes.iter().any(|c| c == "certified-gradual-downcast"),
        "expected certified-gradual-downcast, got {codes:?}"
    );
}

#[test]
fn certified_rejects_impure_coercion_on_unknown_and_object() {
    let src = r#"
/** @param {unknown} x */
export function f(x) {
  return x + 1;
}
/** @param {{ a: number }} o */
export function g(o) {
  return `${o}`;
}
"#;
    let codes = check_certified("/coercion.js", src);
    let impure_count = codes
        .iter()
        .filter(|c| c.as_str() == "certified-impure-coercion")
        .count();
    assert!(
        impure_count >= 2,
        "expected >=2 certified-impure-coercion diagnostics, got {codes:?}"
    );
}

#[test]
fn certified_enforces_mutable_array_invariance_but_allows_fresh_literal() {
    let bad = r#"
/** @type {number[]} */
const nums = [1, 2];
/** @type {(number | string)[]} */
export const widened = nums;
"#;
    let bad_codes = check_certified("/var_bad.js", bad);
    assert!(
        bad_codes
            .iter()
            .any(|c| c == "certified-variance-violation"),
        "expected certified-variance-violation for aliased array, got {bad_codes:?}"
    );

    let good = r#"
/** @type {(number | string)[]} */
export const fresh = [1, 2];
"#;
    let good_codes = check_certified("/var_good.js", good);
    assert!(
        good_codes.is_empty(),
        "expected fresh literal to pass invariance check, got {good_codes:?}"
    );
}

#[test]
fn certified_includes_undefined_on_unchecked_array_and_typed_array_index() {
    let src = r#"
/**
 * @param {number[]} xs
 * @param {number} i
 * @returns {number}
 */
export function readArr(xs, i) {
  return xs[i];
}
/**
 * @param {Uint8Array} ta
 * @param {number} i
 * @returns {number}
 */
export function readTa(ta, i) {
  return ta[i];
}
"#;
    let codes = check_certified("/oob.js", src);
    let mismatches = codes
        .iter()
        .filter(|c| c.as_str() == "type-mismatch")
        .count();
    assert!(
        mismatches >= 2,
        "expected >=2 type-mismatch for unchecked array/typed-array index, got {codes:?}"
    );
}

#[test]
fn certified_rejects_class_split_init_but_allows_ctor_init() {
    let split = r#"
export class Service {
  constructor() {
    /** @type {{ port: number } | null} */
    this.cfg = null;
  }
  init() {
    this.cfg = { port: 8080 };
  }
  port() {
    return this.cfg.port;
  }
}
"#;
    let split_codes = check_certified("/split_init.js", split);
    assert!(
        split_codes
            .iter()
            .any(|c| c == "certified-class-invariant" || c == "nullable-access"),
        "expected split-init class rejection in certified mode, got {split_codes:?}"
    );

    let ctor = r#"
export class Service {
  constructor() {
    this.cfg = { port: 8080 };
  }
  port() {
    return this.cfg.port;
  }
}
"#;
    let ctor_codes = check_certified("/ctor_init.js", ctor);
    assert!(
        ctor_codes.is_empty(),
        "expected ctor-initialized class to pass certified mode, got {ctor_codes:?}"
    );
}

#[test]
fn certified_invalidates_path_narrowing_on_impure_call_only() {
    let impure = r#"
/**
 * @param {{ val: number | null }} box
 */
function mutate(box) {
  box.val = null;
}
/**
 * @param {{ val: number | null }} box
 * @returns {string}
 */
export function bad(box) {
  if (box.val !== null) {
    mutate(box);
    return box.val.toFixed();
  }
  return "0";
}
"#;
    let impure_codes = check_certified("/impure_path.js", impure);
    assert!(
        impure_codes.iter().any(|c| c == "nullable-access"),
        "expected impure call to invalidate box.val narrowing, got {impure_codes:?}"
    );

    let pure = r#"
/**
 * @param {{ val: number | null }} box
 * @returns {string}
 */
export function good(box) {
  if (box.val !== null) {
    Math.abs(1);
    return box.val.toFixed();
  }
  return "0";
}
"#;
    let pure_codes = check_certified("/pure_path.js", pure);
    assert!(
        pure_codes.is_empty(),
        "expected pure Math.abs call to preserve box.val narrowing, got {pure_codes:?}"
    );
}

#[test]
fn certified_allows_frozen_object_covariance_but_rejects_mutable_alias() {
    let frozen_src = r#"
/** @param {{ kind: string, name: string }} x */
function take(x) {
  return x.name;
}
export function ok() {
  const scalar = Object.freeze({ kind: "Scalar", name: "String" });
  return take(scalar);
}
"#;
    let frozen_codes = check_certified("/frozen_cov.js", frozen_src);
    assert!(
        !frozen_codes
            .iter()
            .any(|c| c == "certified-variance-violation"),
        "expected frozen object to widen covariantly in certified mode, got {frozen_codes:?}"
    );

    let mutable_src = r#"
/** @param {{ kind: string, name: string }} x */
function take(x) {
  return x.name;
}
export function bad() {
  /** @type {{ kind: "Scalar", name: "String" }} */
  const scalar = { kind: "Scalar", name: "String" };
  return take(scalar);
}
"#;
    let mutable_codes = check_certified("/mutable_cov.js", mutable_src);
    assert!(
        mutable_codes
            .iter()
            .any(|c| c == "certified-variance-violation"),
        "expected unfrozen aliased object to trigger certified-variance-violation, got {mutable_codes:?}"
    );
}

#[test]
fn certified_proxy_handler_reinfer_has_zero_orphaned_escape_hatches() {
    let src = r#"
const handler = {
  has(target, prop) {
    return Reflect.has(target, prop);
  }
};
export const p = new Proxy({ a: 1 }, handler);
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/proxy_cert.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let hir = (*lyze_hir::unit_hir(&db, JsUnit::Standalone(file))).clone();
    let opts = lyze_types::InferOptions {
        strict: false,
        strict_null: true,
        strict_throws: true,
        certified: true,
        emit_proof_cert: true,
        ..lyze_types::InferOptions::default()
    };
    let res = lyze_types::infer_unit(&hir, &opts);
    let violations = lyze_proof::verify_unit_proof(&hir, &res, lyze_proof::ProofMode::Certified);
    assert!(
        violations.is_empty(),
        "expected 0 proof violations on Proxy handler re-infer, got: {violations:?}"
    );
}
