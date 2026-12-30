use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_syntax::{TypeExpr, parse_type_expr};
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_r5.js"),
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

fn diag_codes(res: &lyze_types::UnitInferenceResult) -> Vec<TypeDiagCode> {
    res.diagnostics.iter().map(|d| d.code).collect()
}

#[test]
fn r5_lexical_typescope_shadows_dom_node_and_resolves_image_instance() {
    let src = r#"
class Node {
  constructor() {
    this.customValue = 42;
  }
}

/**
 * @param {Node} n
 * @returns {number}
 */
export function readCustom(n) {
  return n.customValue;
}

/**
 * @param {Image} img
 * @returns {number}
 */
export function imageWidth(img) {
  return img.width;
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r5_jsdoc_namepath_union_parses_cleanly() {
    let parsed = parse_type_expr("(LoopNode~Params|loopBodyCallback)");
    assert!(
        matches!(&parsed, TypeExpr::Union(items) if items.len() == 2),
        "expected 2-arm union for namepath, got: {parsed:?}"
    );

    let mod_parsed = parse_type_expr("module:Foo~Bar");
    assert!(
        matches!(&mod_parsed, TypeExpr::Named { name, .. } if name.as_ref() == "Foo~Bar"),
        "expected Named(Foo~Bar), got: {mod_parsed:?}"
    );

    let truncated = parse_type_expr("(number | string) garbage");
    assert!(
        matches!(truncated, TypeExpr::UnsupportedDts),
        "expected UnsupportedDts for trailing tokens, got: {truncated:?}"
    );
}

#[test]
fn r5_jsdoc_ast_reconciliation_and_base_optionality_and_untyped_param() {
    let src = r#"
class Curve {
  /**
   * @param {number} t
   * @param {number} [optionalTarget]
   */
  getPoint() {}
}

class Loader {
  /**
   * @param {string} url
   * @param {Function} onLoad
   * @param {Function} [onProgress]
   * @param {Function} [onError]
   */
  load(url, onLoad, onProgress, onError) {}
}

class CustomLoader extends Loader {
  /**
   * @param {string} url
   * @param {Function} onLoad
   * @param {Function} onProgress
   * @param {Function} onError
   */
  load(url, onLoad, onProgress, onError) {}
}

/**
 * @param a
 */
function untyped(a) {
  return a;
}

export function run() {
  const c = new Curve();
  c.getPoint(0.5);
  c.getPoint(0.5, 1);

  const l = new CustomLoader();
  l.load("a.png", () => {});

  return untyped(1);
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );

    let extra_res = infer_js(
        r#"
/** @param a */
function untyped(a) { return a; }
export const x = untyped(1, 2);
"#,
        false,
    );
    assert!(
        extra_res.diagnostics.is_empty(),
        "bare untyped @param should stay PlainJs: {:?}",
        extra_res.diagnostics
    );
}

#[test]
fn r5_optional_param_subtyping_and_sentinel_null_default() {
    let src = r#"
/**
 * @param {number} [x]
 * @returns {number}
 */
export function opt(x) {
  return x ?? 0;
}

/**
 * @param {number | undefined} v
 */
export function passOpt(v) {
  return opt(v);
}

export function withNullDefault(x = null) {
  return x;
}

export const callNullDefault = withNullDefault("hello");
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r5_loop_havoc_instanceof_function_and_arity_parametric_always_throws() {
    let src = r#"
function checkLoop(arr) {
  let state = 0;
  for (const x of arr) {
    state = x;
  }
  if (state === 0) {
    throw new Error("empty");
  }
  return state;
}

function checkFn(cb) {
  if (!(cb instanceof Function)) {
    throw new Error("not a fn");
  }
  return cb;
}

function errHelper(code, msg, noThrow) {
  const e = new Error(msg);
  if (!noThrow) {
    throw e;
  }
  return e;
}

function divide(a, b) {
  if (b === 0) {
    throw new RangeError("div zero");
  }
  return a / b;
}

export const a = checkLoop([1, 2]);
export const b = checkFn(() => 1);
export const c = errHelper(1, "boom");
export const d = divide(10, 0);
"#;
    let res = infer_js(src, false);
    let always_throws: Vec<&str> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::AlwaysThrows)
        .map(|d| d.message.as_str())
        .collect();
    assert_eq!(
        always_throws.len(),
        1,
        "expected only divide(10, 0) to emit AlwaysThrows, got: {:?}",
        res.diagnostics
    );
    assert!(
        always_throws[0].contains("RangeError"),
        "expected RangeError AlwaysThrows, got: {:?}",
        diag_codes(&res)
    );
}
