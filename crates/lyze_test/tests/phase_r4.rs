use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> (lyze_hir::HirUnit, lyze_types::UnitInferenceResult) {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_r4.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    let res = infer_unit(&hir, &opts);
    ((*hir).clone(), res)
}

fn diag_codes(res: &lyze_types::UnitInferenceResult) -> Vec<TypeDiagCode> {
    res.diagnostics.iter().map(|d| d.code).collect()
}

#[test]
fn r4_access_path_this_and_nested_narrowing() {
    let src = r#"
class Node {
  constructor() {
    /** @type {{ b: { c: number } | null } | null} */
    this.a = null;
  }
  read() {
    if (this.a && this.a.b) {
      return this.a.b.c;
    }
    return 0;
  }
  assignAndRead() {
    this.a = { b: { c: 42 } };
    return this.a.b.c;
  }
}
export { Node };
"#;
    let (_hir, res) = infer_js(src, true);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r4_assign_unwrap_regex_exec_while() {
    let src = r#"
export function scan(s) {
  const re = /foo(\d+)/g;
  let m;
  let out = "";
  while ((m = re.exec(s)) !== null) {
    out += m[1];
  }
  return out;
}
"#;
    let (_hir, res) = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r4_local_shape_nested_update_and_closed_literal() {
    let ok_src = r#"
export function build() {
  const d = { sub: {} };
  d.sub.x = 1;
  return d.sub.x + 2;
}
"#;
    let (_hir, ok_res) = infer_js(ok_src, false);
    assert!(
        ok_res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        ok_res.diagnostics
    );

    let bad_src = r#"
export function broken() {
  const obj = { count: 5 };
  return obj.missing + 1;
}
"#;
    let (_hir2, bad_res) = infer_js(bad_src, false);
    assert!(
        diag_codes(&bad_res).contains(&TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound for closed literal, got: {:?}",
        bad_res.diagnostics
    );
}

#[test]
fn r4_this_alias_readonly_and_view_propagation() {
    let src = r#"
class XR {
  constructor() {
    /** @readonly */
    this.isPresenting = false;
    /** @type {{ x: number } | null} */
    this.v = null;
  }
  start() {
    const scope = this;
    scope.isPresenting = true;
  }
  readView() {
    const v = this.v;
    if (v) {
      return this.v.x;
    }
    return 0;
  }
}
export { XR };
"#;
    let (_hir, res) = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r4_flag_implication_narrows_guarded_binding() {
    let src = r#"
function make() {
  return { run() { return 1; } };
}
export function exec(hasA) {
  let a = null;
  if (hasA) {
    a = make();
  }
  if (hasA) {
    return a.run();
  }
  return 0;
}
"#;
    let (_hir, res) = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r4_this_field_deltas_and_selective_call_invalidation() {
    let src = r#"
class Box3 {
  constructor() {
    this.min = 0;
  }
}
class Geo {
  constructor() {
    /** @type {Box3 | null} */
    this.boundingBox = null;
  }
  computeBoundingBox() {
    this.boundingBox = new Box3();
  }
}
function pureHelper(x) {
  return x + 1;
}
export function run(geo, n) {
  geo.computeBoundingBox();
  const y = pureHelper(n);
  return geo.boundingBox.min + y;
}
"#;
    let (_hir, res) = infer_js(src, false);
    assert!(
        res.diagnostics
            .iter()
            .all(|d| d.code == TypeDiagCode::CannotInferType),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r4_empty_matching_regex_exec_vs_non_empty() {
    let ok_src = r#"
export function skipWs(s, pos) {
  const re = /(?:\s)*/g;
  re.lastIndex = pos;
  return re.exec(s)[0];
}
"#;
    let (_hir, ok_res) = infer_js(ok_src, false);
    assert!(
        ok_res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        ok_res.diagnostics
    );

    let bad_src = r#"
export function findFoo(s, pos) {
  const re = /foo/g;
  re.lastIndex = pos;
  return re.exec(s)[0];
}
"#;
    let (_hir2, bad_res) = infer_js(bad_src, false);
    assert!(
        diag_codes(&bad_res).contains(&TypeDiagCode::NullableAccess),
        "expected NullableAccess for non-empty regex, got: {:?}",
        bad_res.diagnostics
    );
}
