use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, Diagnostic, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_src(src: &str, strict: bool) -> (Arc<lyze_hir::HirUnit>, lyze_types::UnitInferenceResult) {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_r2.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(
        &hir,
        &InferOptions {
            strict,
            ..Default::default()
        },
    );
    (hir, res)
}

fn check_temp_files(files: &[(&str, &str)], strict: bool) -> Vec<Diagnostic> {
    let mut db = RootDatabase::new();
    let mut source_files = Vec::new();
    for (rel, content) in files {
        let path = PathBuf::from(format!("/wave_r2/{rel}"));
        let sf = db.set_file(path, FileKind::Js, Arc::from(*content), Durability::LOW);
        source_files.push(sf);
    }
    let opts = CheckOptions {
        strict,
        ..Default::default()
    };
    let mut out = Vec::new();
    for sf in source_files {
        out.extend(check_file_with_options(&db, sf, opts));
    }
    out
}

#[test]
fn r2_1_defensive_oob_undefined_check_default_mode() {
    let ok_src = r#"
class Tracker {
  constructor() {
    this._ts = [1, 2, 3];
  }
  prune(cutoff) {
    const oldest = this._ts[0];
    if (oldest !== undefined && oldest < cutoff) {
      this._ts.shift();
    }
  }
}
export function drain(stack) {
  const arr = [1, 2, 3];
  const cur = arr.pop();
  if (cur === undefined) return 0;
  return cur + (stack.length ? 1 : 0);
}
"#;
    let (_, res) = infer_src(ok_src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ImpossibleComparison),
        "unexpected impossible-comparison: {:?}",
        res.diagnostics
    );

    let bad_src = r#"
export function bad() {
  const n = 42;
  return n === undefined;
}
"#;
    let (_, bad) = infer_src(bad_src, false);
    assert!(
        bad.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ImpossibleComparison),
        "expected impossible-comparison on const n = 42; n === undefined: {:?}",
        bad.diagnostics
    );
}

#[test]
fn r2_1_strict_access_path_bounds_and_update_prefix_postfix() {
    let src = r#"
/** @param {{ args: number[] }} expr */
export function narrowedLen(expr) {
  if (expr.args.length < 2 || expr.args.length > 3) return 0;
  return expr.args[0] + expr.args[1];
}

class ParticleBox {
  #particles = [1, 2, 3];
  sum() {
    let total = 0;
    for (let i = 0; i < this.#particles.length; i++) {
      total += this.#particles[i];
    }
    for (let j = this.#particles.length - 1; j >= 0; j--) {
      total += this.#particles[j];
    }
    return total;
  }
}

/** @param {number[]} queue */
export function postfixQueue(queue) {
  let head = 0;
  let sum = 0;
  while (head < queue.length) {
    sum += queue[head++];
  }
  return sum;
}
export { ParticleBox };
"#;
    let (_, res) = infer_src(src, true);
    assert!(
        !res.diagnostics.iter().any(|d| matches!(
            d.code,
            TypeDiagCode::TypeMismatch | TypeDiagCode::NullableAccess
        )),
        "unexpected strict diagnostics on bounds-checked access paths: {:?}",
        res.diagnostics
    );

    let bad_prefix = r#"
/** @param {number[]} queue */
export function prefixQueue(queue) {
  let head = 0;
  let sum = 0;
  while (head < queue.length) {
    sum += queue[++head].valueOf();
  }
  return sum;
}
"#;
    let (_, bad) = infer_src(bad_prefix, true);
    assert!(
        bad.diagnostics.iter().any(|d| matches!(
            d.code,
            TypeDiagCode::NullableAccess | TypeDiagCode::TypeMismatch
        )),
        "expected strict error on queue[++head]: {:?}",
        bad.diagnostics
    );
}

#[test]
fn r2_1_union_alias_display_preserved() {
    let mut store = lyze_types::TypeStore::new();
    let a = store.string_lit("a");
    let b = store.string_lit("b");
    let c = store.string_lit("c");
    let d = store.string_lit("d");
    let expr_ty = store.union([a, b, c, d]);
    store.set_type_alias(expr_ty, "Expr".into());
    let opt_expr = store.union([expr_ty, lyze_types::TypeStore::UNDEFINED]);
    assert_eq!(store.display(opt_expr), "Expr | undefined");
}

#[test]
fn r2_2_union_of_arrays_pop_invalidates_length() {
    let src = r#"
export function run(flag) {
  let frames = flag ? [1, 2] : [3, 4];
  if (frames.length === 0) return 0;
  frames.pop();
  return frames.length === 0 ? 1 : 2;
}
"#;
    let (_, res) = infer_src(src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ImpossibleComparison),
        "unexpected impossible-comparison after frames.pop(): {:?}",
        res.diagnostics
    );
}

#[test]
fn r2_3_cross_module_strict_closes_es6_class() {
    let span_js = r#"
export class Span {
  constructor(start, end) {
    this.start = start;
    this.end = end;
  }
}
"#;
    let main_js = r#"
import { Span } from './span.js';
export function readBad() {
  return new Span(0, 5).strt;
}
export function readGood() {
  return new Span(0, 5).start;
}
"#;
    let strict_diags = check_temp_files(&[("span.js", span_js), ("main.js", main_js)], true);
    assert!(
        strict_diags
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("strt")),
        "expected property-not-found for .strt in --strict: {strict_diags:?}"
    );
    assert!(
        !strict_diags
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("start")),
        "unexpected property-not-found for .start in --strict: {strict_diags:?}"
    );
}

#[test]
fn r2_4_typed_array_element_domains() {
    let src = r#"
/**
 * @param {Uint8Array} u8
 * @param {BigUint64Array} bu64
 */
export function read(u8, bu64) {
  const byte = u8[0];
  const big = bu64[0];
  return [byte, big];
}
"#;
    let (hir, res) = infer_src(src, false);
    let byte_b = hir
        .bindings
        .iter()
        .position(|b| b.name.as_ref() == "byte")
        .unwrap();
    let big_b = hir
        .bindings
        .iter()
        .position(|b| b.name.as_ref() == "big")
        .unwrap();
    assert_eq!(
        res.store.display(res.binding_types[byte_b]),
        "number ([0, 255], int)"
    );
    assert_eq!(
        res.store.display(res.binding_types[big_b]),
        "bigint (>= 0n)"
    );
}

#[test]
fn r2_4_proxy_variable_handler_context() {
    let src = r#"
export function makeProxy(target) {
  const handler = {
    get(t, p) {
      return Reflect.get(t, p);
    },
    set(t, p, v) {
      return Reflect.set(t, p, v);
    },
  };
  return new Proxy(target, handler);
}
"#;
    let (_, res) = infer_src(src, true);
    assert!(
        res.diagnostics.is_empty(),
        "expected 0 strict diagnostics for variable Proxy handler: {:?}",
        res.diagnostics
    );
}

#[test]
fn r2_4_readonly_assign_does_not_widen() {
    let src = r#"
/** @enum {string} */
const ColumnTypes = {
  STRING: "string",
  NUMBER: "number",
};
ColumnTypes.STRING = "other";
export const after = ColumnTypes.STRING;
"#;
    let (hir, res) = infer_src(src, false);
    assert!(
        res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ReadonlyAssign),
        "expected readonly-assign diagnostic: {:?}",
        res.diagnostics
    );
    let after_b = hir
        .bindings
        .iter()
        .position(|b| b.name.as_ref() == "after")
        .unwrap();
    assert_eq!(res.store.display(res.binding_types[after_b]), "\"string\"");
}

#[test]
fn r2_4_bound_method_alias_preserves_return_type() {
    let src = r#"
export class App {
  constructor() {
    this.handle = this.dispatch.bind(this);
  }
  async dispatch(req) {
    return { status: 200, url: req.url };
  }
}
export function getHandle(app) {
  return app.handle;
}
"#;
    let (hir, res) = infer_src(src, false);
    let app_ty = res
        .binding_types
        .iter()
        .enumerate()
        .find_map(|(i, &ty)| (hir.bindings[i].name.as_ref() == "App").then_some(ty))
        .unwrap();
    let inst = match res.store.get(app_ty) {
        lyze_types::Ty::Callable(c) => c.prototype_ty.unwrap(),
        _ => panic!("expected App callable"),
    };
    let handle_ty = match res.store.get(inst) {
        lyze_types::Ty::Object(o) => {
            o.properties
                .iter()
                .find(|p| p.name.as_ref() == "handle")
                .unwrap()
                .ty
        }
        _ => panic!("expected App instance object"),
    };
    let rendered = res.store.display(handle_ty);
    assert!(
        rendered.contains("Promise<"),
        "expected app.handle to return Promise<...>, got: {rendered}"
    );
}

#[test]
fn r2_1_defensive_oob_undefined_check_in_strict_bounded_loop() {
    let src = r#"
class Circuit {
  constructor() {
    this._ts = [1, 2, 3];
  }
  prune(cutoff) {
    while (this._ts.length > 0) {
      const oldest = this._ts[0];
      if (oldest !== undefined && oldest < cutoff) {
        this._ts.shift();
      } else {
        break;
      }
    }
  }
}
export { Circuit };
"#;
    for strict in [false, true] {
        let (_, res) = infer_src(src, strict);
        assert!(
            !res.diagnostics
                .iter()
                .any(|d| d.code == TypeDiagCode::ImpossibleComparison),
            "unexpected impossible-comparison (strict={strict}): {:?}",
            res.diagnostics
        );
    }
}

#[test]
fn r2_4_error_cause_property_strict() {
    let src = r#"
/** @param {unknown} err */
export function readCause(err) {
  if (err instanceof Error) {
    return err.cause;
  }
  return undefined;
}
"#;
    let (_, res) = infer_src(src, true);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "unexpected property-not-found on err.cause: {:?}",
        res.diagnostics
    );
}
