use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn check_js(src: &str, opts: CheckOptions) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/slice4b.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
}

fn infer_js(src: &str, opts: InferOptions) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/slice4b.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &opts)
}

fn diag_codes(res: &lyze_types::UnitInferenceResult) -> Vec<TypeDiagCode> {
    res.diagnostics.iter().map(|d| d.code).collect()
}

#[test]
fn template_bounds_preserved_across_inner_generic_method() {
    let src = r#"
/**
 * @typedef {object} Entity
 * @property {string} id
 */
/**
 * @template {Entity} T
 */
class Repo {
  /**
   * @template U
   * @param {U} x
   * @returns {U}
   */
  identity(x) {
    return x;
  }
  /**
   * @param {T} entity
   * @returns {string}
   */
  getId(entity) {
    return entity.id;
  }
  /**
   * @param {T} entity
   * @returns {string}
   */
  badId(entity) {
    return entity.missingProp;
  }
}
"#;
    let res = infer_js(src, InferOptions::default());
    let prop_not_found: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::PropertyNotFound)
        .collect();
    assert_eq!(prop_not_found.len(), 1, "got: {prop_not_found:?}");
    assert!(prop_not_found[0].message.contains("missingProp"));
}

#[test]
fn extends_specializes_partial_utility_param() {
    let src = r#"
/**
 * @typedef {object} Task
 * @property {string} id
 * @property {string} title
 * @property {string} status
 */
/**
 * @template T
 */
class Repo {
  /**
   * @param {string} id
   * @param {Partial<T>} patch
   * @returns {string}
   */
  update(id, patch) {
    return id + String(patch);
  }
}
/**
 * @extends {Repo<Task>}
 */
class TaskRepo extends Repo {}
const repo = new TaskRepo();
repo.update('1', { status: 'done' });
repo.update('1', { status: 123 });
"#;
    let res = infer_js(src, InferOptions::default());
    let mismatches: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::TypeMismatch)
        .collect();
    assert_eq!(mismatches.len(), 1, "got: {mismatches:?}");
}

#[test]
fn jsdoc_type_annotation_on_unknown_tiering() {
    let src = r#"
/**
 * @param {() => unknown} rpcCall
 */
function run(rpcCall) {
  /** @type {{ name: string }} */
  const ok = rpcCall();
  /** @type {{ name: string }} */
  const bad = 42;
  return ok.name + String(bad.name);
}
"#;
    let default_diags = check_js(src, CheckOptions::default());
    let default_mismatches: Vec<_> = default_diags
        .iter()
        .filter(|d| d.code == "type-mismatch")
        .collect();
    assert_eq!(default_mismatches.len(), 1, "got: {default_diags:?}");

    let strict_diags = check_js(
        src,
        CheckOptions {
            strict: true,
            ..Default::default()
        },
    );
    let strict_mismatches: Vec<_> = strict_diags
        .iter()
        .filter(|d| d.code == "type-mismatch")
        .collect();
    assert_eq!(strict_mismatches.len(), 2, "got: {strict_diags:?}");
}

#[test]
fn summary_compiler_skips_mutated_guarded_this_field_return() {
    let src = r#"
class Box {
  /** @type {{ value: number } | null} */
  #inner = null;
  ensure() {
    if (!this.#inner) {
      this.#inner = { value: 42 };
    }
    return this.#inner;
  }
}
const b = new Box();
const inner = b.ensure();
const v = inner.value;
"#;
    let res = infer_js(src, InferOptions::default());
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "got: {:?}",
        res.diagnostics
    );
}

#[test]
fn json_parse_and_array_index_strict_null_tiering() {
    let src = r#"
function run(raw, arr) {
  const parsed = JSON.parse(raw);
  const first = arr[0];
  return { parsed, first };
}
"#;
    let default_opts = InferOptions::default();
    let default_res = infer_js(src, default_opts);
    assert!(
        default_res.diagnostics.is_empty(),
        "got: {:?}",
        default_res.diagnostics
    );

    let strict_null_opts = InferOptions {
        strict_null: true,
        ..InferOptions::default()
    };
    let strict_null_res = infer_js(src, strict_null_opts);
    assert!(
        strict_null_res
            .diagnostics
            .iter()
            .all(|d| d.code != TypeDiagCode::PropertyNotFound),
        "got: {:?}",
        strict_null_res.diagnostics
    );
    let strict_null_deref = check_js(
        "/** @param {Array<{ name: string }>} arr */\nfunction f(arr) { const x = arr[0]; return x.name; }\n",
        CheckOptions {
            strict_null: true,
            ..Default::default()
        },
    );
    assert!(
        strict_null_deref
            .iter()
            .any(|d| d.code == "nullable-access"),
        "expected nullable-access in --strict-null, got: {strict_null_deref:?}"
    );
    let default_deref = check_js(
        "/** @param {Array<{ name: string }>} arr */\nfunction f(arr) { const x = arr[0]; return x.name; }\n",
        CheckOptions::default(),
    );
    assert!(
        !default_deref.iter().any(|d| d.code == "nullable-access"),
        "unexpected nullable-access in default mode: {default_deref:?}"
    );
}

#[test]
fn json_stringify_does_not_warn_without_strict_throws() {
    let src = "function ser(x) { return JSON.stringify(x); }\nser({ a: 1 });\n";
    let res = infer_js(src, InferOptions::default());
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::MayThrow),
        "unexpected may-throw on JSON.stringify in default mode: {:?}",
        res.diagnostics
    );
}

#[test]
fn map_get_and_record_index_suppress_false_undef_and_promise_warnings() {
    let src = r#"
/** @param {Map<string, Promise<number>>} cache @param {string} k */
function checkCache(cache, k) {
  const cached = cache.get(k);
  if (cached) {
    return cached;
  }
  return Promise.resolve(0);
}
/** @param {Record<string, string>} files @param {string} id */
function lookupFile(files, id) {
  const code = files[id];
  if (code === undefined) {
    return '';
  }
  return code;
}
/** @param {Map<string, { id: string }>} m @param {string} k */
function hasEntry(m, k) {
  const entry = m.get(k);
  return entry !== undefined;
}
"#;
    let res = infer_js(src, InferOptions::default());
    assert!(
        !res.diagnostics.iter().any(|d| matches!(
            d.code,
            TypeDiagCode::ImpossibleComparison | TypeDiagCode::MisusedPromise
        )),
        "got: {:?}",
        res.diagnostics
    );
}

#[test]
fn literal_union_property_and_index_mutation_do_not_widen() {
    let src = r#"
/**
 * @typedef {{ status: 'idle' | 'ok' | 'stale' }} Node
 */
/**
 * @param {Node} node
 * @returns {Node}
 */
function markStale(node) {
  node.status = 'stale';
  return node;
}
/**
 * @returns {Record<string, 'number' | 'string' | 'empty'>}
 */
function inferCols() {
  /** @type {Record<string, 'number' | 'string' | 'empty'>} */
  const types = {};
  types['a'] = 'empty';
  types['b'] = 'number';
  return types;
}
"#;
    let res = infer_js(src, InferOptions::default());
    assert!(
        diag_codes(&res).is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn create_element_ns_works_on_document_param_and_const_ns() {
    let src = r#"
const SVG_NS = 'http://www.w3.org/2000/svg';
/**
 * @param {Document} doc
 * @returns {SVGSVGElement}
 */
function makeSvg(doc) {
  const svg = doc.createElementNS(SVG_NS, 'svg');
  return svg;
}
"#;
    let res = infer_js(src, InferOptions::default());
    assert!(
        diag_codes(&res).is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}
