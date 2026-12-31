use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_ide::hover;

fn check_with_opts(path: &str, src: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from(path),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn strict_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn strict_null_opts() -> CheckOptions {
    CheckOptions {
        strict: false,
        strict_null: true,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn certified_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        strict_throws: true,
        verify_invariants: true,
        certified: true,
    }
}

#[test]
fn certified_loop_with_unknown_coercion_has_no_proof_violation() {
    let src = r#"
/**
 * @param {unknown[]} xs
 */
export function sumLoop(xs) {
  let acc = 0;
  for (let i = 0; i < xs.length; i += 1) {
    const v = xs[i];
    if (typeof v === "number") {
      acc = acc + v;
    }
  }
  return acc;
}
"#;
    let diags = check_with_opts("/loop_unknown.js", src, certified_opts());
    assert!(
        diags
            .iter()
            .all(|(c, _)| c != "proof-violation" && c != "internal-invariant"),
        "unexpected proof/invariant violation: {diags:?}"
    );
}

#[test]
fn certified_frozen_object_is_covariant_mutable_is_invariant() {
    let ok_src = r#"
/** @typedef {{ readonly kind: "Scalar" | "Object"; readonly name: string }} Node */
/** @returns {Node} */
export function makeNode() {
  return Object.freeze({ kind: "Scalar", name: "String" });
}
"#;
    let ok_diags = check_with_opts("/frozen_ok.js", ok_src, certified_opts());
    assert!(
        !ok_diags
            .iter()
            .any(|(c, _)| c == "certified-variance-violation"),
        "frozen object literal should be covariant: {ok_diags:?}"
    );

    let bad_src = r#"
/** @typedef {{ name: string | number }} Box */
export function mutateBox() {
  const inner = { name: "hello" };
  /** @type {Box} */
  const b = inner;
  return b;
}
"#;
    let bad_diags = check_with_opts("/mutable_bad.js", bad_src, certified_opts());
    assert!(
        bad_diags
            .iter()
            .any(|(c, _)| c == "certified-variance-violation"),
        "mutable aliased object should trigger variance violation: {bad_diags:?}"
    );
}

#[test]
fn node_path_join_and_resolve_reject_invalid_types() {
    let src = r#"
import { join, resolve } from "node:path";
export const bad1 = join(123, 456);
export const bad2 = resolve(true);
export const ok1 = join("a", "b");
"#;
    let diags = check_with_opts("/path_check.js", src, CheckOptions::default());
    let mismatches: Vec<_> = diags.iter().filter(|(c, _)| c == "type-mismatch").collect();
    assert!(
        mismatches.len() >= 2,
        "expected at least 2 type-mismatch errors for path.join/resolve, got {diags:?}"
    );
}

#[test]
fn strict_optional_chain_probe_on_union_omitting_property() {
    let ok_src = r#"
/**
 * @typedef {{ data: { [key: string]: unknown } } | { data: null; errors: string[] }} ExecResult
 */
/** @param {ExecResult} result */
export function probeOk(result) {
  const n = result.errors?.length ?? 0;
  const isUndef = result.errors === undefined;
  return isUndef ? 0 : n;
}
"#;
    let ok_diags = check_with_opts("/union_probe_ok.js", ok_src, strict_opts());
    assert!(
        !ok_diags
            .iter()
            .any(|(c, m)| c == "property-not-found" && m.contains("`errors`")),
        "optional-chained/probed result.errors should not emit property-not-found: {ok_diags:?}"
    );

    let unguarded_src = r#"
/**
 * @typedef {{ data: { [key: string]: unknown } } | { data: null; errors: string[] }} ExecResult
 */
/** @param {ExecResult} result */
export function unguardedErr(result) {
  return result.errors.length;
}
"#;
    let unguarded_diags =
        check_with_opts("/union_probe_unguarded.js", unguarded_src, strict_opts());
    assert!(
        unguarded_diags
            .iter()
            .any(|(c, _)| c == "nullable-access" || c == "property-not-found"),
        "unguarded result.errors.length must still be flagged: {unguarded_diags:?}"
    );

    let typo_src = r#"
/**
 * @typedef {{ data: { [key: string]: unknown } } | { data: null; errors: string[] }} ExecResult
 */
/** @param {ExecResult} result */
export function typoErr(result) {
  return result.errros?.length;
}
"#;
    let typo_diags = check_with_opts("/union_probe_typo.js", typo_src, strict_opts());
    assert!(
        typo_diags
            .iter()
            .any(|(c, m)| c == "property-not-found" && m.contains("`errros`")),
        "typo result.errros?.length must still emit property-not-found: {typo_diags:?}"
    );
}

#[test]
fn negated_and_truthy_boolean_discriminant_narrowing() {
    let src = r#"
/**
 * @template T
 * @typedef {{ ok: true; value: T } | { ok: false; issues: string[] }} Result
 */
/**
 * @param {Result<number>} res
 */
export function unwrapNeg(res) {
  if (!res.ok) {
    return res.issues.length;
  }
  return res.value + 1;
}
/**
 * @param {Result<string>} res
 */
export function unwrapPos(res) {
  if (res.ok) {
    return res.value.trim();
  }
  return res.issues[0] ?? "";
}
"#;
    let diags = check_with_opts("/bool_disc.js", src, strict_opts());
    assert!(
        !diags.iter().any(|(c, _)| c == "property-not-found"),
        "boolean discriminant narrowing failed: {diags:?}"
    );
}

#[test]
fn number_op_unknown_stays_number_not_bigint() {
    let src = r#"
/**
 * @param {number} width
 * @param {unknown} dpr
 * @returns {number}
 */
export function scale(width, dpr) {
  return width / dpr;
}
"#;
    let diags = check_with_opts("/num_unknown.js", src, strict_opts());
    assert!(
        !diags.iter().any(|(_, m)| m.contains("bigint")),
        "number / unknown must never widen to number | bigint: {diags:?}"
    );
}

#[test]
fn map_has_member_key_and_bounded_for_loop_in_strict_null() {
    let src = r#"
/**
 * @param {Map<string, string>} map
 * @param {{ local: string }} exp
 * @returns {string}
 */
export function lookup(map, exp) {
  if (map.has(exp.local)) {
    return map.get(exp.local).trim();
  }
  return "";
}

/**
 * @param {string[]} xs
 */
export function loopSum(xs) {
  let total = 0;
  for (let i = 0; i < xs.length; i += 1) {
    total += xs[i].length;
  }
  return total;
}
"#;
    let diags = check_with_opts("/map_and_loop.js", src, strict_null_opts());
    assert!(
        diags.is_empty(),
        "expected 0 strict-null diagnostics on map.has(exp.local) and bounded loop: {diags:?}"
    );
}

#[test]
fn hover_on_exported_fn_class_method_and_url_static() {
    let src = r#"export function createTaskPlatform() { return 1; }
export class Synth {
  processSample(gate) { return gate; }
}
export function mkUrl(blob) {
  return URL.createObjectURL(blob);
}
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/hover_cov.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let fn_off = src.find("createTaskPlatform").unwrap() as u32;
    let meth_off = src.find("processSample").unwrap() as u32;
    let url_off = src.find("createObjectURL").unwrap() as u32;
    assert!(
        hover(&db, file, fn_off).is_some(),
        "expected hover on exported function declaration"
    );
    assert!(
        hover(&db, file, meth_off).is_some(),
        "expected hover on class method declaration"
    );
    assert!(
        hover(&db, file, url_off).is_some(),
        "expected hover on URL.createObjectURL"
    );
}
