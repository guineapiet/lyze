use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_js(src: &str, strict: bool) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/slice2/test.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict,
            ..Default::default()
        },
    )
}

#[test]
fn k3_bigint_date_now_does_not_trigger_may_throw() {
    let src = r#"
export function stamp() {
  return BigInt(Date.now()) * 1000n;
}
export const s = stamp();
"#;
    let diags = check_js(src, false);
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "may-throw" || d.code == "always-throws"),
        "expected no throw diagnostics for BigInt(Date.now()) * 1000n, got: {diags:?}"
    );
}

#[test]
fn k3_static_method_summary_and_negative_throw() {
    let src = r#"
class BitSet {
  /** @param {number} b */
  static bitForByte(b) {
    if (b < 0 || b > 255) throw new RangeError("byte out of range");
    return 1 << b;
  }
  /** @param {number} lo @param {number} hi */
  static fromRange(lo, hi) {
    if (lo < 0 || hi > 255) throw new RangeError("range out of bounds");
    return lo + hi;
  }
}
export const ok = BitSet.fromRange(48, 57);
export const bad = BitSet.bitForByte(-5);
"#;
    let diags = check_js(src, false);
    assert!(
        diags.iter().any(|d| d.code == "always-throws"),
        "expected always-throws on BitSet.bitForByte(-5), got: {diags:?}"
    );
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "may-throw" && d.message.contains("range out of bounds")),
        "expected no may-throw on valid BitSet.fromRange(48, 57), got: {diags:?}"
    );
}

#[test]
fn k3_single_deduplicated_may_throw_channel() {
    let src = r#"
class ParseError extends Error {}
/** @param {string} raw */
function parse(raw) {
  if (!raw) throw new ParseError("empty");
  return raw;
}
export function run(x) {
  return parse(x);
}
"#;
    let diags = check_js(src, false);
    let may_throws: Vec<_> = diags.iter().filter(|d| d.code == "may-throw").collect();
    assert!(
        may_throws.len() <= 1,
        "expected at most 1 may-throw diagnostic at a single call site, got: {may_throws:?}"
    );
}

#[test]
fn k4_field_precise_this_writes_preserve_narrowing() {
    let src = r#"
class Renderer {
  constructor() {
    /** @type {{ draw: () => void } | null} */
    this.gl = null;
    this.count = 0;
  }
  /** @param {{ draw: () => void }} gl */
  _initGeometry(gl) {
    this.count = 1;
    gl.draw();
  }
  /** @param {{ draw: () => void }} gl */
  _initUniformBuffer(gl) {
    gl.draw();
  }
  render() {
    if (!this.gl) return;
    this._initGeometry(this.gl);
    this._initUniformBuffer(this.gl);
  }
}
export const r = new Renderer();
"#;
    let diags = check_js(src, true);
    assert!(
        !diags.iter().any(|d| d.code == "nullable-access"),
        "expected this.gl to stay narrowed across helper that only writes this.count, got: {diags:?}"
    );
}

#[test]
fn k4_private_field_narrowing_survives_external_calls() {
    let src = r#"
function externalSideEffect() {}
class AudioApp {
  /** @type {{ state: string } | null} */
  #ctx = null;
  init() {
    if (!this.#ctx) {
      this.#ctx = { state: "suspended" };
      externalSideEffect();
    }
    if (this.#ctx.state === "suspended") {
      return true;
    }
    return false;
  }
}
export const a = new AudioApp();
"#;
    let diags = check_js(src, true);
    assert!(
        !diags.iter().any(|d| d.code == "nullable-access"),
        "expected this.#ctx to stay narrowed across external call, got: {diags:?}"
    );
}

#[test]
fn k5_recursive_union_typedef_and_as_const() {
    let src = r#"
/**
 * @typedef {string | number | { kind: "list", items: ReadonlyArray<ValueNode> }} ValueNode
 */
/** @param {ValueNode} node */
export function inspect(node) {
  return node;
}
export const cfg = /** @type {const} */ ({ mode: "float", version: 2 });
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/slice2/ast.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let diags = check_file(&db, file);
    assert!(
        diags.is_empty(),
        "expected 0 diagnostics for recursive union typedef and @type const, got: {diags:?}"
    );
}

#[test]
fn k5_cross_file_typedef_import_via_type_exports() {
    let mut db = RootDatabase::new();
    db.set_file(
        PathBuf::from("/slice2m/types.js"),
        FileKind::Js,
        Arc::from("/**\n * @typedef {{ id: number, name: string }} TaskRecord\n */\nexport {};\n"),
        Durability::LOW,
    );
    let consumer = db.set_file(
        PathBuf::from("/slice2m/app.js"),
        FileKind::Js,
        Arc::from(
            "/** @param {import('./types.js').TaskRecord} t */\n\
             export function label(t) { return t.name; }\n\
             export const bad = label({ id: 'wrong', name: 'x' });\n",
        ),
        Durability::LOW,
    );
    let diags = check_file(&db, consumer);
    assert!(
        diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch from imported JS @typedef, got: {diags:?}"
    );
}

#[test]
fn k6_stdlib_new_and_argument_seeded_iife() {
    let src = r#"
export const badWeakRef = new WeakRef("not-an-object");
export const badReg = new FinalizationRegistry(123);
export const badProxy = new Proxy("not-an-object", {});
export const iife = (function(g) { return g.length; })("hello");
"#;
    let diags = check_js(src, false);
    let mismatches = diags.iter().filter(|d| d.code == "type-mismatch").count();
    assert!(
        mismatches >= 2,
        "expected type-mismatch on invalid WeakRef/FinalizationRegistry/Proxy args, got: {diags:?}"
    );
}

#[test]
fn k6_overloaded_zero_arg_wrong_arity() {
    let mut db = RootDatabase::new();
    db.set_virtual_file(
        PathBuf::from("/ov/node_modules/fake-ov/package.json"),
        Arc::from(r#"{"name":"fake-ov","types":"./index.d.ts"}"#),
    );
    db.set_file(
        PathBuf::from("/ov/node_modules/fake-ov/index.d.ts"),
        FileKind::Dts,
        Arc::from(
            "export function handle(name: string): number;\n\
             export function handle(name: string, opts: { flag: boolean }): string;\n",
        ),
        Durability::HIGH,
    );
    let app = db.set_file(
        PathBuf::from("/ov/app.js"),
        FileKind::Js,
        Arc::from("import { handle } from 'fake-ov';\nexport const x = handle();\n"),
        Durability::LOW,
    );
    let diags = check_file(&db, app);
    assert!(
        diags.iter().any(|d| d.code == "wrong-arity"),
        "expected wrong-arity on 0-arg overloaded call, got: {diags:?}"
    );
}

#[test]
fn k5_recursive_union_typedef_contextual_accepts_valid_and_rejects_invalid() {
    let src = r#"
/**
 * @typedef {{ kind: "num", value: number } | { kind: "binary", op: string, left: Expr, right: Expr }} Expr
 */
/** @type {Expr} */
let okExpr = { kind: "num", value: 1 };
okExpr = { kind: "binary", op: "+", left: okExpr, right: { kind: "num", value: 2 } };
export const valid = okExpr;

/** @type {Expr} */
let badExpr = { kind: "num", value: 1 };
badExpr = { kind: "binary", op: "+", left: badExpr, right: { kind: "INVALID", value: 2 } };
export const invalid = badExpr;
"#;
    let diags = check_js(src, false);
    assert!(
        diags
            .iter()
            .any(|d| d.code == "type-mismatch" && d.message.contains("INVALID")),
        "expected type-mismatch rejecting invalid nested recursive union tag, got: {diags:?}"
    );
    let ok_only = r#"
/**
 * @typedef {{ kind: "num", value: number } | { kind: "binary", op: string, left: Expr, right: Expr }} Expr
 */
/** @type {Expr} */
let okExpr = { kind: "num", value: 1 };
okExpr = { kind: "binary", op: "+", left: okExpr, right: { kind: "num", value: 2 } };
export const valid = okExpr;
"#;
    let ok_diags = check_js(ok_only, false);
    assert!(
        ok_diags.is_empty(),
        "expected 0 diagnostics on valid recursive union reassignment, got: {ok_diags:?}"
    );
}
