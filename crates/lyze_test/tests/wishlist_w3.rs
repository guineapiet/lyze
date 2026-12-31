use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, Diagnostic, Severity, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_files(files: &[(&str, &str)], _name: &str) -> Vec<(String, Diagnostic)> {
    let mut db = RootDatabase::new();
    let mut handles = Vec::new();
    for (rel, content) in files {
        let abs = PathBuf::from(format!("/project/{rel}"));
        let kind = if rel.ends_with(".html") {
            FileKind::Html
        } else {
            FileKind::Js
        };
        let f = db.set_file(abs, kind, Arc::<str>::from(*content), Durability::LOW);
        handles.push(((*rel).to_string(), f));
    }
    let opts = CheckOptions::default();
    let mut all = Vec::new();
    for (rel, f) in handles {
        for d in check_file_with_options(&db, f, opts) {
            all.push((rel.clone(), d));
        }
    }
    all
}

#[test]
fn w3_const_folding_param_cmp_bigint_and_cross_file_summaries() {
    let diags = check_files(
        &[
            (
                "bitset.js",
                r#"
export const MAX_ASCII = 255;

export function bitForByte(byte) {
  if (!Number.isInteger(byte) || byte < 0 || byte > MAX_ASCII) {
    throw new RangeError("byte must be an integer in 0..255");
  }
  return 1n << BigInt(byte);
}

export function rangeBits(lo, hi) {
  if (!Number.isInteger(lo) || !Number.isInteger(hi)) {
    throw new TypeError("range bounds must be integers");
  }
  if (lo < 0 || hi > MAX_ASCII || lo > hi) {
    throw new RangeError("invalid ASCII range");
  }
  const width = BigInt(hi - lo + 1);
  return ((1n << width) - 1n) << BigInt(lo);
}

export function popcountBigInt(value) {
  if (typeof value !== "bigint" || value < 0n) {
    throw new TypeError("popcountBigInt expects a non-negative BigInt");
  }
  return 0;
}

export class CharSet {
  constructor(bits) {
    this.bits = bits;
  }
  union(other) {
    if (!(other instanceof CharSet)) {
      throw new TypeError("other must be a CharSet");
    }
    return new CharSet(this.bits | other.bits);
  }
  static fromRange(lo, hi) {
    if (!Number.isInteger(lo) || !Number.isInteger(hi) || lo < 0 || hi > MAX_ASCII || lo > hi) {
      throw new RangeError("bad range");
    }
    const asciiHi = Math.min(hi, MAX_ASCII);
    return new CharSet(rangeBits(lo, asciiHi));
  }
}
"#,
            ),
            (
                "errors.js",
                r#"
export class RegExpSyntaxError extends SyntaxError {
  constructor(message, pattern, position) {
    if (typeof message !== "string") {
      throw new TypeError("message must be a string");
    }
    if (typeof pattern !== "string") {
      throw new TypeError("pattern must be a string");
    }
    if (!Number.isInteger(position) || position < 0) {
      throw new RangeError("position must be a non-negative integer");
    }
    super(message);
    this.pattern = pattern;
    this.position = position;
  }
}
"#,
            ),
            (
                "ok.js",
                r#"
import { bitForByte, rangeBits, popcountBigInt, CharSet } from "./bitset.js";
import { RegExpSyntaxError } from "./errors.js";

export const b = bitForByte(65);
export const r = rangeBits(48, 57);
export const p = popcountBigInt(5n);
export const cs = CharSet.fromRange(48, 57).union(CharSet.fromRange(65, 90));
export const err = new RegExpSyntaxError("msg", "pat", 0);
"#,
            ),
            (
                "bad.js",
                r#"
import { bitForByte, rangeBits, popcountBigInt, CharSet } from "./bitset.js";
import { RegExpSyntaxError } from "./errors.js";

export const b1 = bitForByte(-5);
export const b2 = bitForByte(300);
export const r1 = rangeBits(100, 10);
export const p1 = popcountBigInt("not a bigint");
export const p2 = popcountBigInt(-1n);
export const c1 = CharSet.fromRange(48, 57).union(123);
export const e1 = new RegExpSyntaxError("msg", "pat", -10);
"#,
            ),
        ],
        "bitset_cross_file",
    );

    let ok_diags: Vec<_> = diags.iter().filter(|(f, _)| f == "ok.js").collect();
    assert!(
        ok_diags.is_empty(),
        "expected 0 diagnostics in ok.js, got: {ok_diags:?}"
    );

    let bad_always: Vec<_> = diags
        .iter()
        .filter(|(f, d)| f == "bad.js" && d.code == "always-throws")
        .collect();
    assert!(
        bad_always.len() >= 7,
        "expected at least 7 always-throws in bad.js (got {}): {diags:?}",
        bad_always.len()
    );
}

#[test]
fn w3_instanceof_and_string_set_cross_file_guards() {
    let diags = check_files(
        &[
            (
                "errors.js",
                r#"
const VFS_CODES = new Set(["ENOENT", "EEXIST", "EINVAL"]);

export class VfsError extends Error {
  constructor(code, message) {
    if (!VFS_CODES.has(code)) {
      throw new RangeError("Unknown VfsError code");
    }
    super(message);
    this.code = code;
  }
}

export function assertUint8Array(value, name) {
  if (!(value instanceof Uint8Array)) {
    throw new TypeError(`${name} must be a Uint8Array`);
  }
  return value;
}
"#,
            ),
            (
                "ok.js",
                r#"
import { VfsError, assertUint8Array } from "./errors.js";

export const e = new VfsError("ENOENT", "missing");
export const bytes = assertUint8Array(new Uint8Array(4), "data");
"#,
            ),
            (
                "bad.js",
                r#"
import { VfsError, assertUint8Array } from "./errors.js";

export const e = new VfsError("BOGUS", "invalid code");
export const bytes = assertUint8Array("not-bytes", "x");
"#,
            ),
        ],
        "vfs_guards",
    );

    let ok_diags: Vec<_> = diags.iter().filter(|(f, _)| f == "ok.js").collect();
    assert!(
        ok_diags.is_empty(),
        "expected 0 diagnostics in ok.js, got: {ok_diags:?}"
    );

    let bad_always: Vec<_> = diags
        .iter()
        .filter(|(f, d)| f == "bad.js" && d.code == "always-throws")
        .collect();
    assert_eq!(
        bad_always.len(),
        2,
        "expected 2 always-throws in bad.js, got: {diags:?}"
    );
}

#[test]
fn w3_union_tofixed_and_std140_layout_clean() {
    let diags = check_files(
        &[
            (
                "types.js",
                r#"
/** @typedef {'float' | 'vec2' | 'vec3' | 'vec4' | 'sampler2D'} PortType */

/**
 * @param {PortType} type
 * @returns {number}
 */
export function std140Alignment(type) {
  switch (type) {
    case 'float':
      return 4;
    case 'vec2':
      return 8;
    case 'vec3':
    case 'vec4':
      return 16;
    case 'sampler2D':
      throw new TypeError('sampler2D cannot be placed inside a std140 uniform block');
    default:
      throw new TypeError(`Unknown GLSL type: ${type}`);
  }
}

/**
 * @param {PortType} type
 * @returns {number}
 */
export function std140Size(type) {
  switch (type) {
    case 'float':
      return 4;
    case 'vec2':
      return 8;
    case 'vec3':
      return 12;
    case 'vec4':
      return 16;
    case 'sampler2D':
      throw new TypeError('sampler2D cannot be placed inside a std140 uniform block');
    default:
      throw new TypeError(`Unknown GLSL type: ${type}`);
  }
}
"#,
            ),
            (
                "packer.js",
                r#"
import { std140Alignment, std140Size } from "./types.js";

/**
 * @typedef {Object} UniformField
 * @property {string} name
 * @property {'float' | 'vec2' | 'vec3' | 'vec4'} type
 */

/**
 * @param {UniformField[]} fields
 */
export function computeStd140Layout(fields) {
  let cursor = 0;
  for (const field of fields) {
    cursor += std140Alignment(field.type) + std140Size(field.type);
  }
  return cursor;
}
"#,
            ),
            (
                "use.js",
                r#"
import { computeStd140Layout } from "./packer.js";

export const total = computeStd140Layout([
  { name: "u_time", type: "float" },
  { name: "u_res", type: "vec2" },
]);

/**
 * @param {number} value
 * @param {string} [colType]
 */
export function fmt(value, colType = "mixed") {
  return value.toFixed(colType === "number" ? 2 : 3);
}

export const callFmt = () => fmt(1.5, "number");
"#,
            ),
        ],
        "std140_tofixed",
    );

    let warnings: Vec<_> = diags
        .iter()
        .filter(|(_, d)| d.code == "may-throw")
        .collect();
    assert!(
        warnings.is_empty(),
        "expected 0 may-throw warnings, got: {warnings:?}"
    );
}

#[test]
fn w3_abstract_and_override_contracts_intra_and_cross_file() {
    let diags = check_files(
        &[
            (
                "orm.js",
                r#"
/**
 * @abstract
 */
export class Migration {
  /**
   * @param {object} db
   * @returns {void}
   */
  up(db) {
    throw new Error("must implement up");
  }

  /**
   * @param {object} db
   * @returns {void}
   */
  down(db) {
    throw new Error("must implement down");
  }
}

export class GoodMigration extends Migration {
  /** @override */
  up(db) {
    void db;
  }
  /** @override */
  down(db) {
    void db;
  }
}
"#,
            ),
            (
                "sub.js",
                r#"
import { Migration } from "./orm.js";

export class BadMigration extends Migration {
  /** @override */
  up() {
    return 42;
  }
}

export class ExtraOverride extends Migration {
  /** @override */
  up(db) {
    void db;
  }
  /** @override */
  down(db) {
    void db;
  }
  /** @override */
  nope() {}
}

export class ValidSub extends Migration {
  /** @override */
  up(db) {
    void db;
  }
  /** @override */
  down(db) {
    void db;
  }
}
"#,
            ),
        ],
        "abstract_override",
    );

    let good_errors: Vec<_> = diags
        .iter()
        .filter(|(f, d)| f == "orm.js" && d.severity == Severity::Error)
        .collect();
    assert!(
        good_errors.is_empty(),
        "expected 0 errors in orm.js, got: {good_errors:?}"
    );

    let missing_down = diags
        .iter()
        .any(|(f, d)| f == "sub.js" && d.code == "type-mismatch" && d.message.contains("down"));
    assert!(
        missing_down,
        "expected missing abstract method `down` error in sub.js, got: {diags:?}"
    );

    let bad_ret = diags
        .iter()
        .any(|(f, d)| f == "sub.js" && d.code == "type-mismatch" && d.message.contains("void"));
    assert!(
        bad_ret,
        "expected void return mismatch on `@override up()` in sub.js, got: {diags:?}"
    );

    let bad_override = diags.iter().any(|(f, d)| {
        f == "sub.js" && d.code == "property-not-found" && d.message.contains("nope")
    });
    assert!(
        bad_override,
        "expected property-not-found for `@override nope()` in sub.js, got: {diags:?}"
    );
}

#[test]
fn w4_reg_cross_file_generic_schema_assert_and_nested_export() {
    let diags = check_files(
        &[
            (
                "types.js",
                r#"
/**
 * @typedef {object} UserRecord
 * @property {string} id
 * @property {string} email
 */
export {};
"#,
            ),
            (
                "schema.js",
                r#"
/**
 * @template T
 */
export class Schema {
  /** @param {string} name */
  constructor(name) {
    this.name = name;
  }
  /**
   * @param {unknown} value
   * @returns {asserts value is T}
   */
  assert(value) {
    if (!value) throw new Error("invalid");
  }
}

/**
 * @template T
 * @param {Record<string, Schema<any>>} shape
 * @returns {Schema<T>}
 */
export function object(shape) {
  void shape;
  return new Schema("object");
}

/** @returns {Schema<string>} */
export function string() {
  return new Schema("string");
}
"#,
            ),
            (
                "service.js",
                r#"
import { object, string } from "./schema.js";

export const beforeStr = string();

/** @type {import("./schema.js").Schema<import("./types.js").UserRecord>} */
export const userRecordSchema = object({
  id: string(),
  email: string(),
});

export const afterStr = string();
export const bundle = { userSchema: userRecordSchema };
"#,
            ),
            (
                "test.js",
                r#"
import { userRecordSchema, bundle, beforeStr, afterStr } from "./service.js";
void beforeStr;
void afterStr;

/** @param {unknown} raw */
export function checkDirect(raw) {
  userRecordSchema.assert(raw);
  /** @type {string} */
  const email = raw.email;
  return email;
}

/** @param {unknown} raw */
export function checkNested(raw) {
  bundle.userSchema.assert(raw);
  /** @type {string} */
  const email = raw.email;
  return email;
}
"#,
            ),
        ],
        "w4_reg_schema_assert",
    );
    let errors: Vec<_> = diags
        .iter()
        .filter(|(_, d)| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "expected 0 errors for cross-file Schema<UserRecord>.assert, got: {errors:?}"
    );
}

#[test]
fn w4_reg_generic_async_summary_no_t0_leak() {
    let diags = check_files(
        &[
            (
                "types.js",
                r#"
/**
 * @typedef {object} UserRecord
 * @property {string} id
 * @property {string} email
 */
export {};
"#,
            ),
            (
                "rpc.js",
                r#"
export class RpcClient {
  /**
   * @template R
   * @param {string} method
   * @param {unknown} payload
   * @returns {Promise<R>}
   * @throws {Error}
   */
  async call(method, payload) {
    void method;
    void payload;
    const res = /** @type {unknown} */ ({});
    return /** @type {R} */ (res);
  }
}
"#,
            ),
            (
                "test.js",
                r#"
import { RpcClient } from "./rpc.js";

export async function run() {
  const client = new RpcClient();
  /** @type {import("./types.js").UserRecord} */
  const user = await client.call("users.create", { email: "a@b.com" });
  const unannotated = await client.call("users.get", { id: "1" });
  void unannotated;
  return user.email;
}
"#,
            ),
        ],
        "w4_reg_async_summary",
    );
    let errors: Vec<_> = diags
        .iter()
        .filter(|(_, d)| d.severity == Severity::Error)
        .collect();
    assert!(
        errors.is_empty(),
        "expected 0 errors for generic async call, got: {errors:?}"
    );
}

#[test]
fn w4_reg_deep_typedef_ast_preserves_concrete_types() {
    let diags = check_files(
        &[
            (
                "ast.js",
                r#"
/**
 * @typedef {object} IntValueNode
 * @property {"IntValue"} kind
 * @property {string} value
 */
/**
 * @typedef {object} StringValueNode
 * @property {"StringValue"} kind
 * @property {string} value
 */
/**
 * @typedef {IntValueNode | StringValueNode} ValueNode
 */
/**
 * @typedef {object} VariableDefinitionNode
 * @property {"VariableDefinition"} kind
 * @property {ValueNode | null} defaultValue
 */
/**
 * @typedef {object} OperationDefinitionNode
 * @property {"OperationDefinition"} kind
 * @property {ReadonlyArray<VariableDefinitionNode>} variableDefinitions
 */
/**
 * @typedef {object} DocumentNode
 * @property {"Document"} kind
 * @property {ReadonlyArray<OperationDefinitionNode>} definitions
 */
export {};
"#,
            ),
            (
                "parser.js",
                r#"
/**
 * @param {string} src
 * @returns {import("./ast.js").DocumentNode}
 */
export function parse(src) {
  void src;
  return /** @type {import("./ast.js").DocumentNode} */ ({
    kind: "Document",
    definitions: [
      {
        kind: "OperationDefinition",
        variableDefinitions: [
          {
            kind: "VariableDefinition",
            defaultValue: { kind: "IntValue", value: "5" },
          },
        ],
      },
    ],
  });
}

/**
 * @param {import("./ast.js").ValueNode} node
 * @returns {string}
 */
export function printValueNode(node) {
  return node.value;
}
"#,
            ),
            (
                "test.js",
                r#"
import { parse, printValueNode } from "./parser.js";

const doc = parse("query {}");
const op = doc.definitions[0];
printValueNode(op.variableDefinitions[0].defaultValue);
"#,
            ),
        ],
        "w4_reg_deep_ast",
    );
    let errors: Vec<_> = diags
        .iter()
        .filter(|(f, d)| {
            f == "test.js" && d.severity == Severity::Error && d.code == "type-mismatch"
        })
        .collect();
    assert_eq!(
        errors.len(),
        1,
        "expected type-mismatch passing ValueNode | null to ValueNode, got: {diags:?}"
    );
}
