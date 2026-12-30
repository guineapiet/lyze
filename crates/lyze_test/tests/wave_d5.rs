use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d5.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &InferOptions::default())
        .diagnostics
        .into_iter()
        .filter(|d| !matches!(d.code, TypeDiagCode::FloatingPromise))
        .collect()
}

fn check_js_strict(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d5_strict.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict: true,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
        .diagnostics
        .into_iter()
        .filter(|d| !matches!(d.code, TypeDiagCode::FloatingPromise))
        .collect()
}

fn has_code(diags: &[TypeDiagnostic], code: TypeDiagCode) -> bool {
    diags.iter().any(|d| d.code == code)
}

#[test]
fn d5_1_bigint_compound_assign_and_summary_bitwise() {
    let pos = r#"
/**
 * @param {bigint} value
 * @returns {bigint}
 */
export function zigzagEncodeBigInt(value) {
    if (typeof value !== "bigint") {
        throw new TypeError("value must be a bigint");
    }
    return (value << 1n) ^ (value >> 63n);
}

/**
 * @param {bigint} value
 * @returns {bigint}
 */
export function encodeVarintBigInt(value) {
    if (typeof value !== "bigint") {
        throw new TypeError("value must be a bigint");
    }
    let v = value;
    let out = 0n;
    out |= (v & 0x7fn) << 0n;
    v >>= 7n;
    return out | v;
}

const encoded = encodeVarintBigInt(zigzagEncodeBigInt(42n));
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
/**
 * @param {bigint} value
 */
export function needsBigInt(value) {
    if (typeof value !== "bigint") {
        throw new TypeError("value must be a bigint");
    }
    return value + 1n;
}
needsBigInt(42);
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::AlwaysThrows)
            || has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected AlwaysThrows or TypeMismatch, got: {diags:?}"
    );
}

#[test]
fn d5_2_recursive_switch_return_seeding() {
    let pos = r#"
export function decodeTlv(buf, offset) {
    const tag = buf[offset];
    const valueEnd = offset + 4;
    switch (tag) {
        case 1:
            return { entry: tag, bytesRead: valueEnd - offset };
        case 2:
            return decodeTlv(buf, valueEnd);
        default:
            return { entry: 0, bytesRead: valueEnd - offset };
    }
}
const { entry, bytesRead } = decodeTlv([1, 2, 3, 4], 0);
const next = bytesRead + 1;
"#;
    let diags = check_js_strict(pos);
    assert!(
        !has_code(&diags, TypeDiagCode::TypeMismatch),
        "unexpected TypeMismatch: {diags:?}"
    );

    let neg = r#"
export function decodeTlv(buf, offset) {
    const tag = buf[offset];
    const valueEnd = offset + 4;
    switch (tag) {
        case 1:
            return { entry: tag, bytesRead: valueEnd - offset };
        default:
            return decodeTlv(buf, valueEnd);
    }
}
const { bytesRead } = decodeTlv([1, 2, 3, 4], 0);
bytesRead.toUpperCase();
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound on bytesRead.toUpperCase(), got: {diags:?}"
    );
}

#[test]
fn d5_3_literal_union_preservation_and_contextual_reassignment() {
    let pos_union = r#"
/** @typedef {"closed" | "open" | "half-open"} CircuitState */
class CircuitBreaker {
    constructor() {
        /** @type {CircuitState} */
        this._state = "closed";
    }
    /** @param {CircuitState} next */
    setState(next) {
        this._state = next;
    }
    /** @returns {CircuitState} */
    getState() {
        return this._state;
    }
}
const cb = new CircuitBreaker();
cb.setState("open");
"#;
    let diags = check_js_strict(pos_union);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg_union = r#"
/** @typedef {"closed" | "open" | "half-open"} CircuitState */
class CircuitBreaker {
    constructor() {
        /** @type {CircuitState} */
        this._state = "closed";
    }
    /** @param {CircuitState} next */
    setState(next) {
        this._state = next;
    }
}
const cb = new CircuitBreaker();
cb.setState("invalid");
"#;
    let diags = check_js_strict(neg_union);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for invalid state, got: {diags:?}"
    );

    let pos_rebind = r#"
/** @typedef {{ kind: "num", value: number } | { kind: "binary", op: string, left: Expr, right: Expr }} Expr */
/** @returns {Expr} */
function parse() {
    /** @type {Expr} */
    let left = { kind: "num", value: 1 };
    left = { kind: "binary", op: "+", left, right: { kind: "num", value: 2 } };
    return left;
}
parse();
"#;
    let diags = check_js_strict(pos_rebind);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let pos_tuple_push = r#"
/** @type {Array<[string, string]>} */
const updates = [];
updates.push(["A1", ""]);
"#;
    let diags = check_js_strict(pos_tuple_push);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let pos_map_ctx = r#"
/** @typedef {{ status: "ok" | "err", value: number }} TaskResult */
/**
 * @param {number[]} items
 * @returns {TaskResult[]}
 */
function runAll(items) {
    return items.map((x) => ({ status: "ok", value: x }));
}
runAll([1, 2, 3]);
"#;
    let diags = check_js_strict(pos_map_ctx);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d5_4_summary_unknown_property_fallback() {
    let pos = r#"
/** @param {string} raw */
function parseFrontmatter(raw) {
    const idx = raw.indexOf("---");
    const body = idx >= 0 ? raw.slice(idx + 3) : raw;
    return { data: {}, body };
}
/** @param {string} raw */
function build(raw) {
    const { body } = parseFrontmatter(raw);
    return body.trim();
}
build("---hello");
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
/** @param {string} raw */
function parseFrontmatter(raw) {
    const idx = raw.indexOf("---");
    const body = idx >= 0 ? raw.slice(idx + 3) : raw;
    return { data: {}, body };
}
/** @param {string} raw */
function build(raw) {
    const { body } = parseFrontmatter(raw);
    return body.nonExistentMethod();
}
build("---hello");
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got: {diags:?}"
    );
}

#[test]
fn d5_5_trailing_optional_params_and_arrow_return_in_strict() {
    let pos_opt = r#"
function errorBoundary(onError) {
    if (typeof onError === "function") {
        onError("boom");
    }
}
errorBoundary();
errorBoundary((msg) => msg);
"#;
    let diags = check_js_strict(pos_opt);
    assert!(
        !has_code(&diags, TypeDiagCode::WrongArity),
        "unexpected WrongArity: {diags:?}"
    );

    let neg_req = r#"
function add(a, b) {
    return a + b;
}
add(1);
"#;
    let diags = check_js_strict(neg_req);
    assert!(
        has_code(&diags, TypeDiagCode::WrongArity),
        "expected WrongArity for missing required param, got: {diags:?}"
    );

    let pos_arrow = r#"
/**
 * @param {number} attempt
 * @param {(() => number) | undefined} rng
 */
function computeBackoffDelay(attempt, rng) {
    const f = rng ?? (() => 0.5);
    return attempt * f();
}
computeBackoffDelay(2, () => 0.0);
"#;
    let diags = check_js_strict(pos_arrow);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg_arrow = r#"
/**
 * @param {() => number} rng
 */
function run(rng) {
    return rng() + 1;
}
run(() => "bad");
"#;
    let diags = check_js_strict(neg_arrow);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for () => \"bad\", got: {diags:?}"
    );
}

#[test]
fn d5_6a_misused_promise_in_condition() {
    let pos = r#"
async function ready() {
    return true;
}
async function main() {
    if (await ready()) {
        return 1;
    }
    return 0;
}
main();
"#;
    let diags = check_js(pos);
    assert!(
        !has_code(&diags, TypeDiagCode::MisusedPromise),
        "unexpected MisusedPromise when awaited: {diags:?}"
    );

    let neg_if = r#"
async function ready() {
    return true;
}
function main() {
    if (ready()) {
        return 1;
    }
    return 0;
}
main();
"#;
    let diags = check_js(neg_if);
    assert!(
        has_code(&diags, TypeDiagCode::MisusedPromise),
        "expected MisusedPromise in if condition, got: {diags:?}"
    );

    let neg_cond = r#"
async function ready() {
    return true;
}
const x = ready() ? 1 : 0;
"#;
    let diags = check_js(neg_cond);
    assert!(
        has_code(&diags, TypeDiagCode::MisusedPromise),
        "expected MisusedPromise in ternary condition, got: {diags:?}"
    );
}

#[test]
fn d5_6b_math_sqrt_negative_nan() {
    let pos = r#"
const a = Math.sqrt(4);
const b = Math.sqrt(0);
const c = Math.acos(0.5);
"#;
    let diags = check_js(pos);
    assert!(
        !has_code(&diags, TypeDiagCode::NanArithmetic),
        "unexpected NanArithmetic: {diags:?}"
    );

    let neg_sqrt = r#"
const a = Math.sqrt(-1);
"#;
    let diags = check_js(neg_sqrt);
    assert!(
        has_code(&diags, TypeDiagCode::NanArithmetic),
        "expected NanArithmetic on Math.sqrt(-1), got: {diags:?}"
    );

    let neg_acos = r#"
const a = Math.acos(2);
"#;
    let diags = check_js(neg_acos);
    assert!(
        has_code(&diags, TypeDiagCode::NanArithmetic),
        "expected NanArithmetic on Math.acos(2), got: {diags:?}"
    );
}

#[test]
fn d5_6c_generator_yield_checking() {
    let pos = r#"
/** @returns {Generator<number>} */
function* nums() {
    yield 1;
    yield 2;
}
for (const n of nums()) {
    const doubled = n * 2;
}

/** @returns {AsyncGenerator<number>} */
async function* asyncNums() {
    yield 1;
    yield 2;
}
async function consume() {
    for await (const n of asyncNums()) {
        const doubled = n * 2;
    }
}
consume();
"#;
    let diags = check_js(pos);
    assert!(
        !has_code(&diags, TypeDiagCode::TypeMismatch),
        "unexpected TypeMismatch: {diags:?}"
    );

    let neg = r#"
/** @returns {AsyncGenerator<number>} */
async function* bad() {
    yield "nope";
}
bad();
"#;
    let diags = check_js(neg);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch on async generator yield, got: {diags:?}"
    );
}

#[test]
fn d5_6d_json_parse_constant_literal() {
    let pos = r#"
const ok = JSON.parse('{"a": 1, "b": true}');
"#;
    let diags = check_js(pos);
    assert!(
        !has_code(&diags, TypeDiagCode::AlwaysThrows) && !has_code(&diags, TypeDiagCode::MayThrow),
        "expected no throw diag for valid JSON literal, got: {diags:?}"
    );

    let neg = r#"
const bad = JSON.parse('{invalid json');
"#;
    let diags = check_js(neg);
    assert!(
        has_code(&diags, TypeDiagCode::AlwaysThrows),
        "expected AlwaysThrows for invalid JSON literal, got: {diags:?}"
    );

    let pos_caught = r#"
try {
    JSON.parse('{invalid json');
} catch (_e) {
}
"#;
    let diags = check_js(pos_caught);
    assert!(
        !has_code(&diags, TypeDiagCode::AlwaysThrows),
        "expected AlwaysThrows suppressed inside try/catch, got: {diags:?}"
    );
}

#[test]
fn d5_7_json_parse_stringify_no_duplicate_diagnostic() {
    let src = r#"
function cloneState(initialCurves) {
    return JSON.parse(JSON.stringify(initialCurves));
}
cloneState({ a: 1 });
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/clone_state.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let opts = lyze_check::CheckOptions {
        verify_invariants: true,
        ..lyze_check::CheckOptions::default()
    };
    let checked = lyze_check::check_file_with_options(&db, file, opts);
    let may_throw_diags: Vec<_> = checked.iter().filter(|d| d.code == "may-throw").collect();
    let mut spans = std::collections::HashSet::new();
    for d in &may_throw_diags {
        assert!(
            spans.insert((d.span.start, d.span.end, d.message.clone())),
            "duplicate diagnostic detected: {d:?}"
        );
    }
}

#[test]
fn d5_8_closure_optional_param_and_annotated_field_preserved() {
    let pos = r##"
/** @typedef {"#REF!" | "#CYCLE!"} FormulaErrorCode */
export class FormulaError {
    /** @type {FormulaErrorCode} */
    code;
    /**
     * @param {FormulaErrorCode} code
     * @param {string=} message
     */
    constructor(code, message = code) {
        this.code = code;
        this.message = message;
    }
}
/** @returns {{ kind: "error", code: FormulaErrorCode }} */
function makeErr() {
    const err = new FormulaError("#REF!");
    return { kind: "error", code: err.code };
}
makeErr();
"##;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r##"
/** @typedef {"#REF!" | "#CYCLE!"} FormulaErrorCode */
export class FormulaError {
    /** @type {FormulaErrorCode} */
    code;
    /**
     * @param {FormulaErrorCode} code
     * @param {string=} message
     */
    constructor(code, message = code) {
        this.code = code;
        this.message = message;
    }
}
new FormulaError("#REF!", 123);
"##;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for numeric message, got: {diags:?}"
    );
}
