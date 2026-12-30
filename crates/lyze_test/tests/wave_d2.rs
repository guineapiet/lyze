use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d2.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &InferOptions::default())
        .diagnostics
        .into_iter()
        .filter(|d| {
            !matches!(
                d.code,
                TypeDiagCode::FloatingPromise | TypeDiagCode::MayThrow
            )
        })
        .collect()
}

fn check_js_strict(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d2_strict.js"),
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
fn d2_1_bigint_bitwise_positive() {
    let src = r#"
/**
 * @param {bigint} a
 * @param {bigint} b
 * @returns {bigint}
 */
function bits(a, b) {
    const x = ~a;
    const y = a & b;
    const z = a | b;
    const w = a ^ b;
    const s1 = a << 2n;
    const s2 = a >> 1n;
    return x ^ y ^ z ^ w ^ s1 ^ s2;
}
bits(5n, 3n);
"#;
    let diags = check_js(src);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");
}

#[test]
fn d2_1_bigint_bitwise_singleton_and_type_error() {
    let pos = r#"
/** @returns {bigint} */
function fold() {
    return (0b1010n & 0b1100n) | (1n << 3n);
}
const c = ~0n;
const ok = c === -1n;
const d = (8n >> 1n) === 4n;
fold();
"#;
    let pos_diags = check_js(pos);
    assert!(
        pos_diags.is_empty(),
        "expected 0 diagnostics for bigint literal folding, got: {pos_diags:?}"
    );

    let ushr = "const x = 1n >>> 1n;";
    let ushr_diags = check_js(ushr);
    assert!(
        has_code(&ushr_diags, TypeDiagCode::AlwaysThrows),
        "expected AlwaysThrows for bigint >>>, got: {ushr_diags:?}"
    );

    let mixed = "const x = 1n & 2;";
    let mixed_diags = check_js(mixed);
    assert!(
        has_code(&mixed_diags, TypeDiagCode::AlwaysThrows),
        "expected AlwaysThrows for mixed bigint & number, got: {mixed_diags:?}"
    );

    let mixed_sub = "const x = 1n - 2;";
    let mixed_sub_diags = check_js(mixed_sub);
    assert!(
        has_code(&mixed_sub_diags, TypeDiagCode::AlwaysThrows),
        "expected AlwaysThrows for mixed bigint - number, got: {mixed_sub_diags:?}"
    );
}

#[test]
fn d2_2_async_return_unwraps_promise() {
    let pos = r#"
/**
 * @param {string} url
 * @returns {Promise<Response>}
 */
function retry(url) {
    return fetch(url);
}

/**
 * @param {string} url
 * @returns {Promise<Response>}
 */
async function load(url) {
    return retry(url);
}

/**
 * @param {string} url
 * @returns {Promise<Response>}
 */
const loadArrow = async (url) => retry(url);

load("https://example.com");
loadArrow("https://example.com");
"#;
    let pos_diags = check_js(pos)
        .into_iter()
        .filter(|d| d.code != TypeDiagCode::MayThrow)
        .collect::<Vec<_>>();
    assert!(
        pos_diags.is_empty(),
        "expected 0 diagnostics for async returning Promise<Response>, got: {pos_diags:?}"
    );

    let neg = r#"
/** @returns {Promise<number>} */
async function bad() {
    return "oops";
}
bad();
"#;
    let neg_diags = check_js(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for async returning string when Promise<number> expected, got: {neg_diags:?}"
    );
}

#[test]
fn d2_3_optional_chain_truthiness_and_eq_narrowing() {
    let pos = r#"
/**
 * @param {{ aborted: boolean } | null | undefined} signal
 */
function checkSignal(signal) {
    if (signal?.aborted) {
        const a = signal.aborted;
        return a;
    }
    return false;
}

/**
 * @param {{ state: string } | undefined} conn
 */
function checkEq(conn) {
    if (conn?.state === "open") {
        return conn.state.length;
    }
    if (conn?.state !== undefined) {
        return conn.state.length;
    }
    return 0;
}

checkSignal(null);
checkEq({ state: "open" });
"#;
    let pos_diags = check_js_strict(pos);
    assert!(
        pos_diags.is_empty(),
        "expected 0 strict diagnostics after optional-chain narrowing, got: {pos_diags:?}"
    );

    let neg = r#"
/**
 * @param {{ aborted: boolean } | null | undefined} signal
 */
function badSignal(signal) {
    if (signal?.aborted) {
        return true;
    }
    return signal.aborted;
}
badSignal(null);
"#;
    let neg_diags = check_js_strict(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::NullableAccess),
        "expected NullableAccess on else branch of optional-chain truthiness check, got: {neg_diags:?}"
    );
}

#[test]
fn d2_4_logical_or_truthy_and_and_falsy_narrowing() {
    let pos = r#"
/**
 * @param {string | number | boolean | null} x
 */
function checkOr(x) {
    if (typeof x === "string" || typeof x === "number") {
        if (typeof x === "boolean") {
            return "unreachable";
        }
        return x;
    }
    return null;
}

/**
 * @param {string | number | null} x
 */
function checkAndFalsy(x) {
    if (typeof x !== "string" && typeof x !== "number") {
        return;
    }
    if (typeof x === "boolean") {
        return;
    }
    return x;
}

checkOr("a");
checkAndFalsy(1);
"#;
    let pos_diags = check_js(pos);
    assert!(
        pos_diags.is_empty(),
        "expected 0 diagnostics for disjunctive/conjunctive narrowing, got: {pos_diags:?}"
    );

    let err_pos = r#"
class ParseError extends Error {
    constructor(msg) {
        super(msg);
        this.line = 1;
    }
}
class LanguageError extends Error {
    constructor(msg) {
        super(msg);
        this.code = 2;
    }
}
/** @param {unknown} err */
function handle(err) {
    if (err instanceof ParseError || err instanceof LanguageError) {
        return err.message;
    }
    return "";
}
handle(new Error("x"));
"#;
    let err_diags = check_js(err_pos);
    assert!(
        err_diags.is_empty(),
        "expected 0 diagnostics for instanceof OR union narrowing, got: {err_diags:?}"
    );
}

#[test]
fn d2_5_non_degenerate_narrowing_and_ternary_instanceof_flag() {
    let ineq = r#"
/**
 * @param {Array<number>} args
 * @param {any} callee
 */
function checkArity(args, callee) {
    if (args.length !== callee.chunk.arity) {
        return args.length + 1;
    }
    return args.length;
}
checkArity([1, 2], { chunk: { arity: 2 } });
"#;
    let ineq_diags = check_js(ineq);
    assert!(
        ineq_diags.is_empty(),
        "expected 0 diagnostics for inequality against dynamic value, got: {ineq_diags:?}"
    );

    let flag = r#"
class CanvasBox {
    constructor() {
        this.width = 100;
    }
    getContext() {
        return Math.random() > 0.5 ? { fill: true } : null;
    }
}
/** @param {unknown} canvas */
function setup(canvas) {
    const ctx = canvas instanceof CanvasBox ? canvas.getContext() : null;
    function render() {
        if (!ctx) return 0;
        return canvas.width;
    }
    return render();
}
setup(new CanvasBox());
"#;
    let flag_diags = check_js(flag);
    assert!(
        flag_diags.is_empty(),
        "expected 0 diagnostics for ternary instanceof flag implication in closure, got: {flag_diags:?}"
    );
}

#[test]
fn d2_6_update_and_array_mutation_invalidation() {
    let update_pos = r#"
class Counter {
    constructor() {
        this._size = 2;
    }
    pop() {
        if (this._size === 0) {
            throw new Error("empty");
        }
        this._size--;
        if (this._size === 0) {
            return true;
        }
        return false;
    }
    subAssign() {
        if (this._size === 0) {
            throw new Error("empty");
        }
        this._size -= 1;
        if (this._size === 0) {
            return true;
        }
        return false;
    }
}
const c = new Counter();
c.pop();
c.subAssign();
"#;
    let update_diags = check_js(update_pos);
    assert!(
        update_diags.is_empty(),
        "expected 0 diagnostics after this._size-- and -= 1, got: {update_diags:?}"
    );

    let arr_pos = r#"
/** @param {Array<number>} frames */
function drain(frames) {
    while (frames.length > 0) {
        frames.pop();
        if (frames.length === 0) {
            return;
        }
    }
}
drain([1, 2, 3]);
"#;
    let arr_diags = check_js(arr_pos);
    assert!(
        arr_diags.is_empty(),
        "expected 0 diagnostics after frames.pop() in while loop, got: {arr_diags:?}"
    );
}

#[test]
fn d2_7_loop_interval_widening_convergence() {
    let pos = r#"
function grid() {
    const cols = 10;
    let hits = 0;
    for (let c = 0; c < cols; c++) {
        if (c === 5) hits++;
        if (c === cols - 1) hits++;
    }
    for (let i = 1; i <= 7; i++) {
        if (i === 7) hits++;
    }
    const MAX = 10;
    let count = 0;
    let posIdx = 0;
    while (posIdx < 20) {
        if (count >= MAX) {
            throw new Error("overflow");
        }
        if (count === 9) hits++;
        count++;
        posIdx++;
    }
    return hits;
}
grid();
"#;
    let pos_diags = check_js(pos);
    assert!(
        pos_diags.is_empty(),
        "expected 0 diagnostics for converging loop bounds, got: {pos_diags:?}"
    );

    let neg = r#"
function outOfRange() {
    let hits = 0;
    for (let i = 0; i < 5; i++) {
        if (i === 10) hits++;
    }
    return hits;
}
outOfRange();
"#;
    let neg_diags = check_js(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::ImpossibleComparison),
        "expected ImpossibleComparison for i === 10 inside i < 5 loop, got: {neg_diags:?}"
    );
}

#[test]
fn d2_8_assert_narrowing_and_expected_throw() {
    let pos = r#"
import assert from "node:assert/strict";

/** @param {string | null} path */
function readLen(path) {
    assert.ok(path !== null);
    return path.length;
}

class AbstractCmd {
    constructor() {
        if (new.target === AbstractCmd) {
            throw new Error("abstract");
        }
    }
}

assert.throws(() => {
    const a = 1n >>> 1n;
    return a;
});

assert.rejects(async () => {
    const a = 1n >>> 1n;
    return a;
});

readLen("abc");
new AbstractCmd();
"#;
    let pos_diags = check_js_strict(pos);
    assert!(
        pos_diags.is_empty(),
        "expected 0 diagnostics for assert.ok narrowing & assert.throws/rejects, got: {pos_diags:?}"
    );

    let neg_assert = r#"
import assert from "node:assert/strict";

/** @param {string | null} path */
function badLen(path) {
    assert.ok(path !== null);
    if (path === null) {
        return 0;
    }
    return path.length;
}
badLen("abc");
"#;
    let neg_diags = check_js_strict(neg_assert);
    assert!(
        has_code(&neg_diags, TypeDiagCode::ImpossibleComparison),
        "expected ImpossibleComparison after assert.ok(path !== null), got: {neg_diags:?}"
    );
}
