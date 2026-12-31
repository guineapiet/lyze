use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool, interface_only: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z7.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        interface_only,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
}

#[test]
fn z7a_branch_dispatched_optional_and_fixed_arity_negative() {
    let ok_src = r#"
class Matrix {
    /**
     * @param {number} x
     * @param {number} [y]
     * @param {number} [z]
     * @returns {Matrix}
     */
    setPosition(x, y, z) {
        if (x > 0) {
            return this;
        } else {
            void y;
            void z;
        }
        return this;
    }
}
const m = new Matrix();
m.setPosition(1);
"#;
    let res = infer_js(ok_src, false, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for branch-dispatched optionality, got: {:?}",
        res.diagnostics
    );

    let bad_src = r#"
/**
 * @param {number} a
 * @param {number} b
 * @returns {number}
 */
function add(a, b) {
    return a + b;
}
add(1);
add(1, 2, 3);
"#;
    let bad = infer_js(bad_src, false, false);
    let arity_count = bad
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::WrongArity)
        .count();
    assert_eq!(
        arity_count, 2,
        "expected 2 wrong-arity diagnostics on fixed-arity fn, got: {:?}",
        bad.diagnostics
    );
}

#[test]
fn z7a_super_returns_this_preserves_subclass() {
    let src = r#"
class Color {
    constructor() {
        this.r = 0;
    }
    /**
     * @param {number} r
     * @returns {Color}
     */
    set(r) {
        this.r = r;
        return this;
    }
}
class Color4 extends Color {
    constructor() {
        super();
        this.a = 1;
    }
    /**
     * @param {number} r
     * @returns {Color4}
     */
    set(r) {
        return super.set(r);
    }
}
/** @param {Color4} c */
function needColor4(c) {
    void c.a;
}
const c4 = new Color4();
needColor4(c4.set(0.5));
"#;
    let res = infer_js(src, false, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for super.set() returns_this, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn z7b_proxy_apply_trap_and_partial_void_summary() {
    let src = r#"
const fn = new Proxy(() => {}, {
    apply() {
        return 42;
    }
});
const n = fn(1, 2, 3);
const doubled = n + 1;
void doubled;

/**
 * @param {boolean} flag
 * @returns {DataView | null}
 */
function maybeView(flag) {
    if (!flag) return null;
    return new DataView(new ArrayBuffer(8));
}
const v = maybeView(true);
if (v) {
    const x = v.getUint32(0);
    void x;
}
"#;
    let res = infer_js(src, false, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for Proxy apply trap and partial-void summary, got: {:?}",
        res.diagnostics
    );

    let bad_src = r#"
const notFn = { x: 1 };
notFn();
"#;
    let bad = infer_js(bad_src, false, false);
    assert!(
        bad.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NotCallable),
        "expected not-callable on plain object, got: {:?}",
        bad.diagnostics
    );
}

#[test]
fn z7c_open_destructuring_param_deltas_and_promise_void() {
    let src = r#"
/** @param {number} x */
function takeNum(x) {
    return x + 1;
}

const openObj = {};
openObj.a = 1;
const { missing } = openObj;
takeNum(missing);

/**
 * @param {{ h: number }} target
 * @param {number} h
 */
function writeH(target, h) {
    target.h = h;
}
const out = { h: 0 };
writeH(out, 0.5);
takeNum(out.h);

/**
 * @returns {Promise<void>}
 */
function done() {
    return new Promise((resolve) => {
        resolve();
    });
}
void done;
"#;
    let res = infer_js(src, false, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for Z7c positive cases, got: {:?}",
        res.diagnostics
    );

    let strict_src = r#"
const closed = { a: 1 };
const { b } = closed;
/** @param {number} x */
function needNum(x) { return x; }
needNum(b);
"#;
    let strict_res = infer_js(strict_src, true, false);
    assert!(
        strict_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::TypeMismatch),
        "expected type-mismatch in strict mode for closed destructuring, got: {:?}",
        strict_res.diagnostics
    );
}

#[test]
fn z7c_ctor_writer_method_preinfer() {
    let src = r#"
class Pipeline {
    constructor() {
        this.allocate();
        const x = this.buf.byteLength;
        void x;
    }
    allocate() {
        this.buf = new ArrayBuffer(16);
    }
}
void Pipeline;
"#;
    let res = infer_js(src, false, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics for ctor writer pre-inference, got: {:?}",
        res.diagnostics
    );
}
