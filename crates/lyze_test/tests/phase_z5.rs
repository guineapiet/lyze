use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z5.js"),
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

#[test]
fn z5a_ast_default_arguments_variadic_and_optional_trailing_params() {
    let src = r#"
/**
 * @param {{ flag?: boolean } | undefined} [options={}]
 */
function withDefault(options = {}) {
    return options.flag;
}

class Group {
    /**
     * @param {{ id: number }} obj
     */
    add(obj) {
        if (arguments.length > 1) {
            return arguments[1];
        }
        return obj.id;
    }
}

/**
 * @param {string} url
 * @param {(v: string) => void} onLoad
 * @param {(p: number) => void} onProgress
 * @param {string} [unused]
 */
function loadAsset(url, onLoad, onProgress, unused) {
    const step = () => {
        if (onProgress) {
            onProgress(1);
        }
    };
    step();
    onLoad(url);
}

/**
 * @param {number} a
 * @param {{ mode?: string }} [opts={}]
 */
function inner(a, opts = {}) {
    return a + (opts.mode ? 1 : 0);
}

/**
 * @param {number} a
 * @param {{ mode?: string }} [opts]
 */
function outer(a, opts) {
    return inner(a, opts);
}

const g = new Group();
g.add({ id: 1 }, { id: 2 }, { id: 3 });
withDefault();
withDefault({ flag: true });
loadAsset("a", (s) => {}, () => {});
outer(1);
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected zero diagnostics for z5a positive cases, got {:?}",
        res.diagnostics
    );

    let neg = r#"
/**
 * @param {number} a
 * @param {number} b
 */
function add(a, b) {
    return a + b;
}
add(1);
"#;
    let neg_res = infer_js(neg, false);
    assert!(
        neg_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::WrongArity),
        "required JSDoc params must still emit wrong-arity: {:?}",
        neg_res.diagnostics
    );
}

#[test]
fn z5b_polymorphic_return_this_fluent_chaining_and_cross_module() {
    let mut db = RootDatabase::new();
    let _base = db.set_file(
        PathBuf::from("/test/z5b_base.js"),
        FileKind::Js,
        Arc::from(
            r#"
export class Base {
    /**
     * @param {number} x
     * @return {Base}
     */
    setX(x) {
        this.x = x;
        return this;
    }
}
"#,
        ),
        Durability::LOW,
    );
    let consumer = db.set_file(
        PathBuf::from("/test/z5b_sub.js"),
        FileKind::Js,
        Arc::from(
            r#"
import { Base } from "./z5b_base.js";
class Sub extends Base {
    subOnly() {
        return 42;
    }
}
export const out = new Sub().setX(1).subOnly();
"#,
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, consumer, CheckOptions::default());
    assert!(
        diags.is_empty(),
        "fluent return this should preserve subclass type across modules: {:?}",
        diags
    );
}

#[test]
fn z5c_abstract_empty_stub_returns_placeholder() {
    let src = r#"
class Loader {
    /**
     * @abstract
     * @param {string} data
     */
    parse(data) {}
}

class SubLoader extends Loader {
    load(d) {
        const res = this.parse(d);
        return res.header;
    }
}

export { Loader, SubLoader };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "abstract empty stub should return placeholder instead of void: {:?}",
        res.diagnostics
    );
}

#[test]
fn z5d_math_spread_object_top_typed_array_and_array_union() {
    let src = r#"
const nums = [1, 2, 3];
const m1 = Math.max(...nums);
const f32 = new Float32Array(4);
const m2 = Math.max(...f32);

/**
 * @param {Object} o
 */
function takeObj(o) {
    return o;
}
takeObj([1, 2]);
takeObj(() => {});

/**
 * @returns {Object}
 */
function makeNode() {
    return { tag: "node", count: 1 };
}
const n = makeNode();
const c = n.count;

/**
 * @param {number[]} arr
 */
function takeNums(arr) {
    return arr.length;
}
takeNums(f32);

/**
 * @param {Array<{ x: number }> | Array<{ y: number }>} pts
 */
function setPts(pts) {
    return pts.length;
}
/**
 * @param {Array<{ x: number } | { y: number }>} mixed
 */
function forward(mixed) {
    return setPts(mixed);
}

export { m1, m2, c, forward };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected zero diagnostics for z5d positive cases, got {:?}",
        res.diagnostics
    );

    let neg = r#"
const strs = ["a", "b"];
export const bad = Math.max(...strs);
"#;
    let neg_res = infer_js(neg, false);
    assert!(
        neg_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::TypeMismatch),
        "Math.max(...string[]) must still emit type-mismatch: {:?}",
        neg_res.diagnostics
    );
}
