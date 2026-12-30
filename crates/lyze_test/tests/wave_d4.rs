use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d4.js"),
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
        PathBuf::from("/test/wave_d4_strict.js"),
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
fn d4_1_constructor_jsdoc_and_destructured_params_and_optional() {
    let pos = r#"
class Person {
    /**
     * @param {string} name
     * @param {number} [age]
     */
    constructor(name, age) {
        this.name = name;
        this.age = age;
    }
    greet() {
        return this.name.toUpperCase();
    }
}
const a = new Person("Ada");
const b = new Person("Bob", 30);
a.greet();
b.greet();
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg_type = r#"
class Person {
    /**
     * @param {string} name
     * @param {number} [age]
     */
    constructor(name, age) {
        this.name = name;
        this.age = age;
    }
}
new Person(123);
"#;
    let diags = check_js_strict(neg_type);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch, got: {diags:?}"
    );

    let neg_arity = r#"
class Person {
    /**
     * @param {string} name
     * @param {number} [age]
     */
    constructor(name, age) {
        this.name = name;
        this.age = age;
    }
}
new Person();
"#;
    let diags = check_js_strict(neg_arity);
    assert!(
        has_code(&diags, TypeDiagCode::WrongArity),
        "expected WrongArity, got: {diags:?}"
    );

    let destruct_pos = r#"
/**
 * @param {{ siteTitle: string, pageTitle: string }} options
 * @returns {string}
 */
export function renderLayout({ siteTitle, pageTitle }) {
    return siteTitle.toUpperCase() + pageTitle.toLowerCase();
}
"#;
    let diags = check_js_strict(destruct_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let destruct_neg = r#"
/**
 * @param {{ siteTitle: string, pageTitle: string }} options
 * @returns {string}
 */
export function renderLayout({ siteTitle, pageTitle }) {
    return siteTitle.toFixed(0) + pageTitle;
}
"#;
    let diags = check_js_strict(destruct_neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got: {diags:?}"
    );
}

#[test]
fn d4_2_class_jsdoc_refs_marked_read() {
    let mut db = RootDatabase::new();
    let _cmds = db.set_file(
        PathBuf::from("/proj/commands.js"),
        FileKind::Js,
        Arc::from("export class Command { constructor() { this.id = 1; } }\nexport class Unused { constructor() { this.x = 2; } }\n"),
        Durability::LOW,
    );
    let main = db.set_file(
        PathBuf::from("/proj/main.js"),
        FileKind::Js,
        Arc::from(
            r#"
import { Command, Unused } from './commands.js';
export class Runner {
    /** @type {Command[]} */
    queue = [];
    /** @param {Command} cmd */
    constructor(cmd) {
        this.queue.push(cmd);
    }
    /** @param {Command} cmd */
    enqueue(cmd) {
        this.queue.push(cmd);
    }
}
"#,
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, main, CheckOptions::default());
    let unused_msgs: Vec<&str> = diags
        .iter()
        .filter(|d| d.code == "unused-binding")
        .map(|d| d.message.as_str())
        .collect();
    assert!(
        !unused_msgs.iter().any(|m| m.contains("Command")),
        "Command should be marked read via class JSDoc, got: {unused_msgs:?}"
    );
    assert!(
        unused_msgs.iter().any(|m| m.contains("Unused")),
        "Unused import should still be reported, got: {unused_msgs:?}"
    );
}

#[test]
fn d4_3_parenthesized_inline_jsdoc_type_cast() {
    let pos = r#"
const status = /** @type {"fulfilled"} */ ("fulfilled");
/** @type {"fulfilled"} */
const exact = status;
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
const x = /** @type {number} */ (42).toUpperCase();
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got: {diags:?}"
    );
}

#[test]
fn d4_4_contextual_literals_freeze_enum_tuples_out_param() {
    let obj_pos = r#"
/**
 * @returns {{ ok: false, errors: string[] } | { ok: true, value: number }}
 */
function parse(flag) {
    if (!flag) {
        return { ok: false, errors: ["bad"] };
    }
    return { ok: true, value: 42 };
}
"#;
    let diags = check_js_strict(obj_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let obj_neg = r#"
/**
 * @returns {{ ok: false, errors: string[] }}
 */
function parse() {
    return { ok: true, errors: ["bad"] };
}
"#;
    let diags = check_js_strict(obj_neg);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch, got: {diags:?}"
    );

    let freeze_pos = r#"
const Status = Object.freeze({ CLOSED: "closed", NULL: 0 });
/** @type {"closed"} */
const s = Status.CLOSED;
/** @type {0} */
const n = Status.NULL;
"#;
    let diags = check_js_strict(freeze_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let freeze_neg = r#"
const Status = Object.freeze({ CLOSED: "closed", NULL: 0 });
Status.CLOSED = "open";
"#;
    let diags = check_js(freeze_neg);
    assert!(
        has_code(&diags, TypeDiagCode::ReadonlyAssign)
            || has_code(&diags, TypeDiagCode::AlwaysThrows),
        "expected ReadonlyAssign or AlwaysThrows, got: {diags:?}"
    );

    let enum_pos = r#"
/** @enum {number} */
const State = { IDLE: 0, ACTIVE: 1 };
/** @type {0} */
const st = State.IDLE;
"#;
    let diags = check_js_strict(enum_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let tuple_pos = r#"
/** @type {[string, number][]} */
const rows = [['A1', 1], ['B2', 2]];
"#;
    let diags = check_js_strict(tuple_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let tuple_neg = r#"
/** @type {[string, number][]} */
const rows = [['A1', 'nope']];
"#;
    let diags = check_js_strict(tuple_neg);
    assert!(
        has_code(&diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch, got: {diags:?}"
    );

    let ret_tuple_pos = r#"
function makePair() {
    return [() => 1, (x) => {}];
}
const [get, set] = makePair();
get().toFixed(0);
set(2);
"#;
    let diags = check_js(ret_tuple_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let out_param_pos = r#"
/** @param {number[]} out */
function fill(out) {
    out.push(1);
}
const out = [];
fill(out);
out.includes(0);
"#;
    let diags = check_js_strict(out_param_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d4_5_jsdoc_template_callback_this_generics() {
    let id_pos = r#"
/**
 * @template T
 * @param {T} x
 * @returns {T}
 */
function identity(x) {
    return x;
}
identity("hi").toUpperCase();
identity(42).toFixed(0);
"#;
    let diags = check_js_strict(id_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let id_neg = r#"
/**
 * @template T
 * @param {T} x
 * @returns {T}
 */
function identity(x) {
    return x;
}
identity("hi").toFixed(0);
"#;
    let diags = check_js_strict(id_neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got: {diags:?}"
    );

    let two_stage_pos = r#"
/**
 * @template T
 * @param {T} initial
 * @param {{ equals: (a: T, b: T) => boolean }} opts
 * @returns {T}
 */
function createSignal(initial, opts) {
    return initial;
}
const sig = createSignal({ x: 1, y: 2 }, { equals: (a, b) => a.x === b.x });
sig.y.toFixed(0);
"#;
    let diags = check_js_strict(two_stage_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let callback_pos = r#"
/**
 * @callback Transformer
 * @param {string} value
 * @returns {number}
 */
/** @param {Transformer} fn */
function apply(fn) {
    return fn("abc").toFixed(0);
}
apply((s) => s.length);
"#;
    let diags = check_js_strict(callback_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d4_6_jsdoc_type_predicates() {
    let pos = r#"
/**
 * @param {string | number} v
 * @returns {v is string}
 */
function isStr(v) {
    return typeof v === "string";
}
/** @param {string | number} x */
function use(x) {
    if (isStr(x)) {
        return x.toUpperCase();
    } else {
        return x.toFixed(0);
    }
}
use("hi");
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
/**
 * @param {string | number} v
 * @returns {v is string}
 */
function isStr(v) {
    return typeof v === "string";
}
/** @param {string | number} x */
function use(x) {
    if (isStr(x)) {
        return x.toFixed(0);
    }
    return "";
}
use("hi");
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got: {diags:?}"
    );

    let asserts_pos = r#"
/**
 * @param {string | null} v
 * @returns {asserts v is string}
 */
function assertStr(v) {
    if (v === null) throw new Error("null");
}
/** @param {string | null} x */
function use(x) {
    assertStr(x);
    return x.toUpperCase();
}
use("hi");
"#;
    let diags = check_js_strict(asserts_pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d4_7_jsdoc_import_type() {
    let mut db = RootDatabase::new();
    let _world = db.set_file(
        PathBuf::from("/proj/world.js"),
        FileKind::Js,
        Arc::from(
            r#"
export class PhysicsWorld {
    constructor() {
        this.gravity = 9.8;
    }
}
"#,
        ),
        Durability::LOW,
    );
    let pos_file = db.set_file(
        PathBuf::from("/proj/sim_pos.js"),
        FileKind::Js,
        Arc::from(
            r#"
/** @param {import('./world.js').PhysicsWorld} world */
export function step(world) {
    return world.gravity.toFixed(1);
}
"#,
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(
        &db,
        pos_file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg_file = db.set_file(
        PathBuf::from("/proj/sim_neg.js"),
        FileKind::Js,
        Arc::from(
            r#"
/** @param {import('./world.js').PhysicsWorld} world */
export function step(world) {
    return world.gravity.toUpperCase();
}
"#,
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(
        &db,
        neg_file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        diags.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found, got: {diags:?}"
    );
}

#[test]
fn d4_8_callable_intersection() {
    let pos = r#"
/** @typedef {(() => number) & { peek: () => number, version: number }} Signal */
/** @param {Signal} s */
function read(s) {
    return s() + s.peek() + s.version;
}
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
/** @typedef {(() => number) & { peek: () => number, version: number }} Signal */
/** @param {Signal} s */
function read(s) {
    return s.missing();
}
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got: {diags:?}"
    );
}

#[test]
fn d4_9_throws_jsdoc_boundary() {
    let src = r#"
/**
 * @throws {RangeError}
 */
function risky() {
    const arr = new Array(-1);
    return arr;
}
function caller() {
    return risky();
}
caller();
"#;
    let diags = check_js_strict(src);
    assert!(
        diags.iter().any(|d| d.code == TypeDiagCode::MayThrow),
        "expected MayThrow at unguarded caller, got: {diags:?}"
    );
}
