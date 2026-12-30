use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, Diagnostic, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_src(src: &str, strict: bool) -> (Arc<lyze_hir::HirUnit>, lyze_types::UnitInferenceResult) {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_r3.js"),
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
        let path = PathBuf::from(format!("/wave_r3/{rel}"));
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
fn for_of_map_entries_destructuring_positive_and_negative() {
    let ok_src = r#"
/**
 * @param {Map<string, number>} map
 * @returns {number}
 */
export function sumEntries(map) {
    let total = 0;
    for (const [k, v] of map.entries()) {
        if (k.length > 0) {
            total += v;
        }
    }
    return total;
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );

    let bad_src = r#"
/**
 * @param {Map<string, number>} map
 */
export function badEntries(map) {
    for (const [k, v] of map.entries()) {
        v.toUpperCase();
        k.toFixed(2);
    }
}
"#;
    let (_, bad_res) = infer_src(bad_src, true);
    assert!(
        bad_res.diagnostics.len() >= 2,
        "expected diagnostics for wrong member access on destructured map entry, got {:?}",
        bad_res.diagnostics
    );
}

#[test]
fn array_from_and_sort_contextual_typing_positive_and_negative() {
    let ok_src = r#"
/**
 * @param {Set<string>} names
 * @returns {string[]}
 */
export function upperSorted(names) {
    const arr = Array.from(names, (s) => s.toUpperCase());
    return arr.sort((a, b) => a.localeCompare(b));
}

/**
 * @param {Array<{ score: number }>} items
 * @returns {Array<{ score: number }>}
 */
export function sortItems(items) {
    return items.toSorted((a, b) => a.score - b.score);
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );

    let bad_src = r#"
/**
 * @param {Array<{ score: number }>} items
 */
export function badSort(items) {
    return items.sort((a, b) => a.missingProp - b.score);
}
"#;
    let (_, bad_res) = infer_src(bad_src, true);
    assert!(
        bad_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got {:?}",
        bad_res.diagnostics
    );
}

#[test]
fn generic_class_and_typedef_two_stage_new_positive_and_negative() {
    let files_ok = [
        (
            "heap.js",
            r#"
/**
 * @template T
 * @callback Comparator
 * @param {T} a
 * @param {T} b
 * @returns {number}
 */

/**
 * @template T
 */
export class MinHeap {
    /**
     * @param {Comparator<T>} compare
     */
    constructor(compare) {
        /** @private @type {T[]} */
        this._items = [];
        /** @private @readonly @type {Comparator<T>} */
        this._compare = compare;
    }

    /**
     * @param {T} value
     */
    push(value) {
        this._items.push(value);
    }

    /**
     * @returns {T | undefined}
     */
    pop() {
        return this._items.pop();
    }
}
"#,
        ),
        (
            "use.js",
            r#"
import { MinHeap } from "./heap.js";

export function testHeap() {
    /** @type {MinHeap<{ priority: number, label: string }>} */
    const heap = new MinHeap((a, b) => a.priority - b.priority);
    heap.push({ priority: 1, label: "hi" });
    return heap.pop()?.label;
}
"#,
        ),
    ];
    let diags_ok = check_temp_files(&files_ok, true);
    let errors_ok: Vec<_> = diags_ok
        .iter()
        .filter(|d| d.severity == lyze_check::Severity::Error)
        .collect();
    assert!(
        errors_ok.is_empty(),
        "expected no errors, got {errors_ok:?}"
    );

    let files_bad = [
        files_ok[0],
        (
            "use.js",
            r#"
import { MinHeap } from "./heap.js";

export function badHeap() {
    /** @type {MinHeap<{ priority: number }>} */
    const heap = new MinHeap((a, b) => a.nope - b.priority);
    return heap;
}
"#,
        ),
    ];
    let diags_bad = check_temp_files(&files_bad, true);
    assert!(
        diags_bad.iter().any(|d| d.code == "property-not-found"),
        "expected property-not-found, got {diags_bad:?}"
    );
}

#[test]
fn optional_callback_object_contextual_typing_positive_and_negative() {
    let ok_src = r#"
/**
 * @template T
 * @param {T} initial
 * @param {{ equals?: (a: T, b: T) => boolean }} [options]
 */
export function makeSignal(initial, options) {
    return { initial, options };
}

export function testSignal() {
    return makeSignal({ x: 1, y: 2 }, { equals: (a, b) => a.x === b.x && a.y === b.y });
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );

    let bad_src = r#"
/**
 * @template T
 * @param {T} initial
 * @param {{ equals?: (a: T, b: T) => boolean }} [options]
 */
export function makeSignal(initial, options) {
    return { initial, options };
}

export function badSignal() {
    return makeSignal({ x: 1 }, { equals: (a, b) => a.z === b.x });
}
"#;
    let (_, bad_res) = infer_src(bad_src, true);
    assert!(
        bad_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound, got {:?}",
        bad_res.diagnostics
    );
}

#[test]
fn promise_all_settled_preserves_array_and_outcome_shape() {
    let ok_src = r#"
/**
 * @param {Array<Promise<number>>} tasks
 * @returns {Promise<number>}
 */
export async function run(tasks) {
    const results = await Promise.allSettled(tasks);
    const first = results[0];
    if (first && first.status === "fulfilled") {
        return first.value + results.length;
    }
    return results.length;
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );
}

#[test]
fn exhaustive_switch_terminates_without_leaking() {
    let ok_src = r#"
/**
 * @param {{ kind: "a", x: number } | { kind: "b", y: string }} node
 * @returns {number}
 */
export function evalNode(node) {
    switch (node.kind) {
        case "a":
            return node.x;
        case "b":
            return node.y.length;
        default:
            throw new Error("unreachable");
    }
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );
}

#[test]
fn forward_captured_const_closure_in_strict() {
    let ok_src = r#"
/**
 * @param {number} ms
 * @param {AbortSignal} [signal]
 * @returns {Promise<void>}
 */
export function sleep(ms, signal) {
    return new Promise((resolve) => {
        const onAbort = () => {
            clearTimeout(timer);
            resolve();
        };
        const timer = setTimeout(() => {
            if (signal) {
                signal.removeEventListener("abort", onAbort);
            }
            resolve();
        }, ms);
        if (signal) {
            signal.addEventListener("abort", onAbort, { once: true });
        }
    });
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );
}

#[test]
fn entry_throw_guard_seeds_default_expr_and_optional_chain_guards_param() {
    let ok_src = r#"
/**
 * @param {Uint8Array} target
 */
export function readInto(target, offset = 0, count = target.length - offset) {
    if (!(target instanceof Uint8Array)) {
        throw new TypeError("expected Uint8Array");
    }
    return count;
}

/**
 * @param {{ flag?: boolean }} [opts]
 */
export function checkFlag(opts) {
    return Boolean(opts?.flag);
}
"#;
    let (_, ok_res) = infer_src(ok_src, true);
    assert!(
        ok_res.diagnostics.is_empty(),
        "expected no diagnostics, got {:?}",
        ok_res.diagnostics
    );
}

#[test]
fn exported_unannotated_param_stays_unknown_in_strict() {
    let bad_src = r#"
export function f(x) {
    return x.foo;
}
"#;
    let (_, bad_res) = infer_src(bad_src, true);
    assert!(
        bad_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound for exported unannotated param in strict mode, got {:?}",
        bad_res.diagnostics
    );
}

#[test]
fn generic_signal_widens_primitive_literal_and_async_generic_keeps_return_type() {
    let signal_src = r#"
/**
 * @template T
 * @param {T} initialValue
 * @returns {[() => T, (next: T | ((prev: T) => T)) => void]}
 */
export function createSignal(initialValue) {
    let value = initialValue;
    return [
        () => value,
        (next) => {
            value = typeof next === "function" ? next(value) : next;
        },
    ];
}

export function testSignals() {
    const [a, setA] = createSignal(1);
    setA(2);
    setA((prev) => prev + 1);
    const [mode, setMode] = createSignal("manual");
    setMode("auto");
    return a() + mode.length;
}
"#;
    let (_, sig_res) = infer_src(signal_src, false);
    assert!(
        sig_res.diagnostics.is_empty(),
        "expected no default diagnostics for createSignal literal widening, got {:?}",
        sig_res.diagnostics
    );

    let async_src = r#"
/**
 * @template T
 * @typedef {{ id: string, run: () => Promise<T> }} Spec
 */

/**
 * @template T
 * @param {Spec<T>[]} specs
 * @returns {Promise<Array<{ id: string, value: T }>>}
 */
export async function runAll(specs) {
    const settled = await Promise.allSettled(specs.map((s) => s.run()));
    return settled.map((o, i) => {
        const spec = specs[i];
        return {
            id: spec ? spec.id : String(i),
            value: o.status === "fulfilled" ? o.value : /** @type {any} */ (undefined),
        };
    });
}

export async function testRunAll() {
    const results = await runAll([{ id: "a", run: async () => 10 }]);
    return results.length;
}
"#;
    let (_, async_res) = infer_src(async_src, true);
    assert!(
        async_res.diagnostics.is_empty(),
        "expected no strict diagnostics for async generic runAll, got {:?}",
        async_res.diagnostics
    );
}
