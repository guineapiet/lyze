use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{EnvKind, InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d6.js"),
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
        PathBuf::from("/test/wave_d6_strict.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict: true,
        env: EnvKind::Universal,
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
fn d6_1_iterable_assignability_and_map_set_iterators() {
    let pos = r#"
/**
 * @param {Iterable<string>} items
 * @returns {number}
 */
function countItems(items) {
    let n = 0;
    for (const item of items) {
        n += item.length;
    }
    return n;
}

countItems(["a", "b"]);
countItems([]);
countItems(new Set(["x", "y"]));
countItems("hello");

/** @type {Map<string, number>} */
const cache = new Map();
cache.set("k", 1);
const first = cache.keys().next().value;
if (first !== undefined) {
    cache.delete(first);
}
const keys = [...cache.keys()];
const vals = [...cache.values()];
/** @type {string} */
const k0 = keys[0];
/** @type {number} */
const v0 = vals[0];
k0.toUpperCase();
v0.toFixed(1);
"#;
    let diags = check_js(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
/**
 * @param {Iterable<string>} items
 */
function consumeStrings(items) {
    for (const item of items) {
        item.toUpperCase();
    }
}
consumeStrings([1, 2, 3]);
"#;
    let neg_diags = check_js_strict(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for number[] -> Iterable<string>, got: {neg_diags:?}"
    );
}

#[test]
fn d6_1_for_of_union_and_async_generator_and_pop() {
    let pos = r#"
/**
 * @param {Set<string> | string[]} items
 * @returns {number}
 */
function totalLen(items) {
    let total = 0;
    for (const s of items) {
        total += s.length;
    }
    return total;
}

/**
 * @returns {AsyncGenerator<{ value: number }>}
 */
async function* stream() {
    yield { value: 1 };
}

async function consume() {
    for await (const item of stream()) {
        item.value.toFixed(0);
    }
}

/**
 * @param {number[]} stack
 */
function checkPop(stack) {
    const popped = stack.pop();
    if (popped === undefined) {
        totalLen([]);
    } else {
        popped.toFixed(0);
    }
}
void checkPop;
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
/**
 * @returns {AsyncGenerator<{ value: number }>}
 */
async function* stream() {
    yield { value: 1 };
}

async function consume() {
    for await (const item of stream()) {
        item.missingProp;
    }
}
"#;
    let neg_diags = check_js_strict(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound on async generator element, got: {neg_diags:?}"
    );
}

#[test]
fn d6_2_match_all_typed_array_timer_and_proxy() {
    let pos = r#"
const html = "<h1 id=\"a\">Hello</h1>";
for (const match of html.matchAll(/id="(?<id>[^"]+)"/g)) {
    const groups = match.groups;
    if (!groups) continue;
    const id = groups.id ?? "";
    id.toUpperCase();
}

const bytes = new Uint8Array(4);
const b0 = bytes[0];
b0.toFixed(0);

const timer = setTimeout(() => {}, 10);
clearTimeout(timer);

const target = { count: 1 };
const proxied = new Proxy(target, {
    get(t, prop) {
        return Reflect.get(t, prop);
    },
    has(t, prop) {
        return Reflect.has(t, prop);
    },
    deleteProperty(t, prop) {
        return Reflect.deleteProperty(t, prop);
    },
});
proxied.count.toFixed(0);
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
const bytes = new Uint8Array(4);
const b0 = bytes[0];
b0.toUpperCase();
"#;
    let neg_diags = check_js_strict(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound on Uint8Array element, got: {neg_diags:?}"
    );
}

#[test]
fn d6_3_dom_event_listener_contextual_typing() {
    let pos = r#"
window.addEventListener("keydown", (ev) => {
    const k = ev.key;
    k.toUpperCase();
});
window.addEventListener("pointerdown", (ev) => {
    const id = ev.pointerId;
    id.toFixed(0);
});
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r#"
window.addEventListener("keydown", (ev) => {
    ev.nonExistentKeyField;
});
"#;
    let neg_diags = check_js_strict(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound on KeyboardEvent, got: {neg_diags:?}"
    );
}

#[test]
fn d6_3_html_classic_window_global_shared_with_module() {
    let html = r#"<!doctype html>
<html>
<body>
<script>
window.APP_CFG = { title: "Demo", retries: 3 };
</script>
<script type="module">
const title = window.APP_CFG.title;
title.toUpperCase();
const retries = window.APP_CFG.retries;
retries.toFixed(0);
</script>
</body>
</html>"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/window_share.html"),
        FileKind::Html,
        Arc::from(html),
        Durability::LOW,
    );
    let diags: Vec<_> = check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    )
    .into_iter()
    .filter(|d| d.code != "floating-promise")
    .collect();
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d6_4_node_builtins_and_buffer_and_process_hrtime() {
    let src = r#"
import { readFile, readdir } from "node:fs/promises";
import path from "node:path";
import assert from "node:assert/strict";

const t0 = process.hrtime.bigint();
const diff = process.hrtime.bigint() - t0;
diff.toString();

const b1 = Buffer.from("hi");
const b2 = Buffer.alloc(4);
const merged = Buffer.concat([b1, b2]);
merged.toString("utf8");

async function main() {
    const full = path.join("a", "b");
    const raw = await readFile(full, "utf8");
    raw.toUpperCase();
    const entries = await readdir(full, { withFileTypes: true });
    const first = entries[0];
    if (first !== undefined) {
        first.isDirectory();
        first.name.toUpperCase();
    }
    assert.strictEqual(raw, "ok");
}
main();
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/node_app.mjs"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let diags: Vec<_> = check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    )
    .into_iter()
    .filter(|d| d.code != "floating-promise")
    .collect();
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d6_5_dts_export_assign_reexport_and_this_param() {
    let mut db = RootDatabase::new();
    let _types = db.set_file(
        PathBuf::from("/proj/node_modules/fake-pkg/types.d.ts"),
        FileKind::Dts,
        Arc::from(
            r#"
export interface Colors {
    red: (input: string) => string;
}
"#,
        ),
        Durability::HIGH,
    );
    let _colors = db.set_file(
        PathBuf::from("/proj/node_modules/fake-pkg/index.d.ts"),
        FileKind::Dts,
        Arc::from(
            r#"
declare const colors: { red: (s: string) => string };
export = colors;
"#,
        ),
        Durability::HIGH,
    );
    let _inner = db.set_file(
        PathBuf::from("/proj/node_modules/fake-yaml/api.d.ts"),
        FileKind::Dts,
        Arc::from(
            r#"
export function parse(src: string): string;
export interface Renderer {
    render: (s: string) => string;
}
export interface Hooks {
    heading(this: Renderer, text: string): string;
}
export function useHooks(hooks: Hooks): void;
"#,
        ),
        Durability::HIGH,
    );
    let _yaml = db.set_file(
        PathBuf::from("/proj/node_modules/fake-yaml/index.d.ts"),
        FileKind::Dts,
        Arc::from(
            r#"
export { parse, useHooks } from "./api.d.ts";
"#,
        ),
        Durability::HIGH,
    );
    let app = db.set_file(
        PathBuf::from("/proj/app.mjs"),
        FileKind::Js,
        Arc::from(
            r#"
import colors from "./node_modules/fake-pkg/index.d.ts";
import { parse, useHooks } from "./node_modules/fake-yaml/index.d.ts";

const out = colors.red(parse("hello"));
out.toUpperCase();
useHooks({
    heading(text) {
        return text.toUpperCase();
    },
});
"#,
        ),
        Durability::LOW,
    );
    let diags = check_file_with_options(
        &db,
        app,
        CheckOptions {
            strict: false,
            ..CheckOptions::default()
        },
    );
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}

#[test]
fn d6_6_surgical_precision_fixes() {
    let pos = r##"
import assert from "node:assert/strict";

/**
 * @param {AbortSignal | undefined} signal
 */
function waitAbort(signal) {
    signal?.addEventListener("abort", () => {
        const r = signal.reason;
        void r;
    });
}

/**
 * @param {string | null} val
 */
function checkVal(val) {
    assert.strictEqual(val, "ok");
    val.toUpperCase();
}

/**
 * @param {string} tok
 * @returns {{ kind: "error", code: "#REF!" | "#CYCLE!" }}
 */
function makeErr(tok) {
    /** @type {"#REF!" | "#CYCLE!"} */
    let code = "#REF!";
    if (tok === "c") {
        code = "#CYCLE!";
    }
    return { kind: "error", code };
}

const MAX_UINT64 = (1n << 64n) - 1n;
/**
 * @param {bigint} value
 * @returns {bigint}
 */
function zigzag64(value) {
    return ((value << 1n) ^ (value >> 63n)) & MAX_UINT64;
}
void waitAbort;
void checkVal;
void makeErr;
void zigzag64;
"##;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d6_6.js"),
        FileKind::Js,
        Arc::from(pos),
        Durability::LOW,
    );
    let diags = check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");

    let neg = r##"
function badLocal() {
    /** @type {"#REF!" | "#CYCLE!"} */
    let code = "#REF!";
    code = "#BAD!";
    return code;
}
void badLocal;
"##;
    let neg_diags = check_js_strict(neg);
    assert!(
        has_code(&neg_diags, TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for invalid literal union reassignment, got: {neg_diags:?}"
    );
}

#[test]
fn d6_7_dogfood_polish_fixes() {
    let src = r##"
import events from "node:events";

const EE = events.EventEmitter;
const em = new EE();
em.emit("ok");
const _max = events.defaultMaxListeners;
_max.toFixed(0);

const buf = Buffer.from("header\r\n\r\nbody");
const sepIdx = buf.indexOf("\r\n\r\n");
sepIdx.toFixed(0);
const hasSep = buf.includes("body");
void hasSep;

/** @typedef {"#REF!" | "#CYCLE!" | "#DIV/0!" | "#VALUE!" | "#NAME?" | "#ERR!"} FormulaErr */

/**
 * @param {{ value: string }} tok
 * @returns {FormulaErr}
 */
function parseErr(tok) {
    /** @type {FormulaErr} */
    let code = "#ERR!";
    if (
        tok.value === "#REF!" ||
        tok.value === "#CYCLE!" ||
        tok.value === "#DIV/0!" ||
        tok.value === "#VALUE!" ||
        tok.value === "#NAME?" ||
        tok.value === "#ERR!"
    ) {
        code = tok.value;
    }
    return code;
}

const MAX_UINT64 = (1n << 64n) - 1n;
/**
 * @param {bigint} value
 * @returns {bigint}
 */
function zigzagEncodeBigInt(value) {
    if (typeof value !== "bigint") {
        throw new TypeError("value must be a bigint");
    }
    return ((value << 1n) ^ (value >> 63n)) & MAX_UINT64;
}
function encodeSigned(value) {
    return zigzagEncodeBigInt(value);
}

/**
 * @returns {{ data: Record<string, string>, body: string } | { data: Record<string, string>, body: string, raw: string }}
 */
function parseDoc() {
    return { data: {}, body: "hello" };
}
const { body } = parseDoc();
body.toUpperCase();

void parseErr;
void encodeSigned;
"##;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d6_7.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let diags = check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict: false,
            ..CheckOptions::default()
        },
    );
    assert!(diags.is_empty(), "expected 0 diags, got: {diags:?}");
}
