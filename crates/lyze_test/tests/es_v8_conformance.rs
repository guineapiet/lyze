use std::path::PathBuf;
use std::process::Command;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_hir::{unit_hir, unit_source_map};
use lyze_types::{InferOptions, infer_unit};
use lyze_witness::compile_witness_module;
use serde_json::Value;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn run_node_json(script: &str) -> Value {
    let output = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(script)
        .output()
        .expect("run node");
    assert!(
        output.status.success(),
        "node failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let last_line = stdout.lines().last().expect("node json line");
    serde_json::from_str(last_line).expect("parse node json output")
}

#[test]
fn live_v8_es_surface_zero_missing_builtins() {
    let probe = r#"
const groups = [
  ['Object', Object, 'Object'],
  ['Object.prototype', Object.prototype, '({ a: 1 })'],
  ['Function.prototype', Function.prototype, '(() => 1)'],
  ['Array', Array, 'Array'],
  ['Array.prototype', Array.prototype, '[1, 2, 3]'],
  ['Iterator', Iterator, 'Iterator'],
  ['Iterator.prototype', Iterator.prototype, 'new Map([[1, 2]]).entries()'],
  ['Iterator.prototype', Iterator.prototype, 'new Set([1, 2]).values()'],
  ['Iterator.prototype', Iterator.prototype, '[1, 2].values()'],
  ['String', String, 'String'],
  ['String.prototype', String.prototype, '"abc"'],
  ['Number', Number, 'Number'],
  ['Number.prototype', Number.prototype, '(1.5)'],
  ['BigInt', BigInt, 'BigInt'],
  ['BigInt.prototype', BigInt.prototype, '(1n)'],
  ['Boolean.prototype', Boolean.prototype, 'true'],
  ['Symbol', Symbol, 'Symbol'],
  ['Symbol.prototype', Symbol.prototype, 'Symbol("x")'],
  ['Math', Math, 'Math'],
  ['Date', Date, 'Date'],
  ['Date.prototype', Date.prototype, 'new Date()'],
  ['RegExp', RegExp, 'RegExp'],
  ['RegExp.prototype', RegExp.prototype, '/a/g'],
  ['Map', Map, 'Map'],
  ['Map.prototype', Map.prototype, 'new Map([[1, 2]])'],
  ['Set', Set, 'Set'],
  ['Set.prototype', Set.prototype, 'new Set([1, 2])'],
  ['WeakMap.prototype', WeakMap.prototype, 'new WeakMap()'],
  ['WeakSet.prototype', WeakSet.prototype, 'new WeakSet()'],
  ['WeakRef.prototype', WeakRef.prototype, 'new WeakRef({})'],
  ['FinalizationRegistry.prototype', FinalizationRegistry.prototype, 'new FinalizationRegistry(() => {})'],
  ['Promise', Promise, 'Promise'],
  ['Promise.prototype', Promise.prototype, 'Promise.resolve(1)'],
  ['Error', Error, 'Error'],
  ['JSON', JSON, 'JSON'],
  ['Reflect', Reflect, 'Reflect'],
  ['Uint8Array', Uint8Array, 'Uint8Array'],
  ['Uint8Array.prototype', Uint8Array.prototype, 'new Uint8Array(4)'],
  ['TypedArray.prototype', Object.getPrototypeOf(Uint8Array.prototype), 'new Float64Array(4)'],
  ['ArrayBuffer', ArrayBuffer, 'ArrayBuffer'],
  ['ArrayBuffer.prototype', ArrayBuffer.prototype, 'new ArrayBuffer(8)'],
  ['SharedArrayBuffer.prototype', SharedArrayBuffer.prototype, 'new SharedArrayBuffer(8)'],
  ['DataView.prototype', DataView.prototype, 'new DataView(new ArrayBuffer(8))'],
  ['Atomics', Atomics, 'Atomics'],
];
const legacy = new Set([
  'constructor', '__proto__', '__defineGetter__', '__defineSetter__',
  '__lookupGetter__', '__lookupSetter__', 'caller', 'callee', 'arguments',
  'anchor', 'big', 'blink', 'bold', 'fixed', 'fontcolor', 'fontsize',
  'italics', 'link', 'small', 'strike', 'sub', 'sup', 'substr', 'trimLeft', 'trimRight',
  'compile', 'escape', 'unescape', 'getYear', 'setYear', 'toGMTString',
  'input', 'lastMatch', 'lastParen', 'leftContext', 'rightContext',
]);
const lines = [];
let idx = 0;
for (const [label, obj, expr] of groups) {
  for (const name of Object.getOwnPropertyNames(obj)) {
    if (legacy.has(name) || name.startsWith('$') || name === '$_') continue;
    if (label === 'Function.prototype' && (name === 'length' || name === 'name' || name === 'prototype')) continue;
    if (label === 'RegExp' && /^[\$&'`+*1-9]$/.test(name)) continue;
    if (label === 'Object' && name === 'length') continue;
    if (label === 'Array' && name === 'length') continue;
    if (label === 'String' && name === 'length') continue;
    if (label === 'Number' && name === 'length') continue;
    if (label === 'BigInt' && name === 'length') continue;
    if (label === 'Symbol' && name === 'length') continue;
    if (label === 'Date' && name === 'length') continue;
    if (label === 'RegExp' && name === 'length') continue;
    if (label === 'Map' && name === 'length') continue;
    if (label === 'Set' && name === 'length') continue;
    if (label === 'Promise' && name === 'length') continue;
    if (label === 'Error' && name === 'length') continue;
    if (label === 'Uint8Array' && name === 'length') continue;
    if (label === 'ArrayBuffer' && name === 'length') continue;
    if (label === 'Iterator' && name === 'length') continue;
    if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(name)) continue;
    lines.push(`const _${idx++} = (${expr}).${name};`);
  }
}
for (const g of [
  'Iterator', 'Float16Array', 'AggregateError', 'WeakRef',
  'FinalizationRegistry', 'DisposableStack', 'AsyncDisposableStack',
  'SuppressedError', 'Intl', 'Temporal',
]) {
  lines.push(`const _g_${g} = ${g};`);
}
console.log(JSON.stringify({ code: lines.join('\n') }));
"#;
    let val = run_node_json(probe);
    let src = val["code"].as_str().expect("generated code string");
    let mut db = RootDatabase::default();
    let file = db.set_file(
        PathBuf::from("/v8_es_surface.js"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, file, CheckOptions::default());
    let missing: Vec<_> = diags
        .iter()
        .filter(|d| matches!(d.code, "property-not-found" | "unresolved-reference"))
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    assert!(
        missing.is_empty(),
        "live V8 ES surface missing {} builtins:\n{}",
        missing.len(),
        missing.join("\n")
    );
}

#[test]
fn live_v8_modern_es_runtime_witness_soundness() {
    let js = r#"
const counts = new Map([[1, 10], [2, 20], [3, 5]]);
const sortedStr = counts.entries().toArray().toSorted(([k1, v1], [k2, v2]) => v2 - v1).map(([k, v]) => `${k}:${v}`).join(',');
const chained = counts.entries().map(([k, v]) => `${k}=${v}`).filter((s) => s.length > 0).take(2).toArray();
const reduced = Iterator.from([1, 2, 3]).drop(1).reduce((a, x) => a + x, 0);
const s1 = new Set([1, 2]);
const s2 = new Set([2, 3]);
const u = s1.union(s2);
const inter = s1.intersection(s2);
const sub = new Set([1]).isSubsetOf(s1);
const m = new Map();
const inserted = m.getOrInsert("k", 42);
const hex = Uint8Array.fromBase64("aGVsbG8=").toHex();
const esc = RegExp.escape("a+b");
const isErr = Error.isError(new RangeError("x"));
const f16 = Math.f16round(1.5);
const rev = [3, 1, 2].toReversed();
const replaced = [1, 2, 3].with(1, 99);
const yr = Temporal.PlainDate.from("2026-01-01").year;
console.log(JSON.stringify({
  sortedStr, chained, reduced, uSize: u.size, iSize: inter.size,
  sub, inserted, hex, esc, isErr, f16, rev, replaced, yr,
}));
"#;
    let mut db = RootDatabase::default();
    let file = db.set_file(
        PathBuf::from("/modern_es.mjs"),
        FileKind::Js,
        js,
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, file, CheckOptions::default());
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| d.severity == lyze_check::Severity::Error)
        .collect();
    assert!(
        errs.is_empty(),
        "unexpected errors on modern ES program: {errs:?}"
    );

    let w_file = SourceFile::new(
        &db,
        PathBuf::from("/modern_es.mjs"),
        FileKind::Js,
        js.into(),
    );
    let unit = JsUnit::Standalone(w_file);
    let hir = unit_hir(&db, unit);
    let sm = unit_source_map(&db, unit);
    let res = infer_unit(&hir, &InferOptions::default());
    let witness = compile_witness_module(1, js, &hir, &sm, &res);
    let manifest_json = witness.manifest_json().expect("serialize manifest");
    let rt_url = format!(
        "file://{}",
        workspace_root()
            .join("tools")
            .join("witness_rt.mjs")
            .display()
    );
    let wrapped = format!(
        "import {rt_url:?};\nglobalThis.__lyzeLoadManifest({manifest_json});\n{}\n",
        witness.instrumented_code
    );
    let report = run_node_json(&wrapped);
    let violations = report["stats"]["violations"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    assert!(
        violations.is_empty(),
        "witness violations on modern ES program: {violations:?}"
    );
}

#[test]
fn live_v8_builtin_exception_truth_table_parity() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "const x = (1.5).toFixed(-1);",
            "RangeError",
            "always-throws",
        ),
        ("const x = (1.5).toFixed(NaN);", "", "ok"),
        ("const x = (1.5).toExponential(2);", "", "ok"),
        (
            "const x = (1.5).toExponential(101);",
            "RangeError",
            "always-throws",
        ),
        (
            "const x = (1.5).toPrecision(0);",
            "RangeError",
            "always-throws",
        ),
        (
            "const x = (1.5).toString(37);",
            "RangeError",
            "always-throws",
        ),
        (
            "const x = BigInt('not-a-num');",
            "SyntaxError",
            "always-throws",
        ),
        (
            "const x = BigInt.asIntN(-1, 5n);",
            "RangeError",
            "always-throws",
        ),
        (
            "const x = String.fromCodePoint(-1);",
            "RangeError",
            "always-throws",
        ),
        ("const x = String.fromCodePoint(65);", "", "ok"),
        ("const x = 'ab'.repeat(3);", "", "ok"),
        ("const x = 'ab'.repeat(-1);", "RangeError", "always-throws"),
        ("const x = 'ab'.normalize('NFC');", "", "ok"),
        (
            "const x = 'ab'.normalize('BAD');",
            "RangeError",
            "always-throws",
        ),
        ("const x = new Array(-1);", "RangeError", "always-throws"),
        (
            "const x = new ArrayBuffer(-1);",
            "RangeError",
            "always-throws",
        ),
        ("const x = new ArrayBuffer(16);", "", "ok"),
        (
            "const x = new Uint8Array(-1);",
            "RangeError",
            "always-throws",
        ),
        (
            "const x = [1, 2].with(5, 9);",
            "RangeError",
            "always-throws",
        ),
        (
            "const x = Iterator.from([1, 2]).take(-1);",
            "RangeError",
            "always-throws",
        ),
        ("const x = Iterator.from([1, 2]).take(Infinity);", "", "ok"),
        ("const x = Iterator.from([1, 2]).drop(1);", "", "ok"),
        ("const x = Uint8Array.fromBase64('aGVsbG8=');", "", "ok"),
        (
            "const x = Uint8Array.fromBase64('!!!');",
            "SyntaxError",
            "always-throws",
        ),
        ("const x = Uint8Array.fromHex('deadbeef');", "", "ok"),
        (
            "const x = Uint8Array.fromHex('zz');",
            "SyntaxError",
            "always-throws",
        ),
        (
            "const x = JSON.parse('{bad}');",
            "SyntaxError",
            "always-throws",
        ),
        (
            "const x = JSON.rawJSON('{}');",
            "SyntaxError",
            "always-throws",
        ),
        (
            "const x = JSON.stringify(1n);",
            "TypeError",
            "always-throws",
        ),
        (
            "const x = structuredClone(() => 1);",
            "DataCloneError",
            "always-throws",
        ),
        ("const x = decodeURI('%GG');", "URIError", "always-throws"),
        (
            "const x = new URL('not a url');",
            "TypeError",
            "always-throws",
        ),
        (
            "const x = new RegExp('[', 'g');",
            "SyntaxError",
            "always-throws",
        ),
        (
            "const x = btoa('\\u0100');",
            "InvalidCharacterError",
            "always-throws",
        ),
        (
            "const x = new Intl.NumberFormat('$$bad$$');",
            "RangeError",
            "always-throws",
        ),
    ];
    for &(stmt, expected_err, expected_kind) in cases {
        let mut db = RootDatabase::default();
        let file = db.set_file(
            PathBuf::from("/exc_case.js"),
            FileKind::Js,
            stmt,
            Durability::LOW,
        );
        let diags = check_file_with_options(&db, file, CheckOptions::default());
        match expected_kind {
            "always-throws" => {
                assert!(
                    diags
                        .iter()
                        .any(|d| d.code == "always-throws" && d.message.contains(expected_err)),
                    "expected always-throws({expected_err}) for `{stmt}`, got: {diags:?}"
                );
            }
            "ok" => {
                let errs: Vec<_> = diags
                    .iter()
                    .filter(|d| d.severity == lyze_check::Severity::Error)
                    .collect();
                assert!(
                    errs.is_empty(),
                    "expected 0 errors for valid `{stmt}`, got: {errs:?}"
                );
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn redteam_round1_all_11_fixes_regression() {
    let check_src = |src: &str| {
        let mut db = RootDatabase::default();
        let file = db.set_file(
            PathBuf::from("/rt1_regress.mjs"),
            FileKind::Js,
            src,
            Durability::LOW,
        );
        check_file_with_options(&db, file, CheckOptions::default())
    };

    let d1 =
        check_src("const out = Iterator.from([1, 2, 3]).drop(1).toArray(); out[0].toUpperCase();");
    assert!(
        d1.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "Gap #1 failed: {d1:?}"
    );

    let d2 = check_src(
        "const counts = new Map([[1, 2]]); const r = counts.entries().reduce((a, b) => a); void r;",
    );
    assert!(
        d2.iter()
            .any(|d| d.code == "may-throw" && d.message.contains("TypeError")),
        "Gap #2 failed: {d2:?}"
    );

    let d3 = check_src(
        "const a = JSON.rawJSON('123'); const b = structuredClone({ a: 1 }); void a; void b;",
    );
    assert!(
        !d3.iter().any(|d| d.code == "may-throw"),
        "Gaps #3/#4 false positive may-throw: {d3:?}"
    );

    let d4 = check_src("const x = decodeURI('%FF'); void x;");
    assert!(
        d4.iter()
            .any(|d| d.code == "always-throws" && d.message.contains("URIError")),
        "Gap #3/%FF UTF-8 URIError failed: {d4:?}"
    );

    let d5 = check_src(
        "export function takeN(it, n) { return it.take(n).toArray(); } const z = takeN([1, 2].values(), -1); void z;",
    );
    assert!(
        d5.iter()
            .any(|d| d.code == "always-throws" && d.message.contains("RangeError")),
        "Gap #5 takeN(-1) failed: {d5:?}"
    );

    let d6 = check_src("const m = new Map(); m.getOrInsert('k', 123).toUpperCase();");
    assert!(
        d6.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "Gap #6 getOrInsert failed: {d6:?}"
    );

    let d7 = check_src("const m = new Map(); m.getOrInsertComputed('k', () => 123).toUpperCase();");
    assert!(
        d7.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "Gap #7 getOrInsertComputed failed: {d7:?}"
    );

    let d8 = check_src("const p = Promise.try(() => 42); p.then(v => v.toUpperCase());");
    assert!(
        d8.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "Gap #8 Promise.try failed: {d8:?}"
    );

    let d11 = check_src("const ctx = new AudioContext(); void ctx.setSinkId('default');");
    assert!(
        d11.iter().all(|d| d.code != "property-not-found"),
        "Gap #11 AudioContext.setSinkId failed: {d11:?}"
    );

    let mut db = RootDatabase::default();
    let file = db.set_file(
        PathBuf::from("/rt1_hover.js"),
        FileKind::Js,
        "function g(n) { const it = [1, 2].values(); it.take(n); }",
        Durability::LOW,
    );
    let hov = lyze_ide::hover(&db, file, 48).expect("hover on take");
    assert!(
        hov.contents.contains("RangeError"),
        "Gap #2 hover RangeError missing: {}",
        hov.contents
    );
}

#[test]
fn redteam_round2_all_5_fixes_regression() {
    let check_src = |src: &str| {
        let mut db = RootDatabase::default();
        let file = db.set_file(
            PathBuf::from("/rt2_regress.mjs"),
            FileKind::Js,
            src,
            Durability::LOW,
        );
        check_file_with_options(&db, file, CheckOptions::default())
    };

    let mut db = RootDatabase::default();
    let f_safe = db.set_file(
        PathBuf::from("/rt2_safe_take.mjs"),
        FileKind::Js,
        "export function safeTake(it, n) { if (n < 0 || Number.isNaN(n)) return []; return it.take(n).toArray(); }",
        Durability::LOW,
    );
    let hov_safe = lyze_ide::hover(&db, f_safe, 16).expect("hover safeTake");
    assert!(
        !hov_safe.contents.contains("RangeError"),
        "safeTake should discharge RangeError, got:\n{}",
        hov_safe.contents
    );

    let d_uri = check_src("const s = decodeURIComponent('%E2%9C%93'); void s;");
    assert!(
        d_uri.iter().all(|d| d.code != "may-throw"),
        "decodeURIComponent('%E2%9C%93') false-positive may-throw: {d_uri:?}"
    );

    let d_mg = check_src(
        "const g = Map.groupBy(['a', 'bb'], x => x.length); void g.get(2)?.[0].toFixed(2);",
    );
    assert!(
        d_mg.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toFixed")),
        "Map.groupBy optional chain toFixed not caught: {d_mg:?}"
    );

    let d_og = check_src(
        "const og = Object.groupBy([1, 2], x => x > 1 ? 'hi' : 'lo'); void og['hi']?.[0].toUpperCase();",
    );
    assert!(
        d_og.iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "Object.groupBy optional chain toUpperCase not caught: {d_og:?}"
    );

    let mut db_idb = RootDatabase::default();
    let f_idb = db_idb.set_file(
        PathBuf::from("/rt2_idb.js"),
        FileKind::Js,
        "function f(/** @type {IDBObjectStore} */ store) { store.put(1); }",
        Durability::LOW,
    );
    let hov_idb = lyze_ide::hover(&db_idb, f_idb, 58).expect("hover IDBObjectStore.put");
    assert!(
        !hov_idb.contents.contains("any /* unresolved */"),
        "IDBObjectStore.put leaked unresolved any:\n{}",
        hov_idb.contents
    );

    let d_url_ok = check_src("export const u = new URL('https://example.com');");
    assert!(
        d_url_ok.is_empty(),
        "valid new URL literal should emit 0 diagnostics: {d_url_ok:?}"
    );
    let d_url_base_ok = check_src("export const u = new URL('/path', 'https://example.com');");
    assert!(
        d_url_base_ok.is_empty(),
        "valid 2-arg new URL literal should emit 0 diagnostics: {d_url_base_ok:?}"
    );
    let d_re_ok = check_src("export const r = new RegExp('^a+$', 'g');");
    assert!(
        d_re_ok.is_empty(),
        "valid new RegExp literal should emit 0 diagnostics: {d_re_ok:?}"
    );
    let d_url_bad = check_src("export const bad = new URL('not a url');");
    assert!(
        d_url_bad
            .iter()
            .any(|d| d.code == "always-throws" && d.message.contains("TypeError")),
        "bad new URL should emit always-throws(TypeError): {d_url_bad:?}"
    );
    let d_url_dyn = check_src("const s = globalThis.s; export const u = new URL(s);");
    assert!(
        d_url_dyn
            .iter()
            .any(|d| d.code == "may-throw" && d.message.contains("TypeError")),
        "dynamic new URL should emit may-throw(TypeError): {d_url_dyn:?}"
    );
}
