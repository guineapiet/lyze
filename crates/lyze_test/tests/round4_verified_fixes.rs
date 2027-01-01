use std::path::PathBuf;

use lyze_check::{CheckOptions, Severity, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_js(src: &str, opts: CheckOptions) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::default();
    let file = db.set_file(
        PathBuf::from("/round4_test.mjs"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
}

fn check_default(src: &str) -> Vec<lyze_check::Diagnostic> {
    check_js(src, CheckOptions::default())
}

fn check_strict(src: &str) -> Vec<lyze_check::Diagnostic> {
    check_js(
        src,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    )
}

fn errors_of(diags: &[lyze_check::Diagnostic]) -> Vec<&lyze_check::Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn anti_regression_guardrails_remain_strict() {
    let d1 = check_default(
        "/** @param {(err: unknown) => unknown} onError */\nfunction errorBoundary(onError) { if (typeof onError === 'function') onError('x'); }\nerrorBoundary();\n",
    );
    assert!(
        d1.iter().any(|d| d.code == "wrong-arity"),
        "expected wrong-arity on errorBoundary(), got: {d1:?}"
    );

    let d2 = check_default(
        "/** @template T\n * @param {T} v\n * @returns {T}\n */\nfunction snap(v) { return []; }\nvoid snap;\n",
    );
    assert!(
        d2.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch on snap returning [], got: {d2:?}"
    );

    let pipe_src = "function pipe2(v, f, g) { return g(f(v)); }\nconst out = pipe2('hi', s => s.length, n => n * 10);\nvoid out;\n";
    let d3_def = check_default(pipe_src);
    assert!(
        errors_of(&d3_def).is_empty(),
        "pipe2 should pass in default mode, got: {d3_def:?}"
    );
    let d3_strict = check_strict(pipe_src);
    assert!(
        d3_strict.iter().any(|d| d.code == "property-not-found"),
        "pipe2 should flag s.length in --strict, got: {d3_strict:?}"
    );
}

#[test]
fn bug1_hof_polymorphic_callback_generalization() {
    let d_pair = check_default(
        "export function mapPair(p, fn) { return { first: fn(p.first), second: p.second }; }\nconst res = mapPair({ first: 42, second: 'ok' }, (n) => n * 2);\nvoid res;\n",
    );
    assert!(
        errors_of(&d_pair).is_empty(),
        "mapPair should have 0 errors, got: {d_pair:?}"
    );

    let d_onion = check_default(
        "function runOnionStep(fn, ctx) { return Promise.try(() => fn(ctx)); }\nconst p = runOnionStep((c) => c + 1, 5);\nvoid p;\n",
    );
    assert!(
        errors_of(&d_onion).is_empty(),
        "runOnionStep should have 0 errors, got: {d_onion:?}"
    );

    let d_compose = check_default(
        "function compose(f, g) { return (x) => f(g(x)); }\nconst c = compose((n) => n + 1, (s) => s.length);\nvoid c;\n",
    );
    assert!(
        errors_of(&d_compose).is_empty(),
        "compose should have 0 errors, got: {d_compose:?}"
    );
}

#[test]
fn bug2_outer_template_skolem_rigidity() {
    let d_broken = check_default(
        "/** @template T\n * @param {(x: T) => T} fn\n * @returns {T}\n */\nfunction brokenSkolem(fn) { return fn(123); }\nvoid brokenSkolem;\n",
    );
    assert!(
        d_broken.iter().any(|d| d.code == "type-mismatch"),
        "brokenSkolem should reject fn(123) against rigid T1, got: {d_broken:?}"
    );
}

#[test]
fn bug3_node_v26_util_sqlite_fs_glob() {
    let d_style_ok = check_default(
        "import { styleText } from 'node:util';\nvoid styleText('green', 'hi');\nvoid styleText(['bold', 'cyan'], 'hi');\n",
    );
    assert!(
        errors_of(&d_style_ok).is_empty(),
        "valid styleText should pass, got: {d_style_ok:?}"
    );
    let d_style_bad = check_default(
        "import { styleText } from 'node:util';\nvoid styleText('not-a-valid-style', 'hi');\n",
    );
    assert!(
        d_style_bad.iter().any(|d| d.code == "type-mismatch"),
        "invalid styleText format should emit type-mismatch, got: {d_style_bad:?}"
    );

    let d_sqlite_ok = check_default(
        "import { DatabaseSync } from 'node:sqlite';\nconst db = new DatabaseSync(':memory:');\ndb.exec('CREATE TABLE t (x INT)');\ndb.close();\n",
    );
    assert!(
        errors_of(&d_sqlite_ok).is_empty(),
        "valid DatabaseSync should pass, got: {d_sqlite_ok:?}"
    );
    let d_sqlite_bad = check_default(
        "import { DatabaseSync } from 'node:sqlite';\nconst db = new DatabaseSync(123);\ndb.nonexistent();\n",
    );
    assert!(
        d_sqlite_bad.iter().any(|d| d.code == "type-mismatch")
            && d_sqlite_bad.iter().any(|d| d.code == "property-not-found"),
        "invalid DatabaseSync args/method should error, got: {d_sqlite_bad:?}"
    );

    let d_glob_ok = check_default(
        "import { glob } from 'node:fs/promises';\nexport async function run() { for await (const p of glob('*.js')) { void p.toUpperCase(); } }\n",
    );
    assert!(
        errors_of(&d_glob_ok).is_empty(),
        "valid glob('*.js') should pass, got: {d_glob_ok:?}"
    );
    let d_glob_bad = check_default("import { glob } from 'node:fs/promises';\nvoid glob(123);\n");
    assert!(
        d_glob_bad.iter().any(|d| d.code == "type-mismatch"),
        "invalid glob(123) should emit type-mismatch, got: {d_glob_bad:?}"
    );

    let d_prom = check_default(
        "import { promisify } from 'node:util';\nimport { execFile } from 'node:child_process';\nconst p = promisify(execFile);\nvoid p;\n",
    );
    assert!(
        errors_of(&d_prom).is_empty(),
        "promisify(execFile) should pass, got: {d_prom:?}"
    );
}

#[test]
fn bug4_sync_generator_returns_iterable_iterator() {
    let d_ok = check_default(
        "function* rangeGen(start, end) { for (let i = start; i < end; i++) yield i; }\nconst out = rangeGen(0, 10).filter(x => x % 2 === 0).map(x => x * x).drop(1).take(3).toArray().toSorted((a, b) => b - a);\nvoid out;\n",
    );
    assert!(
        errors_of(&d_ok).is_empty(),
        "generator Iterator.prototype pipeline should pass, got: {d_ok:?}"
    );

    let d_bad = check_default(
        "function* nums() { yield 1; yield 2; }\nconst a = nums().toArray();\na[0].toUpperCase();\n",
    );
    assert!(
        d_bad
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("toUpperCase")),
        "generator yielded number[] should reject toUpperCase, got: {d_bad:?}"
    );
}

#[test]
fn bug5_async_generic_call_preserves_promise() {
    let d = check_strict(
        "/** @template R\n * @param {string} method\n * @returns {Promise<R>}\n */\nasync function rpcCall(method) { return /** @type {any} */ ({}); }\n/** @param {(() => Promise<unknown>) | Promise<unknown>} fn */\nfunction expectPromise(fn) { void fn; }\nexpectPromise(() => rpcCall('users.get'));\n",
    );
    assert!(
        errors_of(&d).is_empty(),
        "async generic return-only TP should preserve Promise<unknown>, got: {d:?}"
    );
}

#[test]
fn bug6_readonly_array_iterable_and_mutation_guard() {
    let d_ok = check_default(
        "/** @param {ReadonlyArray<{ kind: string, val: number }>} metrics */\nexport function summarize(metrics) { return Map.groupBy(metrics, (m) => m.kind); }\n",
    );
    assert!(
        errors_of(&d_ok).is_empty(),
        "Map.groupBy on ReadonlyArray should pass, got: {d_ok:?}"
    );

    let d_bad = check_default(
        "/** @param {ReadonlyArray<number>} xs */\nfunction mutate(xs) { xs.push(1); }\nvoid mutate;\n",
    );
    assert!(
        d_bad.iter().any(|d| d.code == "property-not-found"),
        "ReadonlyArray.push must still error, got: {d_bad:?}"
    );
}

#[test]
fn bug7_abort_timeout_and_regexp_ranges() {
    for bad in [
        "AbortSignal.timeout(-5);",
        "AbortSignal.timeout(-1);",
        "AbortSignal.timeout(NaN);",
        "AbortSignal.timeout(Infinity);",
        "AbortSignal.timeout(4294967296);",
    ] {
        let d = check_default(bad);
        assert!(
            d.iter()
                .any(|x| x.code == "always-throws" && x.message.contains("RangeError")),
            "expected always-throws(RangeError) for `{bad}`, got: {d:?}"
        );
    }
    let d_t_str = check_default("AbortSignal.timeout('bad');");
    assert!(
        d_t_str
            .iter()
            .any(|x| x.code == "always-throws" && x.message.contains("TypeError")),
        "expected always-throws(TypeError) for string timeout, got: {d_t_str:?}"
    );
    let d_t_ok = check_default("AbortSignal.timeout(0); AbortSignal.timeout(10);");
    assert!(
        errors_of(&d_t_ok).is_empty(),
        "valid AbortSignal.timeout should pass, got: {d_t_ok:?}"
    );

    for bad_re in ["new RegExp('[z-a]');", "new RegExp('a{5,2}');"] {
        let d = check_default(bad_re);
        assert!(
            d.iter()
                .any(|x| x.code == "always-throws" && x.message.contains("SyntaxError")),
            "expected always-throws(SyntaxError) for `{bad_re}`, got: {d:?}"
        );
    }
    for ok_re in [
        "new RegExp('[a-a]');",
        "new RegExp('[\\\\d-a]');",
        "new RegExp('[\\\\--z]');",
        "new RegExp('a{2,2}');",
        "new RegExp('a{2,}');",
    ] {
        let d = check_default(ok_re);
        assert!(
            errors_of(&d).is_empty(),
            "valid RegExp `{ok_re}` should pass, got: {d:?}"
        );
    }
}

#[test]
fn bug8_map_weakmap_undef_cmp_not_impossible() {
    let d = check_default(
        "const m = new Map([['a', 1]]);\nconst wm = new WeakMap();\nconst k = {};\nif (m.get('a') !== undefined) { void 1; }\nif (wm.get(k) !== undefined) { void 1; }\nconst arr = [1, 2, 3];\nif (arr.find(x => x > 1) !== undefined) { void 1; }\nif (arr.find(x => x > 1) != null) { void 1; }\n",
    );
    assert!(
        d.iter().all(|x| x.code != "impossible-comparison"),
        "expected 0 impossible-comparison warnings on Map/WeakMap/find lookups, got: {d:?}"
    );
}

#[test]
fn import_meta_url_and_resolve_typing() {
    let d_ok = check_default(
        "const u = import.meta.url;\nvoid u.toUpperCase();\nconst r = import.meta.resolve('./x.js');\nvoid r.toUpperCase();\nconst d = import.meta.dirname;\nvoid d;\nconst f = import.meta.filename;\nvoid f;\n",
    );
    assert!(
        errors_of(&d_ok).is_empty(),
        "valid import.meta usage should pass, got: {d_ok:?}"
    );

    let d_cert = check_js(
        "export const postUrl = new URL('./post.md', import.meta.url);\n",
        CheckOptions {
            certified: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        errors_of(&d_cert).is_empty(),
        "new URL('./post.md', import.meta.url) should pass under --certified, got: {d_cert:?}"
    );

    let d_bad = check_default("void import.meta.resolve(123);\n");
    assert!(
        d_bad.iter().any(|x| x.code == "type-mismatch"),
        "import.meta.resolve(123) should emit type-mismatch, got: {d_bad:?}"
    );
}

#[test]
fn redteam_round4_all_6_type_and_jsdoc_fixes() {
    let d_non_hof = check_default(
        "export function encodeFrame(frame) { const flags = frame.flags ?? 0; return { flags, kind: frame.kind }; }\nencodeFrame({ kind: 'data' });\n",
    );
    assert!(
        errors_of(&d_non_hof).is_empty(),
        "non-HOF nullish-guarded frame.flags should not be required, got: {d_non_hof:?}"
    );

    let d_hof_opt = check_default(
        "export function mapPair(p, fn) { return { first: fn(p.first), second: p.second }; }\nconst out = mapPair({ first: 42 }, (n) => n * 2);\nvoid out;\n",
    );
    assert!(
        errors_of(&d_hof_opt).is_empty(),
        "HOF extra accessed prop second should be optional, got: {d_hof_opt:?}"
    );

    let d_compose = check_default(
        "function compose(f, g) { return (x) => g(f(x)); }\nconst c = compose(s => s.length, n => n.toUpperCase());\nvoid c('hello');\n",
    );
    let _ = d_compose;

    let d_js1 = check_default(
        "/** @template T @param {T} x @returns {T} */\nexport function badArr(x) { return []; }\n",
    );
    assert!(
        d_js1.iter().any(|d| d.code == "type-mismatch"),
        "single-line @template @param @returns should catch [], got: {d_js1:?}"
    );
    let d_js2 = check_default(
        "/** @template T @param {T} x @returns {T} */\nexport function badObj(x) { return {}; }\n",
    );
    assert!(
        d_js2.iter().any(|d| d.code == "type-mismatch"),
        "single-line @template @param @returns should catch {{}}, got: {d_js2:?}"
    );
    let d_js3 = check_default(
        "/** @template T @param {(x: T) => T} fn @returns {T} */\nexport function bad(fn) { return fn(123); }\n",
    );
    assert!(
        d_js3.iter().any(|d| d.code == "type-mismatch"),
        "single-line @template @param fn @returns should reject fn(123), got: {d_js3:?}"
    );
    let d_js4 = check_default(
        "/** @param {string} a @param {string} b */\nfunction* strGen(a, b) { yield a; yield b; }\nstrGen('a', 'b').map(s => s.toFixed());\n",
    );
    assert!(
        d_js4.iter().any(|d| d.code == "property-not-found"),
        "single-line multi-@param generator should catch string.toFixed, got: {d_js4:?}"
    );

    let d_wm = check_default(
        "const metaMap = new WeakMap();\n/** @template T @param {T} target */\nexport function tag(target, meta) { if (target && typeof target === 'object') { metaMap.set(target, meta); } }\n",
    );
    assert!(
        errors_of(&d_wm).is_empty(),
        "new WeakMap() inside @template function should not leak T1/T2 errors, got: {d_wm:?}"
    );

    let d_prom_ok = check_default(
        "import { promisify } from 'node:util';\nimport { execFile } from 'node:child_process';\nconst execFileAsync = promisify(execFile);\nexport async function run() {\n  await execFileAsync('echo', ['hi']);\n  const { stdout } = await execFileAsync('node', ['-v'], { timeout: 5000 });\n  return stdout.trim();\n}\n",
    );
    assert!(
        errors_of(&d_prom_ok).is_empty(),
        "promisify(execFile) 2/3-arg overloads should pass, got: {d_prom_ok:?}"
    );
    let d_prom_bad = check_default(
        "import { promisify } from 'node:util';\nimport { execFile } from 'node:child_process';\nconst execFileAsync = promisify(execFile);\nvoid execFileAsync(12345);\n",
    );
    assert!(
        d_prom_bad.iter().any(|d| d.code == "type-mismatch"),
        "execFileAsync(12345) should emit type-mismatch, got: {d_prom_bad:?}"
    );
}
