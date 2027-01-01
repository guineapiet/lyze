use std::path::PathBuf;

use lyze_check::{
    CheckOptions, Diagnostic, Severity, check_file_with_options_and_stats, explain_file,
};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_single(
    path: &str,
    kind: FileKind,
    src: &str,
    opts: CheckOptions,
) -> (Vec<Diagnostic>, lyze_types::EpistemicStats) {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    check_file_with_options_and_stats(&db, file, opts)
}

fn check_project(
    files: &[(&str, FileKind, &str)],
    entry: &str,
    opts: CheckOptions,
) -> (Vec<Diagnostic>, lyze_types::EpistemicStats) {
    let mut db = RootDatabase::default();
    let mut entry_file = None;
    for &(path, kind, src) in files {
        let sf = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
        if path == entry {
            entry_file = Some(sf);
        }
    }
    let sf = entry_file.expect("entry file must be present");
    check_file_with_options_and_stats(&db, sf, opts)
}

fn explain_type_at(path: &str, kind: FileKind, src: &str, line: u32, col: u32) -> String {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    let report = explain_file(&db, file, Some((line, col)), CheckOptions::default());
    report.point.map(|p| p.flow_type).unwrap_or_default()
}

fn errors_of(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn interaction_01_weakmap_weakset_inside_template_fn() {
    let src_ok = "\
const metaMap = new WeakMap();
const seen = new WeakSet();
/** @template T
 * @param {T} target
 * @param {string} label
 */
export function tag(target, label) {
  if (target && typeof target === 'object') {
    metaMap.set(target, label);
    seen.add(target);
    return metaMap.get(target);
  }
  return undefined;
}
const obj = { id: 1 };
void tag(obj, 'alpha');
";
    let (diags, stats) = check_single("/i01.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(errors_of(&diags).is_empty(), "got: {diags:?}");
    assert_eq!(stats.any, 0);
    let map_ty = explain_type_at("/i01.mjs", FileKind::Js, src_ok, 1, 7);
    assert!(
        map_ty.contains("WeakMap"),
        "expected WeakMap flow_type, got: {map_ty}"
    );
    let set_ty = explain_type_at("/i01.mjs", FileKind::Js, src_ok, 2, 7);
    assert!(
        set_ty.contains("WeakSet"),
        "expected WeakSet flow_type, got: {set_ty}"
    );

    let src_bad = "\
const metaMap = new WeakMap();
const seen = new WeakSet();
metaMap.set('bad', 1);
seen.add('bad');
";
    let (bad_diags, bad_stats) = check_single(
        "/i01_bad.mjs",
        FileKind::Js,
        src_bad,
        CheckOptions::default(),
    );
    assert_eq!(bad_stats.any, 0);
    assert!(
        errors_of(&bad_diags).len() >= 2,
        "primitive keys must fail on WeakMap.set and WeakSet.add, got: {bad_diags:?}"
    );
}

#[test]
fn interaction_02_yield_star_delegation_into_iterator_pipeline() {
    let src_ok = "\
function* base(n) {
  for (let i = 0; i < n; i++) {
    yield i;
  }
}
export function delegated(n) {
  yield* base(n);
}
function* deleg(n) {
  yield* base(n);
}
const out = deleg(10).filter(x => x % 2 === 0).map(x => x * x).drop(1).take(3).toArray();
const first = out[0];
void first;
";
    let fixed_ok = src_ok.replace("export function delegated", "export function* delegated");
    let (diags, stats) = check_single("/i02.mjs", FileKind::Js, &fixed_ok, CheckOptions::default());
    assert!(errors_of(&diags).is_empty(), "got: {diags:?}");
    assert_eq!(stats.any, 0);
    let deleg_ty = explain_type_at("/i02.mjs", FileKind::Js, &fixed_ok, 6, 18);
    assert!(
        deleg_ty.contains("IterableIterator"),
        "expected IterableIterator in delegated signature, got: {deleg_ty}"
    );

    let src_bad_method = "\
function* base() { yield 1; yield 2; }
function* deleg() { yield* base(); }
void deleg().map(x => x.badMethod()).toArray();
";
    let (bad_m, _) = check_single(
        "/i02_bad_m.mjs",
        FileKind::Js,
        src_bad_method,
        CheckOptions::default(),
    );
    assert!(
        bad_m
            .iter()
            .any(|d| d.code == "property-not-found" && d.message.contains("badMethod")),
        "expected property-not-found on badMethod, got: {bad_m:?}"
    );

    let src_bad_take = "\
function* base() { yield 1; yield 2; }
function* deleg() { yield* base(); }
void deleg().take(-1).toArray();
";
    let (bad_t, _) = check_single(
        "/i02_bad_t.mjs",
        FileKind::Js,
        src_bad_take,
        CheckOptions::default(),
    );
    assert!(
        bad_t
            .iter()
            .any(|d| d.code == "always-throws" && d.message.contains("RangeError")),
        "expected always-throws RangeError on take(-1), got: {bad_t:?}"
    );
}

#[test]
fn interaction_03_return_only_template_async_generator_and_rpc_call() {
    let dts_src = "\
export declare class RpcClient {
  call<R>(method: string): Promise<R>;
  subscribe<T>(topic: string): AsyncGenerator<T>;
}
";
    let src_ok = "\
import { RpcClient } from './rpc.js';
/** @param {(() => Promise<unknown>) | Promise<unknown>} target */
function rejects(target) { void target; }
const client = new RpcClient();
export async function run() {
  for await (const evt of client.subscribe('ticks')) {
    void evt;
  }
  rejects(() => client.call('users.get'));
}
";
    let (def_diags, def_stats) = check_project(
        &[
            ("/rpc.d.ts", FileKind::Dts, dts_src),
            ("/i03.mjs", FileKind::Js, src_ok),
        ],
        "/i03.mjs",
        CheckOptions::default(),
    );
    assert!(
        errors_of(&def_diags).is_empty(),
        "default mode should pass, got: {def_diags:?}"
    );
    assert_eq!(def_stats.any, 0);

    let strict_opts = CheckOptions {
        strict: true,
        ..CheckOptions::default()
    };
    let (strict_diags, strict_stats) = check_project(
        &[
            ("/rpc.d.ts", FileKind::Dts, dts_src),
            ("/i03.mjs", FileKind::Js, src_ok),
        ],
        "/i03.mjs",
        strict_opts,
    );
    assert!(
        errors_of(&strict_diags).is_empty(),
        "strict mode should accept () => client.call(...), got: {strict_diags:?}"
    );
    assert_eq!(strict_stats.any, 0);

    let src_bad = "\
/** @param {(() => Promise<unknown>) | Promise<unknown>} target */
function rejects(target) { void target; }
rejects(() => 123);
";
    let (bad_diags, _) = check_single("/i03_bad.mjs", FileKind::Js, src_bad, strict_opts);
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "expected type-mismatch for non-Promise callback, got: {bad_diags:?}"
    );
}

#[test]
fn interaction_04_object_param_required_vs_nullish_optional_props() {
    let src_ok = "\
export function encodeFrame(frame) {
  const id = frame.streamId * 2;
  const flags = frame.flags ?? 0;
  return { id, flags };
}
const ok1 = encodeFrame({ streamId: 1 });
const ok2 = encodeFrame({ streamId: 2, flags: 4 });
void ok1; void ok2;
";
    let (diags, stats) = check_single("/i04.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "omitting nullish-defaulted flags should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);
    let fn_ty = explain_type_at("/i04.mjs", FileKind::Js, src_ok, 1, 17);
    let param_part = fn_ty.split("=>").next().unwrap_or(&fn_ty);
    assert!(
        param_part.contains("streamId: number") && !param_part.contains("flags"),
        "expected required streamId: number without required flags param, got: {fn_ty}"
    );

    let src_bad_type = "\
export function encodeFrame(frame) {
  const id = frame.streamId.toFixed(0);
  const flags = frame.flags ?? 0;
  return { id, flags };
}
void encodeFrame({ streamId: 'wrong' });
";
    let (bad_diags, _) = check_single(
        "/i04_bad.mjs",
        FileKind::Js,
        src_bad_type,
        CheckOptions::default(),
    );
    assert!(
        bad_diags
            .iter()
            .any(|d| d.code == "type-mismatch" || d.code == "always-throws"),
        "wrong streamId type should fail with type-mismatch or always-throws, got: {bad_diags:?}"
    );

    let src_bad_missing = "\
export function encodeFrame(frame) {
  const id = frame.streamId + 1;
  const flags = frame.flags ?? 0;
  return { id, flags };
}
void encodeFrame({ flags: 1 });
";
    let (miss_diags, _) = check_single(
        "/i04_miss.mjs",
        FileKind::Js,
        src_bad_missing,
        CheckOptions::default(),
    );
    assert!(
        miss_diags.iter().any(|d| d.code == "type-mismatch"),
        "omitting required streamId should fail with type-mismatch, got: {miss_diags:?}"
    );
}

#[test]
fn interaction_05_multi_overload_promisify_exec_file() {
    let src_ok = "\
import { promisify } from 'node:util';
import { execFile } from 'node:child_process';
const execFileAsync = promisify(execFile);
export async function run() {
  const r1 = await execFileAsync('node');
  const r2 = await execFileAsync('node', ['-v']);
  const { stdout, stderr } = await execFileAsync('node', ['-v'], { timeout: 5000 });
  void r1; void r2; void stderr;
  return stdout.trim();
}
";
    let (diags, stats) = check_single("/i05.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "promisify(execFile) 1/2/3-arg arities should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);
    let ret_ty = explain_type_at("/i05.mjs", FileKind::Js, src_ok, 9, 10);
    assert!(
        ret_ty.contains("string"),
        "expected stdout.trim() to be string, got: {ret_ty}"
    );

    let src_bad_call = "\
import { promisify } from 'node:util';
import { execFile } from 'node:child_process';
const execFileAsync = promisify(execFile);
void execFileAsync(12345);
";
    let (bad_call, _) = check_single(
        "/i05_bad1.mjs",
        FileKind::Js,
        src_bad_call,
        CheckOptions::default(),
    );
    assert!(
        bad_call.iter().any(|d| d.code == "type-mismatch"),
        "execFileAsync(12345) should fail with type-mismatch, got: {bad_call:?}"
    );

    let src_bad_prom = "\
import { promisify } from 'node:util';
void promisify(123);
";
    let (bad_prom, _) = check_single(
        "/i05_bad2.mjs",
        FileKind::Js,
        src_bad_prom,
        CheckOptions::default(),
    );
    assert!(
        bad_prom.iter().any(|d| d.code == "type-mismatch"),
        "promisify(123) should fail with type-mismatch, got: {bad_prom:?}"
    );
}

#[test]
fn interaction_06_single_line_jsdoc_equivalence_and_skolem() {
    let box_src = "/** @typedef {{ label: string }} Box */\nexport const ok = true;\n";
    let single_ok = "\
/** @param {import('./box.js').Box} b @returns {string} */
export function readLabel(b) { return b.label; }
/** @template T @param {T} x @returns {T} */
export function identity(x) { return x; }
const lbl = readLabel({ label: 'hi' });
const num = identity(42);
void lbl.toUpperCase();
void num.toFixed(1);
";
    let (diags, stats) = check_project(
        &[
            ("/box.js", FileKind::Js, box_src),
            ("/use.mjs", FileKind::Js, single_ok),
        ],
        "/use.mjs",
        CheckOptions::default(),
    );
    assert!(errors_of(&diags).is_empty(), "got: {diags:?}");
    assert_eq!(stats.any, 0);

    let id_sig = explain_type_at("/id.mjs", FileKind::Js, single_ok, 4, 17);
    assert!(
        id_sig.contains("T1") && id_sig.contains("=> T1"),
        "expected polymorphic identity signature, got: {id_sig}"
    );

    let bad_cases = [
        (
            "/** @template T @param {(x: T) => T} fn @returns {T} */\nexport function bad(fn) { return fn(123); }\n",
            "type-mismatch",
        ),
        (
            "/** @template T @param {T} x @returns {T} */\nexport function badArr(x) { return []; }\n",
            "type-mismatch",
        ),
        (
            "/** @template T @param {T} x @returns {T} */\nexport function badObj(x) { return {}; }\n",
            "type-mismatch",
        ),
    ];
    for (src, code) in bad_cases {
        let (bd, _) = check_single("/i06_bad.mjs", FileKind::Js, src, CheckOptions::default());
        assert!(
            bd.iter().any(|d| d.code == code),
            "expected {code} for `{src}`, got: {bd:?}"
        );
    }
}

#[test]
fn interaction_07_hof_polymorphic_combinators() {
    let src_ok = "\
export function compose(f, g) {
  return (x) => f(g(x));
}
export function pipe2(v, f, g) {
  return g(f(v));
}
export function mapPair(p, fn) {
  return { first: fn(p.first), second: p.second };
}
const piped = pipe2('hi', s => s.length, n => n * 10);
const pair = mapPair({ first: 42, second: 'ok' }, n => n * 2);
const composed = compose(n => n * 2, s => s.length);
void piped;
void pair.first;
void pair.second;
void composed;
";
    let (diags, stats) = check_single("/i07.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(errors_of(&diags).is_empty(), "got: {diags:?}");
    assert_eq!(stats.any, 0);

    let comp_sig = explain_type_at("/i07.mjs", FileKind::Js, src_ok, 1, 17);
    assert_eq!(
        comp_sig, "(f: (arg0: T1) => T2, g: (arg0: T3) => T1) => (x: T3) => T2",
        "unexpected compose signature: {comp_sig}"
    );
    let pipe_sig = explain_type_at("/i07.mjs", FileKind::Js, src_ok, 4, 17);
    assert!(
        pipe_sig.contains("T1") && pipe_sig.contains("T2") && pipe_sig.contains("T3"),
        "expected T1..T3 in pipe2 signature, got: {pipe_sig}"
    );
    let pair_sig = explain_type_at("/i07.mjs", FileKind::Js, src_ok, 7, 17);
    assert!(
        pair_sig.contains("T1") && !pair_sig.contains("never"),
        "expected generalized mapPair without never, got: {pair_sig}"
    );

    let src_bad = "\
export function pipe2(v, f, g) {
  return g(f(v));
}
void pipe2('hi', s => s.length, n => n.toUpperCase());
";
    let (bad_diags, _) = check_single(
        "/i07_bad.mjs",
        FileKind::Js,
        src_bad,
        CheckOptions::default(),
    );
    assert!(
        bad_diags
            .iter()
            .any(|d| d.code == "property-not-found" || d.code == "type-mismatch"),
        "expected downstream mismatch on number.toUpperCase, got: {bad_diags:?}"
    );

    let compose_ok_obj = "\
function compose(f, g) { return (x) => g(f(x)); }
const fn1 = compose((s) => s.length, (k) => k.toUpperCase());
export const r1 = fn1({ length: 'ok' });
const fn2 = compose((s) => s.length, (k) => k * 2);
export const r2 = fn2('lyze').toFixed(1);
";
    let (cok_diags, cok_stats) = check_single(
        "/i07_cok.mjs",
        FileKind::Js,
        compose_ok_obj,
        CheckOptions::default(),
    );
    assert!(
        errors_of(&cok_diags).is_empty(),
        "valid compose row-projection calls should pass, got: {cok_diags:?}"
    );
    assert_eq!(cok_stats.any, 0);

    let compose_bad = "\
function compose(f, g) { return (x) => g(f(x)); }
const fn = compose((s) => s.length, (k) => k.toUpperCase());
export const r = fn('lyze');
";
    let (cbad_diags, _) = check_single(
        "/i07_cbad.mjs",
        FileKind::Js,
        compose_bad,
        CheckOptions::default(),
    );
    assert!(
        cbad_diags.iter().any(|d| d.code == "type-mismatch"),
        "compose((s) => s.length, (k) => k.toUpperCase())('lyze') must fail, got: {cbad_diags:?}"
    );
}

#[test]
fn interaction_08_cjs_define_property_readonly_imported_into_esm() {
    let cjs_src = "\
function Matcher(p) {
  Object.defineProperty(this, 'pattern', { value: p, writable: false });
}
module.exports = { Matcher };
";
    let esm_ok = "\
import { Matcher } from './matcher.cjs';
export function inspect(val) {
  if (val instanceof Matcher) {
    return val.pattern.toUpperCase();
  }
  return '';
}
const m = new Matcher('/abc');
void inspect(m);
";
    let (ok_diags, ok_stats) = check_project(
        &[
            ("/matcher.cjs", FileKind::Js, cjs_src),
            ("/use.mjs", FileKind::Js, esm_ok),
        ],
        "/use.mjs",
        CheckOptions::default(),
    );
    assert!(
        errors_of(&ok_diags).is_empty(),
        "CJS readonly property read via ESM instanceof should pass, got: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let esm_bad = "\
import { Matcher } from './matcher.cjs';
const m = new Matcher('/abc');
m.pattern = '/x';
";
    let (bad_diags, _) = check_project(
        &[
            ("/matcher.cjs", FileKind::Js, cjs_src),
            ("/use_bad.mjs", FileKind::Js, esm_bad),
        ],
        "/use_bad.mjs",
        CheckOptions::default(),
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "readonly-assign"),
        "writing readonly CJS property should emit readonly-assign, got: {bad_diags:?}"
    );
}

#[test]
fn interaction_09_html_importmap_transitive_range_discharge_and_throw() {
    let helper_src = "\
export function takeN(items, n) {
  return items.values().take(n).toArray();
}
export function safeTake(items, n) {
  if (n < 0 || Number.isNaN(n)) return [];
  return items.values().take(n).toArray();
}
";
    let html_ok = "\
<!doctype html>
<html>
<head>
<script type=\"importmap\">
{ \"imports\": { \"helper\": \"./helper.mjs\" } }
</script>
</head>
<body>
<script type=\"module\">
import { takeN, safeTake } from 'helper';
const a = takeN([1, 2, 3], 2);
const b = safeTake([1, 2, 3], 1);
void a; void b;
</script>
</body>
</html>
";
    let (ok_diags, ok_stats) = check_project(
        &[
            ("/helper.mjs", FileKind::Js, helper_src),
            ("/index.html", FileKind::Html, html_ok),
        ],
        "/index.html",
        CheckOptions::default(),
    );
    assert!(
        errors_of(&ok_diags).is_empty(),
        "valid importmap HTML module takeN/safeTake should pass, got: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let html_bad = "\
<!doctype html>
<html>
<head>
<script type=\"importmap\">
{ \"imports\": { \"helper\": \"./helper.mjs\" } }
</script>
</head>
<body>
<script type=\"module\">
import { takeN } from 'helper';
void takeN([1, 2, 3], -1);
</script>
</body>
</html>
";
    let (bad_diags, _) = check_project(
        &[
            ("/helper.mjs", FileKind::Js, helper_src),
            ("/bad.html", FileKind::Html, html_bad),
        ],
        "/bad.html",
        CheckOptions::default(),
    );
    assert!(
        bad_diags
            .iter()
            .any(|d| d.code == "always-throws" && d.message.contains("RangeError")),
        "expected always-throws RangeError for takeN(..., -1) in HTML module, got: {bad_diags:?}"
    );
}

#[test]
fn interaction_10_array_and_readonly_array_structural_and_groupby() {
    let src_ok = "\
/** @param {ReadonlyArray<{ kind: string, val: number }>} metrics */
export function groupMetrics(metrics) {
  const byMap = Map.groupBy(metrics, m => m.kind);
  const byObj = Object.groupBy(metrics, m => m.kind);
  return { byMap, byObj };
}
/** @param {{ values: () => IterableIterator<number>, [Symbol.iterator]: () => IterableIterator<number> }} seq */
function consume(seq) {
  return seq.values().toArray();
}
const out = consume([1, 2, 3]);
void out;
void groupMetrics([{ kind: 'a', val: 1 }]);
";
    let (diags, stats) = check_single("/i10.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "ReadonlyArray groupBy and Array structural iterable demand should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let src_bad = "\
/** @param {ReadonlyArray<number>} xs */
function mutate(xs) {
  xs.push(1);
}
void mutate;
";
    let (bad_diags, _) = check_single(
        "/i10_bad.mjs",
        FileKind::Js,
        src_bad,
        CheckOptions::default(),
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "property-not-found"),
        "ReadonlyArray.push must fail with property-not-found, got: {bad_diags:?}"
    );
}

#[test]
fn interaction_11_outer_template_run_once_and_skolem_rigidity() {
    let src_ok = "\
/** @template T @param {(prev?: T) => T} fn @returns {T} */
export function runOnce(fn) {
  let v = undefined;
  const next = fn(v);
  return next;
}
const n = runOnce((prev) => (prev ?? 0) + 1);
void n;
";
    let (diags, stats) = check_single("/i11.mjs", FileKind::Js, src_ok, CheckOptions::default());
    assert!(
        errors_of(&diags).is_empty(),
        "runOnce with outer @template T should pass, got: {diags:?}"
    );
    assert_eq!(stats.any, 0);

    let src_bad = "\
/** @template T @param {(x: T) => T} fn @returns {T} */
export function badSkolem(fn) {
  return fn(42);
}
";
    let (bad_diags, _) = check_single(
        "/i11_bad.mjs",
        FileKind::Js,
        src_bad,
        CheckOptions::default(),
    );
    assert!(
        bad_diags.iter().any(|d| d.code == "type-mismatch"),
        "badSkolem should reject fn(42) against rigid outer T1, got: {bad_diags:?}"
    );
}
