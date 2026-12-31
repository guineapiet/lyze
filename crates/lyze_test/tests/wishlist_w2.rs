use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_with_opts(path: &str, src: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let kind = if path.ends_with(".html") {
        FileKind::Html
    } else {
        FileKind::Js
    };
    let file = db.set_file(
        PathBuf::from(path),
        kind,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn strict_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn certified_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        strict_throws: true,
        verify_invariants: true,
        certified: true,
    }
}

#[test]
fn generic_ctor_callback_contextual_typing_without_outer_annotation() {
    let ok_src = r#"
/**
 * @template K, V
 * @typedef {(keys: ReadonlyArray<K>) => Promise<ReadonlyArray<V>>} BatchFn
 */
/**
 * @template K, V
 */
export class Loader {
  /**
   * @param {BatchFn<K, V>} fn
   */
  constructor(fn) {
    this.fn = fn;
  }
}
export const loader = new Loader(async (ids) => ids.map((id) => id));
"#;
    let diags = check_with_opts("/loader_ok.js", ok_src, strict_opts());
    assert!(
        diags
            .iter()
            .all(|(c, _)| c != "property-not-found" && c != "type-mismatch"),
        "expected ids.map to work without outer @type: {diags:?}"
    );
}

#[test]
fn generic_ctor_callback_contextual_typing_with_outer_annotation() {
    let ok_src = r#"
/**
 * @template K, V
 * @typedef {(keys: ReadonlyArray<K>) => Promise<ReadonlyArray<V>>} BatchFn
 */
/**
 * @template K, V
 */
export class Loader {
  /**
   * @param {BatchFn<K, V>} fn
   */
  constructor(fn) {
    this.fn = fn;
  }
}
/** @type {Loader<{ id: number }, string>} */
export const loader = new Loader(async (keys) => keys.map((k) => String(k.id)));
"#;
    let diags = check_with_opts("/loader_ann_ok.js", ok_src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected 0 errors with outer @type: {diags:?}"
    );

    let bad_src = r#"
/**
 * @template K, V
 * @typedef {(keys: ReadonlyArray<K>) => Promise<ReadonlyArray<V>>} BatchFn
 */
/**
 * @template K, V
 */
export class Loader {
  /**
   * @param {BatchFn<K, V>} fn
   */
  constructor(fn) {
    this.fn = fn;
  }
}
/** @type {Loader<{ id: number }, string>} */
export const loader = new Loader(async (keys) => keys.map((k) => k.missingProp));
"#;
    let bad_diags = check_with_opts("/loader_ann_bad.js", bad_src, strict_opts());
    assert!(
        bad_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on k.missingProp: {bad_diags:?}"
    );
}

#[test]
fn promise_new_direct_and_waiter_queue_resolution_in_strict() {
    let ok_src = r#"
export async function directResolve() {
  const n = await new Promise((resolve) => {
    resolve({ value: 42, done: false });
  });
  return n.done ? 0 : n.value;
}

export async function queuedWaiter() {
  /** @type {Array<(res: { value: number, done: boolean }) => void>} */
  const waiters = [];
  const next = await new Promise((resolve) => {
    waiters.push(resolve);
  });
  return next.done ? 0 : next.value;
}
"#;
    let diags = check_with_opts("/promise_resolve.js", ok_src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected Promise resolve harvesting to succeed: {diags:?}"
    );

    let bad_src = r#"
export async function wrongProp() {
  const n = await new Promise((resolve) => {
    resolve({ value: 42, done: false });
  });
  return n.nonExistent;
}
"#;
    let bad_diags = check_with_opts("/promise_bad.js", bad_src, strict_opts());
    assert!(
        bad_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on n.nonExistent: {bad_diags:?}"
    );
}

#[test]
fn assert_equal_length_constant_and_length_equivalence_narrowing() {
    let ok_src = r#"
import assert from "node:assert/strict";
/**
 * @param {Array<{ kind: string }>} items
 */
export function checkConstLen(items) {
  assert.equal(items.length, 2);
  return items[0].kind + items[1].kind;
}

/**
 * @param {string[]} ours
 * @param {string[]} theirs
 */
export function checkEquivLen(ours, theirs) {
  assert.equal(ours.length, theirs.length);
  let out = "";
  for (let i = 0; i < theirs.length; i += 1) {
    out += ours[i].toUpperCase();
  }
  return out;
}
"#;
    let diags = check_with_opts("/assert_len_ok.js", ok_src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected assert.equal length narrowing to prove bounds: {diags:?}"
    );

    let bad_src = r#"
import assert from "node:assert/strict";
/**
 * @param {Array<{ kind: string }>} items
 */
export function outOfBoundsAfterConstLen(items) {
  assert.equal(items.length, 1);
  return items[1].kind;
}
"#;
    let bad_diags = check_with_opts("/assert_len_bad.js", bad_src, strict_opts());
    assert!(
        bad_diags.iter().any(|(c, _)| c == "nullable-access"),
        "expected nullable-access on items[1] when length === 1: {bad_diags:?}"
    );

    let cert_diags = check_with_opts("/assert_len_cert.js", ok_src, certified_opts());
    assert!(
        cert_diags
            .iter()
            .all(|(c, _)| c != "proof-violation" && c != "internal-invariant"),
        "unexpected proof violation in certified mode: {cert_diags:?}"
    );
}

#[test]
fn indexed_element_discriminant_path_narrowing() {
    let ok_src = r#"
/**
 * @typedef {{ status: "fulfilled", value: number } | { status: "rejected", reason: string }} Settled
 */
/**
 * @param {Settled[]} settled
 */
export function checkSettled(settled) {
  if (settled[0].status === "rejected") {
    return settled[0].reason.toUpperCase();
  }
  return "";
}
"#;
    let diags = check_with_opts("/indexed_narrow.js", ok_src, strict_opts());
    assert!(
        diags.iter().all(|(c, _)| c != "property-not-found"),
        "expected settled[0].reason to be narrowed: {diags:?}"
    );
}

#[test]
fn resize_observer_callback_has_no_stale_unknown_diagnostics() {
    let src = r#"
<!doctype html>
<html>
<body>
  <canvas id="c"></canvas>
  <script type="module">
    const observer = new ResizeObserver((entries) => {
      for (const entry of entries) {
        const { width, height } = entry.contentRect;
        if (entry.target) {
          void width;
          void height;
        }
      }
    });
    void observer;
  </script>
</body>
</html>
"#;
    let diags = check_with_opts("/ro.html", src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected ResizeObserver callback to have 0 errors in strict: {diags:?}"
    );
}

#[test]
fn jsdoc_dotted_options_param_on_class_constructor() {
    let ok_src = r#"
export class Synth {
  /**
   * @param {object} [opts]
   * @param {number} [opts.sampleRate]
   * @param {number} [opts.polyphony]
   */
  constructor({ sampleRate = 44100, polyphony = 8 } = {}) {
    this.rate = Math.max(1, sampleRate);
    this.voices = Math.max(1, polyphony);
  }
}
"#;
    let diags = check_with_opts("/synth_opts.js", ok_src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected constructor dotted JSDoc options to be typed: {diags:?}"
    );
}

#[test]
fn assert_equal_union_property_against_undefined_is_clean() {
    let ok_src = r#"
import assert from "node:assert/strict";
/**
 * @param {{ data: { ok: boolean } } | { data: null, errors: string[] }} result
 */
export function testRun(result) {
  assert.equal(result.errors, undefined);
}
"#;
    let diags = check_with_opts("/union_undef.js", ok_src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected assert.equal(result.errors, undefined) to be clean: {diags:?}"
    );
}

#[test]
fn proxy_and_finalization_registry_do_not_double_error() {
    let src = r#"
export const badProxy = new Proxy(42, {});
export const badReg = new FinalizationRegistry(123);
"#;
    let diags = check_with_opts("/weak_dedup.js", src, strict_opts());
    let proxy_errs = diags
        .iter()
        .filter(|(_, m)| m.contains("proxy") || m.contains("object"))
        .count();
    let reg_errs = diags
        .iter()
        .filter(|(_, m)| m.contains("FinalizationRegistry") || m.contains("callable"))
        .count();
    assert_eq!(
        proxy_errs, 1,
        "expected 1 error for Proxy(42, {{}}): {diags:?}"
    );
    assert_eq!(
        reg_errs, 1,
        "expected 1 error for FinalizationRegistry(123): {diags:?}"
    );
}

#[test]
fn nested_loop_preserves_outer_index_bounds() {
    let src = r#"
/**
 * @param {Array<{ id: string }>} peers
 */
export function syncAll(peers) {
  let out = "";
  for (let i = 0; i < peers.length; i++) {
    for (let j = 0; j < peers.length; j++) {
      if (i === j) continue;
      const sender = peers[i];
      const receiver = peers[j];
      out += sender.id + receiver.id;
    }
  }
  return out;
}
"#;
    let diags = check_with_opts("/nested_loop.js", src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected outer loop index i to stay in bounds inside nested loop: {diags:?}"
    );
}

#[test]
fn catch_error_name_guard_narrows_unknown_to_error() {
    let ok_src = r#"
import assert from "node:assert/strict";
/**
 * @param {() => void} fn
 */
export function testErr(fn) {
  let caught = null;
  try {
    fn();
  } catch (err) {
    caught = err;
  }
  assert.ok(caught && caught.name === "Error");
  assert.equal(caught.message, "boom");
}
"#;
    let diags = check_with_opts("/catch_err_ok.js", ok_src, strict_opts());
    assert!(
        diags.is_empty(),
        "expected caught.name === 'Error' to narrow unknown to Error: {diags:?}"
    );

    let bad_src = r#"
/**
 * @param {{ name: string }} obj
 */
export function wrongPropOnConcrete(obj) {
  return obj.missing === "Error";
}
"#;
    let bad_diags = check_with_opts("/concrete_bad.js", bad_src, strict_opts());
    assert!(
        bad_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected concrete object missing property to still error: {bad_diags:?}"
    );
}

#[test]
fn readonly_array_allows_reads_and_rejects_push_and_array_assign() {
    let ok_src = r#"
/**
 * @param {ReadonlyArray<number>} xs
 */
export function sumReadonly(xs) {
  let total = 0;
  for (const x of xs) {
    total += x;
  }
  return total + xs.map((n) => n * 2).length;
}
/**
 * @param {number[]} mutXs
 */
export function passMutableToReadonly(mutXs) {
  return sumReadonly(mutXs);
}
"#;
    let ok_diags = check_with_opts("/ro_arr_ok.js", ok_src, strict_opts());
    assert!(
        ok_diags.is_empty(),
        "expected ReadonlyArray reads and covariant assign to succeed: {ok_diags:?}"
    );

    let bad_src = r#"
/**
 * @param {ReadonlyArray<number>} xs
 */
export function mutateReadonly(xs) {
  xs.push(1);
}
/**
 * @param {ReadonlyArray<number>} xs
 */
export function assignToMutable(xs) {
  /** @type {number[]} */
  const m = xs;
  return m;
}
"#;
    let bad_diags = check_with_opts("/ro_arr_bad.js", bad_src, strict_opts());
    assert!(
        bad_diags
            .iter()
            .any(|(c, m)| c == "property-not-found" && m.contains("push")),
        "expected property-not-found for ReadonlyArray.push: {bad_diags:?}"
    );
    assert!(
        bad_diags.iter().any(|(c, _)| c == "type-mismatch"),
        "expected type-mismatch assigning ReadonlyArray to mutable Array: {bad_diags:?}"
    );
}

#[test]
fn html_host_blocking_window_globals_visible_in_defer_script() {
    let mut db = RootDatabase::new();
    let html_src = r#"<!doctype html>
<html>
<head>
  <script>
    window.APP_CFG = { retries: 3 };
  </script>
  <script defer src="./telemetry.js"></script>
</head>
<body></body>
</html>"#;
    let js_src = r#"
(function (global) {
  var r = global.APP_CFG.retries;
  void r;
})(window);
"#;
    let _html = db.set_file(
        PathBuf::from("/app/index.html"),
        FileKind::Html,
        Arc::<str>::from(html_src),
        Durability::LOW,
    );
    let js_file = db.set_file(
        PathBuf::from("/app/telemetry.js"),
        FileKind::Js,
        Arc::<str>::from(js_src),
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, js_file, strict_opts());
    assert!(
        diags.is_empty(),
        "expected HtmlHost blocking window.APP_CFG to be visible in defer script: {diags:?}"
    );
}
