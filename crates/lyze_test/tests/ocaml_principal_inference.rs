use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn default_opts() -> CheckOptions {
    CheckOptions {
        strict: false,
        strict_null: false,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn certified_opts() -> CheckOptions {
    CheckOptions {
        strict: false,
        strict_null: true,
        strict_throws: true,
        verify_invariants: true,
        certified: true,
    }
}

fn check_mode(src: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
        .into_iter()
        .filter(|d| d.code != "unused-binding")
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn check_multi(files: &[(&str, &str)], entry: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let mut entry_file = None;
    for &(path, src) in files {
        let f = db.set_file(
            PathBuf::from(path),
            FileKind::Js,
            Arc::<str>::from(src),
            Durability::LOW,
        );
        if path == entry {
            entry_file = Some(f);
        }
    }
    check_file_with_options(&db, entry_file.expect("missing entry"), opts)
        .into_iter()
        .filter(|d| d.code != "unused-binding")
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

#[test]
fn unannotated_arithmetic_method_callable_and_row_demands_certified_clean() {
    let src = r#"
export function half(x) {
  return x / 2;
}
export function shout(s) {
  return s.toUpperCase();
}
export function fmtX(obj) {
  return obj.x.toFixed(2);
}
export function run(cb) {
  return cb(42);
}
export function apply(f, x) {
  return f(x);
}
/** @param {number} n */
export function requiresNumber(n) {
  return n + 1;
}
export function mustBeString(s) {
  if (typeof s !== 'string') throw new TypeError('str');
  return s;
}

export const a = half(10);
export const b = shout('hi');
export const c = fmtX({ x: 3.14159 });
export const d = run((n) => n + 1);
export const e = run(() => 'ok');
export const f = apply(requiresNumber, 5);
export const g = apply(mustBeString, 'ok');
"#;
    assert!(
        check_mode(src, default_opts()).is_empty(),
        "default mode should pass cleanly: {:?}",
        check_mode(src, default_opts())
    );
    assert!(
        check_mode(src, certified_opts()).is_empty(),
        "certified mode should pass with zero JSDoc on unannotated wrappers: {:?}",
        check_mode(src, certified_opts())
    );
}

#[test]
fn unannotated_usage_demands_reject_invalid_callers() {
    let cases = [
        (
            "half string",
            "function half(x) { return x / 2; }\nhalf('100px');\n",
        ),
        (
            "half map",
            "function half(x) { return x / 2; }\n['a'].map(half);\n",
        ),
        (
            "shout number",
            "function shout(s) { return s.toUpperCase(); }\nshout(123);\n",
        ),
        (
            "shout return method",
            "function shout(s) { return s.toUpperCase(); }\nconst x = shout('hello');\nx.toFixed(2);\n",
        ),
        (
            "fmtX bad prop",
            "function fmtX(obj) { return obj.x.toFixed(2); }\nfmtX({ x: 'bad' });\n",
        ),
        (
            "fmtX missing prop",
            "function fmtX(obj) { return obj.x.toFixed(2); }\nfmtX({ y: 1 });\n",
        ),
        (
            "fmtX empty obj",
            "function fmtX(obj) { return obj.x.toFixed(2); }\nfmtX({});\n",
        ),
        (
            "fmtX null",
            "function fmtX(obj) { return obj.x.toFixed(2); }\nfmtX(null);\n",
        ),
        (
            "run non fn",
            "function run(cb) { return cb(42); }\nrun('not a fn');\n",
        ),
        (
            "run wrong cb param",
            "function run(cb) { return cb(42); }\n/** @param {string} s */ function takesStr(s) { return s; }\nrun(takesStr);\n",
        ),
        (
            "apply non fn",
            "function apply(f, x) { return f(x); }\napply('not a fn', 5);\n",
        ),
        (
            "apply arg mismatch",
            "/** @param {number} n */ function req(n) { return n; }\nfunction apply(f, x) { return f(x); }\napply(req, 'hello');\n",
        ),
        (
            "nested call chain",
            "/** @param {number} n */ function req(n) { return n; }\nfunction wrap(o) { return req(o.x); }\nwrap({ x: 'bad' });\n",
        ),
    ];
    for (name, src) in cases {
        let def_diags = check_mode(src, default_opts());
        assert!(
            !def_diags.is_empty(),
            "case `{name}` must fail in default mode, got 0 diagnostics"
        );
        let cert_diags = check_mode(src, certified_opts());
        assert!(
            !cert_diags.is_empty(),
            "case `{name}` must fail in certified mode, got 0 diagnostics"
        );
    }
}

#[test]
fn certified_rejects_conditional_unnarrowed_param_downcast() {
    let src = r#"
/** @param {number} n */
export function requiresNumber(n) {
  return n;
}
export function leaky(flag, x) {
  if (flag) return requiresNumber(x);
  return 0;
}
"#;
    let diags = check_mode(src, certified_opts());
    assert!(
        diags
            .iter()
            .any(|(c, _)| c == "certified-gradual-downcast" || c == "type-mismatch"),
        "expected certified-gradual-downcast on conditional unnarrowed param, got: {diags:?}"
    );
}

#[test]
fn cross_file_esm_and_hoisted_row_and_callable_propagation() {
    let esm_bad = check_multi(
        &[
            (
                "/lib.js",
                "export function shout(s) { return s.toUpperCase(); }\nexport function half(x) { return x / 2; }\n",
            ),
            (
                "/wrap.js",
                "import { shout, half } from './lib.js';\nexport function wShout(s) { return shout(s); }\nexport function wHalf(x) { return half(x); }\n",
            ),
            (
                "/main.js",
                "import { wShout, wHalf } from './wrap.js';\nwShout(123);\nwHalf('100px');\n",
            ),
        ],
        "/main.js",
        default_opts(),
    );
    assert!(
        esm_bad.len() >= 2,
        "expected both cross-file ESM errors, got: {esm_bad:?}"
    );

    let hoisted = r#"
wShout(123);
function wShout(s) { return shout(s); }
function shout(s) { return s.toUpperCase(); }
"#;
    assert!(
        !check_mode(hoisted, default_opts()).is_empty(),
        "expected hoisted reverse-order method row error"
    );
}

#[test]
fn probe_and_coercive_idioms_are_preserved() {
    let look_at = r#"
function lookAt(x, y, z) {
  if (x.isVector3) return x.x;
  return y + z;
}
lookAt(1, 2, 3);
"#;
    assert!(
        check_mode(look_at, default_opts()).is_empty(),
        "probe `if (x.isVector3)` must not reject lookAt(1, 2, 3): {:?}",
        check_mode(look_at, default_opts())
    );

    let connect = r#"
function connect(opts) {
  return opts.port ?? 8080;
}
connect({});
"#;
    assert!(
        check_mode(connect, default_opts()).is_empty(),
        "probe `opts.port ?? 8080` must allow connect({{}}): {:?}",
        check_mode(connect, default_opts())
    );

    let to_int = r#"
function toInt(x) {
  return x | 0;
}
toInt('42');
"#;
    assert!(
        check_mode(to_int, default_opts()).is_empty(),
        "coercive idiom `x | 0` must allow toInt('42'): {:?}",
        check_mode(to_int, default_opts())
    );
}

#[test]
fn redteam_fp1_optional_chaining_and_fp2_try_catch_return() {
    let fp1 = r#"
function f1(x) { return x?.toUpperCase(); }
f1(null);
f1(undefined);
f1('abc');
function f2(x) { return x?.foo; }
f2(null);
f2({ foo: 1 });
"#;
    assert!(
        check_mode(fp1, default_opts()).is_empty(),
        "FP-1 optional chaining must be clean: {:?}",
        check_mode(fp1, default_opts())
    );

    let fp2 = r#"
function bad(x) { return x.toFixed(2); }
function safe(x) { try { return bad(x); } catch { return 'fallback'; } }
safe('abc');
"#;
    assert!(
        check_mode(fp2, default_opts()).is_empty(),
        "FP-2 try/catch return must be clean: {:?}",
        check_mode(fp2, default_opts())
    );
}

#[test]
fn redteam_completeness_destructured_rest_hof_and_closure() {
    let destruct_bad = r#"
function f({ x }) { return x.toUpperCase(); }
f({ x: 123 });
"#;
    assert!(!check_mode(destruct_bad, default_opts()).is_empty());
    assert!(!check_mode(destruct_bad, certified_opts()).is_empty());

    let destruct_null = r#"
function f({ x }) { return x; }
f(null);
"#;
    assert!(!check_mode(destruct_null, default_opts()).is_empty());

    let destruct_arith = r#"
const g = ({ a }) => a / 2;
g({ a: 'bad' });
"#;
    assert!(!check_mode(destruct_arith, default_opts()).is_empty());
    assert!(!check_mode(destruct_arith, certified_opts()).is_empty());

    let destruct_ok = r#"
function f({ x }) { return x.toUpperCase(); }
const g = ({ a }) => a / 2;
f({ x: 'ok' });
g({ a: 10 });
"#;
    assert!(check_mode(destruct_ok, default_opts()).is_empty());

    let rest_bad = r#"
function f(...xs) { return xs[0].toFixed(2); }
f('bad');
"#;
    assert!(!check_mode(rest_bad, default_opts()).is_empty());
    let rest_ok = r#"
function f(...xs) { return xs[0].toFixed(2); }
f(3.14);
"#;
    assert!(check_mode(rest_ok, default_opts()).is_empty());

    let hof_inline = r#"
function apply(f, x) { return f(x); }
apply((n) => n.toFixed(2), 'bad');
"#;
    assert!(!check_mode(hof_inline, default_opts()).is_empty());

    let hof_2hop = r#"
function apply1(f, x) { return f(x); }
function apply2(f, x) { return apply1(f, x); }
/** @param {number} n */
function req(n) { return n; }
apply2(req, 'bad');
"#;
    assert!(!check_mode(hof_2hop, default_opts()).is_empty());

    let map_bad = r#"
function f(xs) { return xs.map((x) => x.toUpperCase()); }
f([1, 2, 3]);
"#;
    assert!(!check_mode(map_bad, default_opts()).is_empty());
    let map_ok = r#"
function f(xs) { return xs.map((x) => x.toUpperCase()); }
f(['a', 'b']);
"#;
    assert!(check_mode(map_ok, default_opts()).is_empty());

    let closure_bad = r#"
function make(x) { return () => x.toUpperCase(); }
make(123)();
"#;
    assert!(!check_mode(closure_bad, default_opts()).is_empty());
    let closure_ok = r#"
function make(x) { return () => x.toUpperCase(); }
make('ok')();
"#;
    assert!(check_mode(closure_ok, default_opts()).is_empty());
}

#[test]
fn redteam_certified_soundness_closures() {
    let cases = [
        (
            "c9 rest oob",
            "export function f(...xs) { return xs[0].toFixed(2); }\nf();\n",
        ),
        (
            "c16 obj bag",
            "export function f(x) { const o = {}; o.a = x; return o.a.toFixed(2); }\nf('bad');\n",
        ),
        (
            "c21 cond branch",
            "export function f(x) { if (typeof x === 'string') return x.length; return x.toFixed(2); }\nf(null);\n",
        ),
        (
            "c23 dynamic index",
            "export function f(o, k) { return o[k].toFixed(2); }\nf({ a: 'bad' }, 'a');\n",
        ),
        (
            "c39 reassigned closure",
            "export function f(x) { x = 'evil'; const g = () => x.toFixed(2); return g(); }\nf(1);\n",
        ),
    ];
    for (name, src) in cases {
        let diags = check_mode(src, certified_opts());
        assert!(
            !diags.is_empty(),
            "certified mode must reject `{name}`, got 0 diagnostics"
        );
    }
}

#[test]
fn bonus_function_bind_row_and_array_is_array_eq_false() {
    let src = r#"
function useBind(cb) { return cb.bind(null); }
useBind(() => 1);

/** @param {number[] | number} shapes */
function count(shapes) {
  if (Array.isArray(shapes) === false) {
    return shapes + 1;
  }
  return shapes.length;
}
count([1, 2]);
count(3);
"#;
    assert!(
        check_mode(src, default_opts()).is_empty(),
        "bonus precision checks should pass: {:?}",
        check_mode(src, default_opts())
    );
}

#[test]
fn redteam_destruct_default_and_multihop_sync_callbacks() {
    let destruct_default_bad = r#"
"use strict";
function f({ a = 'bad' } = {}) { return a.toFixed(2); }
f();
"#;
    assert!(!check_mode(destruct_default_bad, default_opts()).is_empty());
    assert!(!check_mode(destruct_default_bad, certified_opts()).is_empty());

    let destruct_default_ok = r#"
"use strict";
function f({ a = 1 } = {}) { return a.toFixed(2); }
f();
f({});
"#;
    assert!(
        check_mode(destruct_default_ok, default_opts()).is_empty(),
        "valid destructured default should pass: {:?}",
        check_mode(destruct_default_ok, default_opts())
    );

    let multihop_2 = r#"
function a1(f, x) { return f(x); }
function a2(f, x) { return a1(f, x); }
a2(n => n.toFixed(2), 'bad');
"#;
    assert!(!check_mode(multihop_2, default_opts()).is_empty());

    let multihop_3 = r#"
function a1(f, x) { return f(x); }
function a2(f, x) { return a1(f, x); }
function a3(f, x) { return a2(f, x); }
a3(n => n.toFixed(2), 'bad');
"#;
    assert!(!check_mode(multihop_3, default_opts()).is_empty());
}
