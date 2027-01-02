use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, EpistemicStats, check_file_with_options, explain_file};
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_types::{Ty, TypeStore};

fn default_opts() -> CheckOptions {
    CheckOptions {
        strict: false,
        strict_null: false,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn check_js_with(src: &str, opts: CheckOptions) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, opts)
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn check_js(src: &str) -> Vec<(String, String)> {
    check_js_with(src, default_opts())
}

fn stats_for_js(src: &str) -> EpistemicStats {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    explain_file(&db.snapshot(), file, None, default_opts()).stats
}

fn binding_sig(src: &str, name: &str) -> String {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let hir = lyze_hir::unit_hir(&db, lyze_db::JsUnit::Standalone(file));
    let res = lyze_types::infer_unit(&hir, &lyze_types::InferOptions::default());
    let b = hir
        .bindings
        .iter()
        .position(|b| &*b.name == name)
        .unwrap_or_else(|| panic!("missing binding `{name}` in:\n{src}"));
    res.store.display(res.binding_types[b])
}

#[test]
fn make_object_generalizes_to_t1_t2_with_zero_taint() {
    let src = "function makeObject(x, y) {\n  return { something: x, somethingElse: x, anotherThing: y };\n}\n";
    assert_eq!(
        binding_sig(src, "makeObject"),
        "(x: T1, y: T2) => { anotherThing: T2; something: T1; somethingElse: T1 }"
    );
    let stats = stats_for_js(src);
    assert_eq!(stats.any, 0, "expected 0 any, got {:?}", stats);

    let call_stats = stats_for_js(&format!("{src}const r = makeObject(\"hi\", 42);\n"));
    assert_eq!(
        call_stats.any, 0,
        "expected 0 any on call, got {:?}",
        call_stats
    );

    let ok_src = format!(
        "{src}/** @type {{(x: string, y: number) => {{ anotherThing: number; something: string; somethingElse: string }}}} */\nconst good = makeObject;\nconst r = makeObject(\"hi\", 42);\nconst s = r.something.toUpperCase();\nconst n = r.anotherThing.toFixed(2);\n"
    );
    assert!(
        check_js(&ok_src).is_empty(),
        "unexpected diags: {:?}",
        check_js(&ok_src)
    );

    let bad_assign = format!(
        "{src}/** @type {{(x: string, y: number) => {{ anotherThing: string; something: string; somethingElse: string }}}} */\nconst bad = makeObject;\n"
    );
    let diags = check_js(&bad_assign);
    assert!(
        diags.iter().any(|(c, _)| c == "type-mismatch"),
        "expected type-mismatch, got {diags:?}"
    );
}

#[test]
fn check_same_type_typeof_summary_catches_mismatch_and_allows_matches() {
    let def = "function checkSameType(x, y) {\n  if (typeof x !== typeof y) {\n    throw new TypeError('types must match');\n  }\n}\n";
    assert_eq!(
        binding_sig(def, "checkSameType"),
        "(x: T1, y: T2) => void throws TypeError"
    );

    let bad = format!("{def}checkSameType(\"hello\", 123);\n");
    let bad_diags = check_js(&bad);
    assert!(
        bad_diags.iter().any(|(c, _)| c == "always-throws"),
        "expected always-throws on mismatched typeof, got {bad_diags:?}"
    );

    let ok = format!(
        "{def}checkSameType(\"hello\", \"world\");\ncheckSameType(1, 2);\ncheckSameType({{ a: 1 }}, {{ b: \"hi\" }});\n"
    );
    let ok_diags = check_js(&ok);
    assert!(
        ok_diags.is_empty(),
        "expected 0 diags on matching typeof calls, got {ok_diags:?}"
    );
}

#[test]
fn is_undefined_predicate_works_with_array_filter() {
    let src = "function isUndefined(s) { return s === undefined; }\n";
    assert_eq!(binding_sig(src, "isUndefined"), "(s: T1) => boolean");

    let usage = format!("{src}const out = [1, undefined].filter(isUndefined);\n");
    let diags = check_js(&usage);
    assert!(
        diags.is_empty(),
        "expected 0 diags for [1, undefined].filter(isUndefined), got {diags:?}"
    );
}

#[test]
fn id_generalizes_and_preserves_unknown_soundness() {
    let src = "function id(x) { return x; }\n";
    assert_eq!(binding_sig(src, "id"), "(x: T1) => T1");

    let bad_assign = format!("{src}/** @type {{(x: string) => number}} */\nconst bad = id;\n");
    assert!(
        check_js(&bad_assign)
            .iter()
            .any(|(c, _)| c == "type-mismatch"),
        "expected type-mismatch assigning id to (x: string) => number"
    );

    let ok_assign = format!("{src}/** @type {{(x: string) => string}} */\nconst ok = id;\n");
    assert!(check_js(&ok_assign).is_empty());

    let strict_unknown = "/** @param {unknown} u */\nfunction wrap(u) {\n  function id(x) { return x; }\n  /** @type {number} */\n  const n = id(u);\n  return n;\n}\n";
    let strict_opts = CheckOptions {
        strict: true,
        ..default_opts()
    };
    let diags = check_js_with(strict_unknown, strict_opts);
    assert!(
        diags.iter().any(|(c, _)| c == "type-mismatch"),
        "expected id(unknown) to stay unknown and fail number assignment in --strict, got {diags:?}"
    );
}

#[test]
fn higher_order_apply_and_pipe_generalize() {
    let apply_src = "function apply(f, x) { return f(x); }\n";
    assert_eq!(
        binding_sig(apply_src, "apply"),
        "(f: (arg0: T1) => T2, x: T1) => T2"
    );

    let apply_ok = format!("{apply_src}const s = apply(n => n.toFixed(2), 42);\n");
    assert!(
        check_js(&apply_ok).is_empty(),
        "unexpected diags: {:?}",
        check_js(&apply_ok)
    );

    let apply_bad_arrow = format!("{apply_src}const s = apply(n => n.toUpperCase(), 42);\n");
    assert!(
        !check_js(&apply_bad_arrow).is_empty(),
        "expected diagnostic on apply(n => n.toUpperCase(), 42)"
    );

    let apply_bad_fn = format!(
        "{apply_src}/** @param {{string}} s */\nfunction takesString(s) {{ return s.length; }}\napply(takesString, 42);\n"
    );
    assert!(
        !check_js(&apply_bad_fn).is_empty(),
        "expected diagnostic on apply(takesString, 42)"
    );

    let pipe_src = "function pipe(x, f, g) { return g(f(x)); }\n";
    assert_eq!(
        binding_sig(pipe_src, "pipe"),
        "(x: T1, f: (arg0: T1) => T2, g: (arg0: T2) => T3) => T3"
    );
}

#[test]
fn pair_tuple_generalizes_and_catches_bad_index_method() {
    let src = "function pair(x, y) { return [x, y]; }\n";
    assert_eq!(binding_sig(src, "pair"), "(x: T1, y: T2) => [T1, T2]");

    let bad = format!("{src}const p = pair(\"hi\", 42);\np[0].toFixed(2);\n");
    let diags = check_js(&bad);
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on pair(\"hi\", 42)[0].toFixed(2), got {diags:?}"
    );
}

#[test]
fn sloppy_dynamic_param_stays_dynamic_and_fails_certified() {
    let src =
        "function sloppy(flag, x) {\n  if (flag) return x.toUpperCase();\n  return \"\";\n}\n";
    let sig = binding_sig(src, "sloppy");
    assert!(
        sig.contains("unknown /* cannot infer */"),
        "sloppy parameter must stay dynamic, got {sig}"
    );
    assert!(
        !sig.contains("T2"),
        "sloppy parameter must NOT generalize to T2, got {sig}"
    );

    let default_diags = check_js_with(src, default_opts());
    assert!(
        default_diags.iter().any(|(c, _)| c == "cannot-infer-type"),
        "expected cannot-infer-type warning in default mode, got {default_diags:?}"
    );

    let cert_opts = CheckOptions {
        certified: true,
        ..default_opts()
    };
    let diags = check_js_with(src, cert_opts);
    assert!(
        !diags.is_empty(),
        "expected --certified to reject sloppy dynamic param usage"
    );
}

#[test]
fn enclosing_template_class_does_not_collide_with_method_type_param() {
    let src = "/** @template T */\nclass Wrapper {\n  /** @param {T} v */\n  constructor(v) { this.value = v; }\n  tag(extra) { return { value: this.value, extra }; }\n}\n";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    let hir = lyze_hir::unit_hir(&db, lyze_db::JsUnit::Standalone(file));
    let res = lyze_types::infer_unit(&hir, &lyze_types::InferOptions::default());
    let mut store = res.store.clone();
    let wrapper_b = hir
        .bindings
        .iter()
        .position(|b| &*b.name == "Wrapper")
        .unwrap();
    let Ty::Callable(c) = store.get(res.binding_types[wrapper_b]).clone() else {
        panic!("expected callable Wrapper");
    };
    let inst = c.ctor_sigs[0].ret;
    let tag_ty = lyze_types::lookup_member_on_type(&mut store, inst, "tag").unwrap();
    let tag_disp = store.display(tag_ty);
    assert!(
        tag_disp.contains("extra: T2"),
        "expected method param `extra` to be T2 (no collision with class T1), got {tag_disp}"
    );
    let _ = TypeStore::UNKNOWN;
}

#[test]
fn outer_polymorphic_factory_does_not_capture_inner_method_t1() {
    let src = "function makeBuilder(fn) {\n  return {\n    once(tags = null) { return tags; },\n    fn,\n  };\n}\nconst res = makeBuilder((a, b) => a + b).once([\"NORMAL\"]);\n";
    let diags = check_js(src);
    assert!(
        diags.is_empty(),
        "expected 0 errors (no T1 scope capture across nested FnSig), got {diags:?}"
    );
}

#[test]
fn readonly_array_type_param_substitution_preserved() {
    let ok_src = "/** @template T\n * @param {ReadonlyArray<T>} xs\n * @returns {ReadonlyArray<T>}\n */\nfunction keepRo(xs) { return xs; }\nconst ro = keepRo([\"a\", \"b\"]);\nconst s = ro[0].toUpperCase();\n";
    assert!(
        check_js(ok_src).is_empty(),
        "unexpected diags: {:?}",
        check_js(ok_src)
    );

    let bad_src = "/** @template T\n * @param {ReadonlyArray<T>} xs\n * @returns {ReadonlyArray<T>}\n */\nfunction keepRo(xs) { return xs; }\nconst ro = keepRo([\"a\", \"b\"]);\nro[0].toFixed(2);\n";
    let diags = check_js(bad_src);
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on ReadonlyArray<string>[0].toFixed(2), got {diags:?}"
    );
}

fn check_files(files: &[(&str, &str)], opts: CheckOptions) -> Vec<(String, String, String)> {
    let mut db = RootDatabase::new();
    let mut file_objs = Vec::new();
    for &(path, src) in files {
        let f = db.set_file(
            PathBuf::from(path),
            FileKind::Js,
            Arc::<str>::from(src),
            Durability::LOW,
        );
        file_objs.push((path.to_string(), f));
    }
    let mut out = Vec::new();
    for (p, f) in file_objs {
        for d in check_file_with_options(&db, f, opts) {
            out.push((p.clone(), d.code.to_string(), d.message));
        }
    }
    out
}

#[test]
fn rt1_make_object_body_epistemic_stats_clean() {
    let src = "function makeObject(x, y) {\n  return { something: x, somethingElse: x, anotherThing: y };\n}\n";
    let stats = stats_for_js(src);
    assert_eq!(stats.any, 0, "expected 0 any, got {stats:?}");
    assert_eq!(stats.tainted, 0, "expected 0 tainted, got {stats:?}");
    assert_eq!(
        stats.dynamic_total, 0,
        "expected 0 dynamic inside makeObject body, got {stats:?}"
    );
    assert_eq!(stats.concrete, stats.total_exprs, "got {stats:?}");
}

#[test]
fn rt2_swap_tuple_and_cross_esm_pick_destructured() {
    let swap = "function swap([a, b]) { return [b, a]; }\nconst out = swap([\"a\", 1]);\nconst s = out[1].toUpperCase();\nconst n = out[0].toFixed(2);\n";
    let swap_diags = check_js(swap);
    assert!(
        swap_diags.is_empty(),
        "expected 0 diags on swap([\"a\", 1]), got {swap_diags:?}"
    );

    let swap_bad = "function swap([a, b]) { return [b, a]; }\nconst out = swap([\"a\", 1]);\nout[0].toUpperCase();\n";
    assert!(
        !check_js(swap_bad).is_empty(),
        "expected error on swap([\"a\", 1])[0].toUpperCase()"
    );

    let esm_ok = check_files(
        &[
            (
                "/lib.js",
                "export function pick({ x, y }) { return { x, y }; }\n",
            ),
            (
                "/app.js",
                "import { pick } from './lib.js';\nconst p = pick({ x: 'hi', y: 42 });\nconst s = p.x.toUpperCase();\nconst n = p.y.toFixed(2);\nconsole.log(s, n);\n",
            ),
        ],
        default_opts(),
    );
    assert!(esm_ok.is_empty(), "unexpected esm diags: {esm_ok:?}");

    let esm_bad = check_files(
        &[
            (
                "/lib.js",
                "export function pick({ x, y }) { return { x, y }; }\n",
            ),
            (
                "/app.js",
                "import { pick } from './lib.js';\nconst p = pick({ x: 'hi', y: 42 });\np.x.toFixed(2);\n",
            ),
        ],
        default_opts(),
    );
    assert!(
        esm_bad.iter().any(|(_, c, _)| c == "property-not-found"),
        "expected property-not-found on cross-ESM pick({{x,y}}).x.toFixed(2), got {esm_bad:?}"
    );
}

#[test]
fn rt3_pipe_sync_callback_catches_second_stage_mismatch() {
    let bad = "function pipe(x, f, g) { return g(f(x)); }\nconst r = pipe(\"hi\", s => s.length, n => n.toUpperCase());\n";
    let diags = check_js(bad);
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found in pipe second stage, got {diags:?}"
    );
}

#[test]
fn rt4_factory_nested_generic_method_single_and_esm() {
    let single = "function factory(cb) {\n  return { run: cb, tag(x) { return [x]; } };\n}\nconst inst = factory(n => n + 1);\ninst.tag(\"NORMAL\")[0].toFixed(2);\n";
    let diags = check_js(single);
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on factory().tag('NORMAL')[0].toFixed(2), got {diags:?}"
    );

    let esm = check_files(
        &[
            (
                "/factory.js",
                "export function factory(cb) {\n  return { run: cb, tag(x) { return [x]; } };\n}\n",
            ),
            (
                "/use.js",
                "import { factory } from './factory.js';\nconst inst = factory(n => n + 1);\ninst.tag(\"NORMAL\")[0].toFixed(2);\n",
            ),
        ],
        default_opts(),
    );
    assert!(
        esm.iter().any(|(_, c, _)| c == "property-not-found"),
        "expected property-not-found across ESM factory().tag('NORMAL')[0].toFixed(2), got {esm:?}"
    );
}

#[test]
fn rt5_generic_container_method_with_own_type_param() {
    let single = "/** @template T */\nclass Container {\n  /** @param {T} v */\n  constructor(v) { this.v = v; }\n  pairWith(u) { return [this.v, u]; }\n}\nconst c = new Container(\"hello\");\nconst p = c.pairWith(42);\np[0].toFixed(2);\n";
    let diags = check_js(single);
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on Container('hello').pairWith(42)[0].toFixed(2), got {diags:?}"
    );
}

#[test]
fn rt6_curried_nested_unannotated_closures() {
    let bad =
        "const curryPair = x => y => [x, y];\nconst p = curryPair(\"hi\")(42);\np[0].toFixed(2);\n";
    let diags = check_js(bad);
    assert!(
        diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on curryPair('hi')(42)[0].toFixed(2), got {diags:?}"
    );

    let ok = "const curryPair = x => y => [x, y];\nconst p = curryPair(\"hi\")(42);\nconst s = p[0].toUpperCase();\nconst n = p[1].toFixed(2);\n";
    assert!(
        check_js(ok).is_empty(),
        "unexpected diags on valid curryPair: {:?}",
        check_js(ok)
    );
}

#[test]
fn rt7_certified_rejects_dynamic_add_cmp_template_allows_mul() {
    let cert_opts = CheckOptions {
        certified: true,
        ..default_opts()
    };
    let dyn_add = "export function dynAdd(a, b) { return a + b; }\n";
    let dyn_add_diags = check_js_with(dyn_add, cert_opts);
    assert!(
        dyn_add_diags
            .iter()
            .any(|(c, _)| c == "certified-impure-coercion"),
        "expected certified-impure-coercion on dynAdd, got {dyn_add_diags:?}"
    );
    let dyn_cmp = "export function dynCmp(a, b) { return a < b; }\n";
    let dyn_cmp_diags = check_js_with(dyn_cmp, cert_opts);
    assert!(
        dyn_cmp_diags
            .iter()
            .any(|(c, _)| c == "certified-impure-coercion"),
        "expected certified-impure-coercion on dynCmp, got {dyn_cmp_diags:?}"
    );
    let dyn_tpl = "export function dynTpl(a) { return `${a}`; }\n";
    let dyn_tpl_diags = check_js_with(dyn_tpl, cert_opts);
    assert!(
        dyn_tpl_diags
            .iter()
            .any(|(c, _)| c == "certified-impure-coercion"),
        "expected certified-impure-coercion on dynTpl, got {dyn_tpl_diags:?}"
    );
    let mul = "export function mul(a, b) { return a * b; }\n";
    assert!(
        check_js_with(mul, cert_opts)
            .iter()
            .all(|(c, _)| c != "certified-impure-coercion"),
        "mul should NOT emit certified-impure-coercion"
    );
}

#[test]
fn rt8_compound_hof_function_subtyping() {
    let ok = "function apply(f, x) { return f(x); }\n/** @type {(f: (n: number) => string, x: number) => string} */\nconst good = apply;\n";
    assert!(
        check_js(ok).is_empty(),
        "expected valid compound apply assignment, got {:?}",
        check_js(ok)
    );

    let bad = "function apply(f, x) { return f(x); }\n/** @type {(f: (n: number) => string, x: string) => string} */\nconst bad = apply;\n";
    let diags = check_js(bad);
    assert!(
        diags.iter().any(|(c, _)| c == "type-mismatch"),
        "expected type-mismatch on bad compound apply assignment, got {diags:?}"
    );
}

#[test]
fn r2_late_guard_and_nested_pick_single_and_esm() {
    let lg_single = "export function lateGuard(x) {\n  const f = y => [x, y];\n  if (typeof x !== \"number\") throw new TypeError(\"num\");\n  return f;\n}\nlateGuard(10)(\"ok\")[0].toUpperCase();\n";
    let lg_diags = check_js(lg_single);
    assert!(
        lg_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on single-file lateGuard(10)('ok')[0].toUpperCase(), got {lg_diags:?}"
    );

    let lg_esm = check_files(
        &[
            (
                "/late_guard.js",
                "export function lateGuard(x) {\n  const f = y => [x, y];\n  if (typeof x !== \"number\") throw new TypeError(\"num\");\n  return f;\n}\n",
            ),
            (
                "/caller.js",
                "import { lateGuard } from './late_guard.js';\nlateGuard(10)(\"ok\")[0].toUpperCase();\n",
            ),
        ],
        default_opts(),
    );
    assert!(
        lg_esm.iter().any(|(_, c, _)| c == "property-not-found"),
        "expected property-not-found on ESM lateGuard(10)('ok')[0].toUpperCase(), got {lg_esm:?}"
    );

    let np_single = "export function nestedPick({ a: { x }, b: [y, z] }) { return { x, y, z }; }\nconst o = nestedPick({ a: { x: \"hi\" }, b: [42, true] });\nexport const r = o.y.toUpperCase();\n";
    let np_diags = check_js(np_single);
    assert!(
        np_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on single-file nestedPick().y.toUpperCase(), got {np_diags:?}"
    );

    let np_esm = check_files(
        &[
            (
                "/nested_lib.js",
                "export function nestedPick({ a: { x }, b: [y, z] }) { return { x, y, z }; }\n",
            ),
            (
                "/caller.js",
                "import { nestedPick } from './nested_lib.js';\nconst o = nestedPick({ a: { x: \"hi\" }, b: [42, true] });\nexport const r = o.y.toUpperCase();\n",
            ),
        ],
        default_opts(),
    );
    assert!(
        np_esm.iter().any(|(_, c, _)| c == "property-not-found"),
        "expected property-not-found on ESM nestedPick().y.toUpperCase(), got {np_esm:?}"
    );
}

#[test]
fn map_counts_solve_pipeline_is_fully_concrete() {
    let src = "/** @param {string} input */\nfunction solve(input) {\n  const counts = new Map();\n  input.trim().split('\\n')\n    .map((line) => Number(line))\n    .forEach((n) => counts.set(n, (counts.get(n) ?? 0) + 1));\n  const arr = [...counts.entries()];\n  arr.sort(([k1, v1], [k2, v2]) => v2 - v1);\n  const total = arr.slice(0, 3).reduce((acc, [k, _]) => acc * k, 1);\n  console.log(total);\n}\n";
    let diags = check_js(src);
    assert!(
        diags.is_empty(),
        "expected 0 diags on solve(), got {diags:?}"
    );
    let stats = stats_for_js(src);
    assert_eq!(stats.any, 0, "expected 0 any, got {stats:?}");
    assert!(
        stats.tainted <= 1,
        "expected <= 1 tainted (only initial `new Map()`), got {stats:?}"
    );
    assert_eq!(stats.dynamic_total, 0, "expected 0 dynamic, got {stats:?}");
    assert_eq!(stats.unknown, 0, "expected 0 unknown, got {stats:?}");

    let bad = "/** @param {string} input */\nfunction solve(input) {\n  const counts = new Map();\n  input.trim().split('\\n')\n    .map((line) => Number(line))\n    .forEach((n) => counts.set(n, (counts.get(n) ?? 0) + 1));\n  const arr = [...counts.entries()];\n  const total = arr.slice(0, 3).reduce((acc, [k, _]) => acc + k.toUpperCase(), '');\n  console.log(total);\n}\n";
    let bad_diags = check_js(bad);
    assert!(
        bad_diags.iter().any(|(c, _)| c == "property-not-found"),
        "expected property-not-found on k.toUpperCase(), got {bad_diags:?}"
    );

    let set_str = "const s = new Set(['a', 'b']);\n";
    assert_eq!(binding_sig(set_str, "s"), "Set<string>");
    let set_num = "const s = new Set([1, 2]);\n";
    assert_eq!(binding_sig(set_num, "s"), "Set<number>");
    let map_sn = "const m = new Map([['a', 1], ['b', 2]]);\n";
    assert_eq!(binding_sig(map_sn, "m"), "Map<string, number>");

    let map_widen = "/** @param {number[]} input */\nexport function f(input) {\n  const counts = new Map();\n  input.forEach((n) => counts.set(n, (counts.get(n) ?? 0) + 1));\n  counts.set('wrongKeyType', 1);\n  return counts;\n}\nconst ks = [...f([1, 2]).keys()];\n";
    assert_eq!(
        binding_sig(map_widen, "f"),
        "(input: number[]) => Map<number | string, number>"
    );
    assert_eq!(binding_sig(map_widen, "ks"), "(number | string)[]");

    let map_ann = "/** @type {Map<number, number>} */\nconst m = new Map();\nm.set('bad', 1);\n";
    let map_ann_diags = check_js(map_ann);
    assert!(
        map_ann_diags.iter().any(|(c, _)| c == "type-mismatch"),
        "expected type-mismatch on annotated Map.set, got {map_ann_diags:?}"
    );

    let set_ann = "/** @param {Set<number>} s */\nfunction g(s) { s.add('bad'); }\n";
    let set_ann_diags = check_js(set_ann);
    assert!(
        set_ann_diags.iter().any(|(c, _)| c == "type-mismatch"),
        "expected type-mismatch on annotated Set.add, got {set_ann_diags:?}"
    );

    let set_widen = "export function hs() {\n  const s = new Set();\n  s.add(1);\n  s.add('two');\n  return s;\n}\nconst vals = [...hs()];\n";
    assert_eq!(binding_sig(set_widen, "hs"), "() => Set<number | string>");
    assert_eq!(binding_sig(set_widen, "vals"), "(number | string)[]");

    let entries_sym = "/** @param {Map<string, number> | Record<string, number> | Iterable<[string, number]>} init */\nexport function load(init) {\n  const m = new Map();\n  for (const [k, v] of Object.entries(init)) {\n    if (v > 0) m.set(k, v);\n  }\n  return m;\n}\n";
    assert_eq!(
        check_js(entries_sym),
        Vec::<(String, String)>::new(),
        "Object.entries must skip Symbol keys and Map/Iterable"
    );

    let or_lit = "/** @type {Map<string, { sortCol: string, sortDir: 'asc' | 'desc' }>} */\nconst tableState = new Map();\nconst state = tableState.get('a') || { sortCol: '', sortDir: 'asc' };\ntableState.set('a', state);\n";
    assert_eq!(
        check_js(or_lit),
        Vec::<(String, String)>::new(),
        "map.get(k) || object literal must preserve literal union context"
    );
}
