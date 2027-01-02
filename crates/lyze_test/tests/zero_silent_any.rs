use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, EpistemicStats, check_file_with_options, explain_file};
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_types::{FnSig, ParamTy, PropTy, PropVisibility, TypeStore, UnitInferenceResult};

fn default_opts() -> CheckOptions {
    CheckOptions {
        strict: false,
        strict_null: false,
        strict_throws: false,
        verify_invariants: true,
        certified: false,
    }
}

fn check_js(src: &str) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test.js"),
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, default_opts())
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

fn check_html(src: &str) -> Vec<(String, String)> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/index.html"),
        FileKind::Html,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(&db, file, default_opts())
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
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

#[test]
fn epistemic_stats_tracks_nested_taint_and_any() {
    let mut store = TypeStore::new();
    let any_arr = store.array(TypeStore::ANY);
    let promise_any = store.promise(TypeStore::ANY);
    let obj_any = store.object(vec![PropTy {
        name: "a".into(),
        ty: TypeStore::ANY,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }]);
    let fn_any = store.function(FnSig::simple(
        vec![ParamTy {
            name: "x".into(),
            ty: TypeStore::STRING,
            optional: false,
        }],
        None,
        TypeStore::ANY,
    ));
    let clean_str_arr = store.array(TypeStore::STRING);

    assert!(store.contains_epistemic_taint(any_arr));
    assert!(store.contains_epistemic_taint(promise_any));
    assert!(store.contains_epistemic_taint(obj_any));
    assert!(store.contains_epistemic_taint(fn_any));
    assert!(!store.contains_epistemic_taint(clean_str_arr));

    let result = UnitInferenceResult {
        store,
        expr_types: vec![
            any_arr,
            promise_any,
            obj_any,
            fn_any,
            clean_str_arr,
            TypeStore::ANY,
            TypeStore::DYNAMIC_UNRESOLVED,
            TypeStore::UNKNOWN,
            TypeStore::ERROR,
            TypeStore::NEVER,
        ],
        binding_types: Vec::new(),
        binding_init_types: Vec::new(),
        top_level_types: Vec::new(),
        window_globals: Vec::new(),
        exports: Vec::new(),
        exported_nominals: Vec::new(),
        exported_regexes: Vec::new(),
        diagnostics: Vec::new(),
        total_expr_count: 10,
        dynamic_expr_count: 1,
        unsupported_dts_count: 0,
        call_throws: Default::default(),
        call_rejects: Default::default(),
        throw_messages: Default::default(),
        flow_events: Vec::new(),
        proof_cert: None,
    };
    let stats = EpistemicStats::compute(&result);
    assert_eq!(stats.total_exprs, 10);
    assert_eq!(stats.tainted, 4);
    assert_eq!(stats.concrete, 1);
    assert_eq!(stats.any, 1);
    assert_eq!(stats.dynamic_total, 1);
    assert_eq!(stats.unknown, 1);
    assert_eq!(stats.error, 1);
    assert_eq!(stats.never, 1);
    assert_eq!(
        stats.concrete
            + stats.tainted
            + stats.dynamic_total
            + stats.any
            + stats.unknown
            + stats.error
            + stats.never,
        stats.total_exprs
    );
}

#[test]
fn p1_hof_map_and_array_from_summary_propagation() {
    let bad = r#"
function shout(s) {
    return s.toUpperCase();
}
const mapped = ["a", "b"].map(shout);
mapped[0].toFixed(2);
"#;
    assert!(
        !check_js(bad).is_empty(),
        "expected error on mapped[0].toFixed(2)"
    );

    let bad_from = r#"
function shout(s) {
    return s.toUpperCase();
}
const mapped = Array.from(["a", "b"], shout);
mapped[0].toFixed(2);
"#;
    assert!(
        !check_js(bad_from).is_empty(),
        "expected error on Array.from(shout)[0].toFixed(2)"
    );

    let good = r#"
function shout(s) {
    return s.toUpperCase();
}
const mapped = ["a", "b"].map(shout);
const first = mapped[0].trim();
console.log(first);
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
    assert_eq!(stats_for_js(good).any, 0);
}

#[test]
fn p2_unannotated_fn_assignability_uses_summary() {
    let bad = r#"
function shout(s) {
    return s.toUpperCase();
}
/** @type {(s: string) => number} */
const bad = shout;
console.log(bad);
"#;
    assert!(
        !check_js(bad).is_empty(),
        "expected error assigning shout to (s: string) => number"
    );

    let good = r#"
function shout(s) {
    return s.toUpperCase();
}
/** @type {(s: string) => string} */
const good = shout;
console.log(good("hi"));
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );

    let bad_id = r#"
function id(x) {
    return x;
}
/** @type {(x: string) => number} */
const badId = id;
console.log(badId);
"#;
    assert!(
        !check_js(bad_id).is_empty(),
        "expected error assigning id to (x: string) => number"
    );

    let good_id = r#"
function id(x) {
    return x;
}
/** @type {(x: string) => string} */
const ok1 = id;
/** @type {(x: number) => number} */
const ok2 = id;
console.log(ok1("a"), ok2(1));
"#;
    assert!(
        check_js(good_id).is_empty(),
        "unexpected errors: {:?}",
        check_js(good_id)
    );
}

#[test]
fn p3_multihop_symbolic_method_call_error() {
    let bad = r#"
function shout(s) {
    return s.toUpperCase();
}
function shoutAndFix(s) {
    return shout(s).toFixed(2);
}
shoutAndFix("hello");
"#;
    assert!(
        !check_js(bad).is_empty(),
        "expected error on shout(s).toFixed(2)"
    );

    let good = r#"
function shout(s) {
    return s.toUpperCase();
}
function shoutAndTrim(s) {
    return shout(s).trim();
}
const out = shoutAndTrim("hello");
console.log(out);
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
}

#[test]
fn p5_async_summary_preserves_promise_inner_type() {
    let bad = r#"
async function asyncShout(s) {
    return s.toUpperCase();
}
async function run() {
    const val = await asyncShout("hello");
    val.toFixed(2);
}
run();
"#;
    assert!(
        !check_js(bad).is_empty(),
        "expected error on (await asyncShout('hello')).toFixed(2)"
    );

    let bad_arg = r#"
async function asyncShout(s) {
    return s.toUpperCase();
}
asyncShout(123);
"#;
    assert!(
        !check_js(bad_arg).is_empty(),
        "expected error on asyncShout(123)"
    );

    let good = r#"
async function asyncShout(s) {
    return s.toUpperCase();
}
async function run() {
    const val = await asyncShout("hello");
    return val.trim();
}
void run();
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
    assert_eq!(stats_for_js(good).any, 0);
}

#[test]
fn p6_array_destructuring_param_demands() {
    let bad_elem = r#"
function firstUpper([a]) {
    return a.toUpperCase();
}
firstUpper([123]);
"#;
    assert!(
        !check_js(bad_elem).is_empty(),
        "expected error on firstUpper([123])"
    );

    let bad_non_iter = r#"
function head([a]) {
    return a;
}
head(123);
"#;
    assert!(
        !check_js(bad_non_iter).is_empty(),
        "expected error on head(123)"
    );

    let good = r#"
function firstUpper([a]) {
    return a.toUpperCase();
}
console.log(firstUpper(["hi"]), firstUpper(new Set(["ok"])));
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
}

#[test]
fn p7_unannotated_class_ctor_field_specialization() {
    let bad = r#"
class Holder {
    constructor(x) {
        this.x = x;
    }
    run() {
        return this.x.toUpperCase();
    }
}
new Holder(123).run();
"#;
    assert!(
        !check_js(bad).is_empty(),
        "expected error on new Holder(123).run()"
    );

    let bad_ret = r#"
class Box {
    constructor(v) {
        this.v = v;
    }
    get() {
        return this.v;
    }
}
const b = new Box(123);
b.get().toUpperCase();
"#;
    assert!(
        !check_js(bad_ret).is_empty(),
        "expected error on new Box(123).get().toUpperCase()"
    );

    let good = r#"
class Box {
    constructor(v) {
        this.v = v;
    }
    get() {
        return this.v;
    }
}
const a = new Box("hi");
const b = new Box(123);
console.log(a.get().toUpperCase(), b.get().toFixed(2));
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
    assert_eq!(stats_for_js(good).any, 0);
}

#[test]
fn p10_for_of_param_demands_and_guarded_preservation() {
    let bad_non_iter = r#"
function sumHalf(items) {
    let t = 0;
    for (const x of items) {
        t += x / 2;
    }
    return t;
}
sumHalf(123);
"#;
    assert!(
        !check_js(bad_non_iter).is_empty(),
        "expected error on sumHalf(123)"
    );

    let bad_elem = r#"
function sumHalf(items) {
    let t = 0;
    for (const x of items) {
        t += x / 2;
    }
    return t;
}
sumHalf(["bad"]);
"#;
    assert!(
        !check_js(bad_elem).is_empty(),
        "expected error on sumHalf(['bad'])"
    );

    let good = r#"
function sumHalf(items) {
    let t = 0;
    for (const x of items) {
        t += x / 2;
    }
    return t;
}
function strs(items) {
    for (const x of items) {
        if (typeof x === "string") {
            x.toUpperCase();
        }
    }
}
console.log(sumHalf([10, 20]), sumHalf(new Set([10, 20])), strs([1, "a"]));
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
}

#[test]
fn p11_rest_spread_forwarding_and_concrete_spread_check() {
    let bad_fwd = r#"
/** @param {number} n */
function reqNum(n) {
    return n + 1;
}
function forward(...args) {
    return reqNum(...args);
}
forward("hello");
"#;
    assert!(
        !check_js(bad_fwd).is_empty(),
        "expected error on forward('hello')"
    );

    let bad_concrete = r#"
/** @param {number} n */
function reqNum(n) {
    return n + 1;
}
const xs = ["hello"];
reqNum(...xs);
"#;
    assert!(
        !check_js(bad_concrete).is_empty(),
        "expected error on reqNum(...xs)"
    );

    let good = r#"
/** @param {number} n */
function reqNum(n) {
    return n + 1;
}
function forward(...args) {
    return reqNum(...args);
}
console.log(forward(42).toFixed(2));
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );
}

#[test]
fn p12_object_values_entries_from_entries_and_dom_append_child() {
    let bad_vals = r#"
const vals = Object.values({ a: 1, b: 2 });
vals[0].toUpperCase();
"#;
    assert!(
        !check_js(bad_vals).is_empty(),
        "expected error on Object.values numeric elem"
    );

    let bad_entries = r#"
const entries = Object.entries({ a: 1 });
entries[0][1].toUpperCase();
"#;
    assert!(
        !check_js(bad_entries).is_empty(),
        "expected error on Object.entries numeric val"
    );

    let bad_from = r#"
const obj = Object.fromEntries([["a", 1]]);
obj.a.toUpperCase();
"#;
    assert!(
        !check_js(bad_from).is_empty(),
        "expected error on Object.fromEntries numeric field"
    );

    let bad_dom = r#"<!doctype html><html><body><script>
document.body.appendChild("not-a-node");
</script></body></html>"#;
    assert!(
        !check_html(bad_dom).is_empty(),
        "expected error on appendChild('not-a-node')"
    );

    let good_dom = r#"<!doctype html><html><body><script>
if (document.body) {
    const d = document.body.appendChild(document.createElement("div"));
    d.textContent = "ok";
}
const vals = Object.values({ a: 1, b: 2 });
console.log(vals[0].toFixed(2));
</script></body></html>"#;
    assert!(
        check_html(good_dom).is_empty(),
        "unexpected errors: {:?}",
        check_html(good_dom)
    );
}

#[test]
fn undefined_strict_eq_guard_in_summary() {
    let good = r#"
function f(m) {
    if (m === undefined) return 0;
    return m.x;
}
console.log(f());
console.log(f({ x: "hello" }));
"#;
    assert!(
        check_js(good).is_empty(),
        "unexpected errors: {:?}",
        check_js(good)
    );

    let sig_src =
        "export function f(m) {\n    if (m === undefined) return 0;\n    return m.x;\n}\n";
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test_undef_guard.js"),
        FileKind::Js,
        Arc::<str>::from(sig_src),
        Durability::LOW,
    );
    let hir = lyze_hir::unit_hir(&db, lyze_db::JsUnit::Standalone(file));
    let res = lyze_types::infer_unit(&hir, &lyze_types::InferOptions::default());
    let f_idx = hir
        .bindings
        .iter()
        .position(|b| b.name.as_ref() == "f")
        .expect("f binding");
    let sig = res.store.display(res.binding_types[f_idx]);
    assert!(
        sig.contains("m?: { x: T1 }") && (sig.contains("0 | T1") || sig.contains("T1 | 0")),
        "expected principal signature (m?: {{ x: T1 }}) => 0 | T1, got {sig}"
    );
    let (_, stats) = lyze_check::check_file_with_options_and_stats(
        &db,
        file,
        CheckOptions {
            strict: false,
            strict_null: false,
            strict_throws: false,
            verify_invariants: true,
            certified: false,
        },
    );
    assert_eq!(stats.any, 0, "unexpected any taint: {stats:?}");

    let bad_prim = r#"
function f(m) {
    if (m === undefined) return 0;
    return m.x;
}
f(123);
"#;
    assert!(
        check_js(bad_prim).iter().any(|d| d.0 == "type-mismatch"),
        "expected type-mismatch for f(123), got {:?}",
        check_js(bad_prim)
    );

    let bad_obj = r#"
function f(m) {
    if (m === undefined) return 0;
    return m.x;
}
f({ y: 1 });
"#;
    assert!(
        check_js(bad_obj).iter().any(|d| d.0 == "type-mismatch"),
        "expected type-mismatch for f({{ y: 1 }}), got {:?}",
        check_js(bad_obj)
    );

    let bad_ret = r#"
function f(m) {
    if (m === undefined) return 0;
    return m.x;
}
/** @param {{ x: string } | undefined} u @returns {string} */
export function badCaller(u) {
    return f(u);
}
"#;
    assert!(
        check_js(bad_ret).iter().any(|d| d.0 == "type-mismatch"),
        "expected type-mismatch because f(u) can return 0, got {:?}",
        check_js(bad_ret)
    );

    let two_param = r#"
export function twoParam(a, b) {
    if (a === undefined) return 0;
    return b.x;
}
export const okTwo = twoParam(undefined, 123);
"#;
    let two_diags = check_js(two_param);
    assert!(
        two_diags.iter().all(|d| d.0 != "type-mismatch"),
        "twoParam(undefined, 123) must NOT fail by over-constraining b across a's early return, got {two_diags:?}"
    );
}

#[test]
fn coordinator_round2_regressions() {
    let nested_p2 = r#"
function shout(s) {
    return s.toUpperCase();
}
/** @type {{ fn: (s: string) => number }} */
const badObj = { fn: shout };
console.log(badObj);
"#;
    assert!(
        !check_js(nested_p2).is_empty(),
        "expected error on {{ fn: shout }}"
    );

    let arr_like_and_map_set = r#"
const buf = new Uint8Array(16);
buf.set([0x4d, 0x54, 0x68, 0x64], 0);
const s = new Set();
s.add("alpha");
const arr = Array.from(s);
console.log(arr[0].toUpperCase());
const m = new Map();
m.set("k", 42);
const v = m.get("k");
console.log(v.toFixed(1));
"#;
    assert!(
        check_js(arr_like_and_map_set).is_empty(),
        "unexpected errors: {:?}",
        check_js(arr_like_and_map_set)
    );

    let phi_and_union = r#"
function methodOf(req) {
    return (req.method || "GET").toUpperCase();
}
console.log(methodOf({ method: "post" }), methodOf({}));
"#;
    assert!(
        check_js(phi_and_union).is_empty(),
        "unexpected errors: {:?}",
        check_js(phi_and_union)
    );

    let entries_union = r#"
function readAttrs(flag) {
    const attrs = flag ? { a: 1 } : { b: 2 };
    /** @type {Array<[string, string]>} */
    const entries = Object.entries(attrs);
    return entries;
}
console.log(readAttrs(true));
"#;
    assert!(
        !check_js(entries_union).is_empty(),
        "expected error on Object.entries union numeric value"
    );

    let round3_clean = r#"
function readEntriesClean(flag) {
    const attrs = flag ? { a: "x" } : { b: "y" };
    for (const [k, v] of Object.entries(attrs)) {
        console.log(k.toUpperCase(), v.toUpperCase());
    }
}
function* groupBy(items, aggregates = {}) {
    for (const [name, fn] of Object.entries(aggregates)) {
        yield [name, fn(items)];
    }
}
function variadicUse() {
    /** @param {number} n */
    function takeNum(n) { return n + 1; }
    return takeNum(arguments[0]);
}
function presizedArray(n) {
    const out = new Array(n);
    out[0] = 42;
    return out;
}
console.log(readEntriesClean(true), groupBy([1]), variadicUse(), presizedArray(2));
"#;
    assert!(
        check_js(round3_clean).is_empty(),
        "unexpected errors in round3_clean: {:?}",
        check_js(round3_clean)
    );
}

#[test]
fn redteam_14_items_any_leaks_fp_and_escapes() {
    let reflect_get = "const v = Reflect.get({ a: 1 }, 'a'); console.log(v);\n";
    let eval_src = "const v = eval('1 + 1'); console.log(v);\n";
    let crypto_uuid = "const id = crypto.randomUUID(); console.log(id.toUpperCase());\n";
    let events_src = "import { EventEmitter } from 'node:events'; const ee = new EventEmitter(); ee.on('x', (a) => console.log(a));\n";
    assert_eq!(stats_for_js(reflect_get).any, 0);
    assert_eq!(stats_for_js(eval_src).any, 0);
    assert_eq!(stats_for_js(crypto_uuid).any, 0);
    assert!(
        check_js(crypto_uuid).is_empty(),
        "{:?}",
        check_js(crypto_uuid)
    );
    assert_eq!(stats_for_js(events_src).any, 0);

    let overwritten_fp = r#"
class C {
    constructor(x) { this.x = x; this.x = "ok"; }
    upper() { return this.x.toUpperCase(); }
}
console.log(new C(123).upper());
"#;
    assert!(
        check_js(overwritten_fp).is_empty(),
        "false positive on overwritten ctor field: {:?}",
        check_js(overwritten_fp)
    );

    let rt_promise_then = r#"
function step2(s) { return s.toFixed(2); }
function step1(s) { return step2(s); }
void Promise.resolve("hi").then(step1);
"#;
    assert!(
        !check_js(rt_promise_then).is_empty(),
        "RT-Miss 1: Promise.then(step1)"
    );

    let rt_make_obj = r#"
function makeObj(x) { return { x }; }
makeObj("hi").x.toFixed(2);
"#;
    assert!(
        !check_js(rt_make_obj).is_empty(),
        "RT-Miss 2: makeObj('hi').x.toFixed(2)"
    );

    let rt_make_obj_2hop = r#"
function makeObj(x) { return { x }; }
function bad(s) { return makeObj(s).x.toFixed(2); }
bad("hi");
"#;
    assert!(
        !check_js(rt_make_obj_2hop).is_empty(),
        "RT-Miss 2 (2-hop): bad('hi')"
    );

    let rt_async_2hop = r#"
async function step1(s) { return s.length; }
async function step2(s) { return await step1(s); }
async function run() {
    const n = await step2("hi");
    n.toUpperCase();
}
void run();
"#;
    assert!(
        !check_js(rt_async_2hop).is_empty(),
        "RT-Miss 3: 2-hop async/await"
    );

    let rt_arr_rest_bad = r#"
function f([a, ...rest]) { return rest[0].toUpperCase(); }
f(["ok", 123]);
"#;
    assert!(
        !check_js(rt_arr_rest_bad).is_empty(),
        "RT-Miss 4 bad: f(['ok', 123])"
    );

    let rt_arr_rest_good = r#"
function f([a, ...rest]) { return rest[0].toUpperCase(); }
console.log(f(["ok", "hi"]), f([123, "hi"]));
"#;
    assert!(
        check_js(rt_arr_rest_good).is_empty(),
        "RT-Miss 4 good: {:?}",
        check_js(rt_arr_rest_good)
    );

    let rt_subclass_super = r#"
class Base {
    constructor(x) { this.x = x; }
    upper() { return this.x.toUpperCase(); }
}
class Sub extends Base {
    constructor(x) { super(x); }
}
new Sub(123).upper();
"#;
    assert!(
        !check_js(rt_subclass_super).is_empty(),
        "RT-Miss 5: new Sub(123).upper()"
    );

    let rt_entries_idx = r#"
const ents = Object.entries({ a: 1, b: 2 });
ents[0][1].toUpperCase();
"#;
    assert!(
        !check_js(rt_entries_idx).is_empty(),
        "RT-Miss 6: ents[0][1].toUpperCase()"
    );

    let rt_reassign = r#"
function shout(s) { return s.toUpperCase(); }
/** @type {(s: string) => number} */
let f = (s) => s.length;
f = shout;
console.log(f);
"#;
    assert!(!check_js(rt_reassign).is_empty(), "RT-Miss 7: f = shout");

    let rt_arr_lit = r#"
function shout(s) { return s.toUpperCase(); }
/** @type {Array<(s: string) => number>} */
const arr = [shout];
console.log(arr);
"#;
    assert!(!check_js(rt_arr_lit).is_empty(), "RT-Miss 8: [shout]");

    let rt_arr_union = r#"
function shout(s) { return s.toUpperCase(); }
/** @type {Array<number | ((s: string) => number)>} */
const arr = [1, shout];
console.log(arr);
"#;
    assert!(!check_js(rt_arr_union).is_empty(), "RT-Miss 9: [1, shout]");

    let nested_2 = r#"
function make(x) { return { a: { b: x } }; }
const r = make("hi").a.b.toFixed(2);
console.log(r);
"#;
    assert!(
        !check_js(nested_2).is_empty(),
        "R2_SymObj 2-level nested object"
    );

    let nested_3 = r#"
function make3(x) { return { a: { b: { c: x } } }; }
const r = make3("hi").a.b.c.toFixed(2);
console.log(r);
"#;
    assert!(
        !check_js(nested_3).is_empty(),
        "R2_SymObj 3-level nested object"
    );
}
