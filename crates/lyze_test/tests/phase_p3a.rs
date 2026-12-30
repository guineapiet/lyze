use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
use lyze_types::{InferOptions, infer_unit};

fn check_js(src: &str, strict: bool) -> Vec<(String, String)> {
    let db = RootDatabase::default();
    let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
        .durability(Durability::LOW)
        .new(&db);
    let hir = lyze_hir::unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
        .diagnostics
        .into_iter()
        .map(|d| (d.code.as_str().to_string(), d.message))
        .collect()
}

fn check_js_pair(a_name: &str, a_src: &str, b_name: &str, b_src: &str) -> Vec<(String, String)> {
    let db = RootDatabase::default();
    let a_file = SourceFile::builder(
        PathBuf::from(format!("/{a_name}")),
        FileKind::Js,
        Arc::from(a_src),
    )
    .durability(Durability::LOW)
    .new(&db);
    let b_file = SourceFile::builder(
        PathBuf::from(format!("/{b_name}")),
        FileKind::Js,
        Arc::from(b_src),
    )
    .durability(Durability::LOW)
    .new(&db);
    let hir_a = lyze_hir::unit_hir(&db, JsUnit::Standalone(a_file));
    let res_a = infer_unit(&hir_a, &InferOptions::default());
    let hir_b = lyze_hir::unit_hir(&db, JsUnit::Standalone(b_file));
    let mut imported_types = Vec::new();
    for (i, b) in hir_b.bindings.iter().enumerate() {
        if let Some((_, exp)) = res_a
            .exports
            .iter()
            .find(|(k, _)| k.as_ref() == b.name.as_ref())
        {
            imported_types.push((lyze_hir::BindingId(i as u32), exp.clone()));
        }
    }
    let res_b = infer_unit(
        &hir_b,
        &InferOptions {
            imported_types,
            ..InferOptions::default()
        },
    );
    res_b
        .diagnostics
        .into_iter()
        .map(|d| (d.code.as_str().to_string(), d.message))
        .collect()
}

#[test]
fn plain_js_arity_vs_declared_jsdoc_arity() {
    let plain = check_js(
        "class Foo { bar(a, b) { return a + b; } }
         const f = new Foo();
         f.bar(1);
         f.bar(1, 2, 3);
         function g(x) { return x; }
         g();
         g(1, 2);",
        false,
    );
    assert!(
        !plain.iter().any(|(c, _)| c == "wrong-arity"),
        "unexpected wrong-arity in plain JS: {plain:?}"
    );

    let declared = check_js(
        "/** @param {number} a @param {number} b */
         function h(a, b) { return a + b; }
         h(1);
         h(1, 2, 3);",
        false,
    );
    let arity_count = declared.iter().filter(|(c, _)| c == "wrong-arity").count();
    assert_eq!(arity_count, 2, "expected 2 wrong-arity diags: {declared:?}");
}

#[test]
fn class_requires_new_not_constructible_and_abstract() {
    let no_new = check_js(
        "class Packet { constructor(size) { this.size = size; } }
         const p = Packet(16);",
        false,
    );
    assert!(
        no_new.iter().any(|(c, _)| c == "class-requires-new"),
        "expected class-requires-new: {no_new:?}"
    );

    let arrow_new = check_js(
        "const make = () => ({ ok: true });
         const w = new make();",
        false,
    );
    assert!(
        arrow_new.iter().any(|(c, _)| c == "not-constructible"),
        "expected not-constructible on arrow: {arrow_new:?}"
    );

    let async_new = check_js(
        "async function load() { return 1; }
         const x = new load();",
        false,
    );
    assert!(
        async_new.iter().any(|(c, _)| c == "not-constructible"),
        "expected not-constructible on async fn: {async_new:?}"
    );

    let method_new = check_js(
        "class Svc { run() { return 1; } }
         const s = new Svc();
         const x = new s.run();",
        false,
    );
    assert!(
        method_new.iter().any(|(c, _)| c == "not-constructible"),
        "expected not-constructible on method: {method_new:?}"
    );

    let abs_new = check_js(
        "/** @abstract */
         class Base { send(x) { return x; } }
         const b = new Base();",
        false,
    );
    assert!(
        abs_new.iter().any(|(c, _)| c == "abstract-instantiation"),
        "expected abstract-instantiation: {abs_new:?}"
    );
}

#[test]
fn unbound_method_detection_and_precision_guardrails() {
    let bare = check_js(
        "class Bus {
           constructor() { this.handlers = []; }
           emit(e) { this.handlers.push(e); }
         }
         const bus = new Bus();
         const emit = bus.emit;
         emit('ready');",
        false,
    );
    assert!(
        bare.iter().any(|(c, _)| c == "unbound-method"),
        "expected unbound-method on bare call: {bare:?}"
    );

    let map_no_this = check_js(
        "class Formatter {
           constructor(p) { this.prefix = p; }
           format(item) { return this.prefix + item; }
         }
         const fmt = new Formatter('> ');
         ['a'].map(fmt.format);",
        false,
    );
    assert!(
        map_no_this.iter().any(|(c, _)| c == "unbound-method"),
        "expected unbound-method on map without thisArg: {map_no_this:?}"
    );

    let map_with_this = check_js(
        "class Formatter {
           constructor(p) { this.prefix = p; }
           format(item) { return this.prefix + item; }
         }
         const fmt = new Formatter('> ');
         ['a'].map(fmt.format, fmt);",
        false,
    );
    assert!(
        !map_with_this.iter().any(|(c, _)| c == "unbound-method"),
        "unexpected unbound-method when thisArg passed: {map_with_this:?}"
    );

    let bound = check_js(
        "class Bus {
           constructor() { this.handlers = []; }
           emit(e) { this.handlers.push(e); }
         }
         const bus = new Bus();
         const emit = bus.emit.bind(bus);
         emit('ready');",
        false,
    );
    assert!(
        !bound.iter().any(|(c, _)| c == "unbound-method"),
        "unexpected unbound-method after .bind(): {bound:?}"
    );

    let dynamic_hof = check_js(
        "class App {
           constructor() { this.routes = []; }
           del(r) { this.routes.push(r); }
         }
         function wrap(fn) { return fn; }
         const app = new App();
         wrap(app.del);",
        false,
    );
    assert!(
        !dynamic_hof.iter().any(|(c, _)| c == "unbound-method"),
        "unexpected unbound-method passing to dynamic param: {dynamic_hof:?}"
    );
}

#[test]
fn param_field_deltas_and_narrowing_invalidation() {
    let buggy = check_js(
        "function closeConn(conn) { conn.socket = null; }
         const conn = { socket: { write(m) { return m; } } };
         if (conn.socket !== null) {
           closeConn(conn);
           conn.socket.write('ping');
         }",
        false,
    );
    assert!(
        buggy.iter().any(|(c, _)| c == "nullable-access"),
        "expected nullable-access after param mutation: {buggy:?}"
    );

    let fixed = check_js(
        "function closeConn(conn) { conn.socket = null; }
         const conn = { socket: { write(m) { return m; } } };
         if (conn.socket !== null) {
           closeConn(conn);
           if (conn.socket !== null) {
             conn.socket.write('ping');
           }
         }",
        false,
    );
    assert!(
        !fixed.iter().any(|(c, _)| c == "nullable-access"),
        "unexpected nullable-access on re-checked fixed code: {fixed:?}"
    );
    let imp_count = fixed
        .iter()
        .filter(|(c, _)| c == "impossible-comparison")
        .count();
    assert!(
        imp_count <= 1,
        "post-call re-check should not emit stale impossible-comparison: {fixed:?}"
    );

    let await_invalidation = check_js(
        "function teardown(state) {
           state.client = null;
           return Promise.resolve();
         }
         async function run() {
           const state = { client: { send(v) { return v; } } };
           if (state.client !== null) {
             await teardown(state);
             state.client.send('ok');
           }
         }
         run();",
        false,
    );
    assert!(
        await_invalidation
            .iter()
            .any(|(c, _)| c == "nullable-access"),
        "expected nullable-access after await teardown: {await_invalidation:?}"
    );
}

#[test]
fn require_object_coercible_in_summary_eval() {
    let buggy = check_js_pair(
        "cli.mjs",
        "export function readAlias(opts) { return opts.alias.verbose; }",
        "index.mjs",
        "import { readAlias } from './cli.mjs';
         const flag = readAlias({ alias: null });
         if (!flag) console.log('missing');",
    );
    assert!(
        buggy.iter().any(|(c, _)| c == "always-throws"),
        "expected always-throws for nullish property deref: {buggy:?}"
    );

    let fixed = check_js_pair(
        "cli.mjs",
        "export function readAlias(opts) {
           if (opts.alias === null) return 'v';
           return opts.alias.verbose;
         }",
        "index.mjs",
        "import { readAlias } from './cli.mjs';
         const flag = readAlias({ alias: null });
         if (flag !== 'v') console.log('bad');",
    );
    assert!(
        !fixed.iter().any(|(c, _)| c == "always-throws"),
        "unexpected always-throws on guarded summary: {fixed:?}"
    );
}
