use super::*;

#[test]
fn slice1_dual_view_predicate_alias_and_sync_callbacks() {
    let (hir_dv, res_dv) = infer_js(
        "let x = null;\nx = 'hello';\nx.length;\n",
        InferOptions::default(),
    );
    let x_idx = hir_dv
        .bindings
        .iter()
        .position(|b| &*b.name == "x")
        .unwrap();
    assert_eq!(
        res_dv.store.display(res_dv.binding_init_types[x_idx]),
        "null"
    );
    assert_eq!(
        res_dv.store.display(res_dv.binding_types[x_idx]),
        "\"hello\" | null"
    );
    assert_eq!(last_ref_display(&hir_dv, &res_dv, "x"), "\"hello\"");
    assert!(res_dv.diagnostics.is_empty());

    let (_, res_neg) = infer_js(
        "let x = null;\nif (Math.random() > 0.5) { x = 'hello'; }\nx.length;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_neg), vec![TypeDiagCode::NullableAccess]);

    let (hir_coal, res_coal) = infer_js(
        "let s = 'a';\ns = 'b';\ns = 'c';\ns = 'd';\ns = 'e';\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_coal, &res_coal, "s"), "string");
    assert_eq!(
        res_coal.store.display(res_coal.binding_init_types[0]),
        "\"a\""
    );

    let (hir_pred, res_pred) = infer_js(
        "function f(x, y) {\n  const ok = typeof x === 'string' && y !== null;\n  if (ok) {\n    const xl = x.length;\n    const ys = y;\n  }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(
        binding_display(&hir_pred, &res_pred, "xl"),
        "number (>= 0, int)"
    );
    assert!(res_pred.diagnostics.is_empty());

    let (hir_stale, res_stale) = infer_js(
        "function g(x) {\n  let y = localStorage.getItem('k');\n  const ok = typeof x === 'string' && y !== null;\n  y = null;\n  if (ok) {\n    const a = x.length;\n    const b = y.length;\n  }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(
        binding_display(&hir_stale, &res_stale, "a"),
        "number (>= 0, int)"
    );
    assert_eq!(diag_codes(&res_stale), vec![TypeDiagCode::NullableAccess]);

    let (_, res_sync) = infer_js(
        "const items = ['a', 'b'];\nlet prefix = 'id_';\nconst ids = items.map(s => prefix.toUpperCase() + s);\nprefix = null;\n",
        InferOptions::default(),
    );
    assert!(
        res_sync.diagnostics.is_empty(),
        "sync callback should preserve flow type: {:?}",
        res_sync.diagnostics
    );

    let (_, res_esc) = infer_js(
        "let prefix = localStorage.getItem('p');\nif (prefix) {\n  setTimeout(() => prefix.toUpperCase(), 0);\n}\nprefix = null;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_esc), vec![TypeDiagCode::NullableAccess]);
}

#[test]
fn slice2_num_domain_math_and_nan_provenance() {
    let (hir, res) = infer_js(
        "function clamp(raw) {\n  if (typeof raw !== 'string') return 0;\n  const r = Math.random();\n  const roll = Math.floor(Math.random() * 10);\n  const n = Number(raw);\n  const c = n < 0 ? 0 : n > 1 ? 1 : n;\n  return c;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "r"), "number ([0, 1))");
    assert_eq!(binding_display(&hir, &res, "roll"), "number ([0, 9], int)");
    assert_eq!(binding_display(&hir, &res, "c"), "number ([0, 1] | NaN)");

    let (hir2, res2) = infer_js(
        "function f(x) {\n  if (typeof x !== 'number') return 0;\n  if (x > 10 || x < 0) throw new Error('range');\n  const scaled = x * 10;\n  return scaled;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir2, &res2, "scaled"), "number ([0, 100])");

    let (hir3, res3) = infer_js(
        "function g(x) {\n  if (typeof x !== 'number') return 0;\n  if (x === 0) return 0;\n  const nz = x;\n  return nz;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir3, &res3, "nz"), "number (!= 0)");

    let nd_div = NumDomain::closed(-20.0, 20.0, true, NanState::Absent);
    let nd_mod = nd_div.rem(&NumDomain::singleton(3.0));
    assert_eq!(nd_mod.display(false), "number ([-2, 2], int)");
}

#[test]
fn slice2_loop_widening_string_regex_bigint_and_symbol() {
    let (hir_loop, res_loop) = infer_js(
        "for (let i = 0; i < 10; i++) {\n  const cur = i;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(
        binding_display(&hir_loop, &res_loop, "cur"),
        "number ([0, 9], int)"
    );

    let (hir_str, res_str) = infer_js(
        "function f(raw, slug, portStr) {\n  if (typeof raw !== 'string' || raw.length === 0) return;\n  const t = raw.trim();\n  const tl = t.length;\n  if (typeof slug !== 'string') return;\n  const url = `https://cdn.example.com/u/${slug}.json`;\n  if (typeof portStr !== 'string' || !/^[1-9]\\d{0,4}$/.test(portStr)) return;\n  const port = Number(portStr);\n}\n",
        InferOptions::default(),
    );
    assert_eq!(
        binding_display(&hir_str, &res_str, "tl"),
        "number (>= 0, int)"
    );
    assert_eq!(
        binding_display(&hir_str, &res_str, "url"),
        "`https://cdn.example.com/u/${string}.json`"
    );
    assert_eq!(
        binding_display(&hir_str, &res_str, "port"),
        "number ([0, 99999], int)"
    );

    let (hir_bi, res_bi) = infer_js(
        "function b(x) {\n  if (typeof x !== 'bigint') return;\n  if (x === 0n) return;\n  const nz = x;\n  if (x >= 0n) {\n    const pos = x;\n  }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_bi, &res_bi, "nz"), "bigint (!= 0n)");
    assert_eq!(binding_display(&hir_bi, &res_bi, "pos"), "bigint (>= 1n)");

    let (hir_sym, res_sym) = infer_js(
        "const UNSET = Symbol('unset');\nfunction s() {\n  let slot = Math.random() > 0.5 ? UNSET : 'ready';\n  if (slot === UNSET) {\n    slot = 'ready';\n  }\n  const done = slot;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_sym, &res_sym, "done"), "\"ready\"");
}

#[test]
fn slice3_polymorphic_add_and_divide_and_throws() {
    let (hir_add, res_add) = infer_js(
        "const add = (a, b) => a + b;\nconst a1 = add(Math.random(), 5);\nconst a2 = add('id_', 42);\nconst a3 = add(10n, 1);\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_add, &res_add, "a1"), "number ([5, 6))");
    assert_eq!(binding_display(&hir_add, &res_add, "a2"), "\"id_42\"");
    assert_eq!(
        diag_codes(&res_add),
        vec![
            TypeDiagCode::CannotInferType,
            TypeDiagCode::CannotInferType,
            TypeDiagCode::AlwaysThrows
        ]
    );

    let (hir_div, res_div) = infer_js(
        "function divide(a, b) {\n  console.debug('div', a, b);\n  if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('nums');\n  if (b === 0) throw new RangeError('b cannot be 0');\n  return a / b;\n}\nconst ok = divide(10, 2);\nconst badZero = divide(10, 0);\nconst badType = divide('x', 2);\nfunction use(width) {\n  if (typeof width !== 'number') return 0;\n  return divide(10, width);\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_div, &res_div, "ok"), "5");
    assert_eq!(
        diag_codes(&res_div),
        vec![TypeDiagCode::AlwaysThrows, TypeDiagCode::AlwaysThrows]
    );
    assert!(res_div.diagnostics[0].message.contains("RangeError"));
    assert!(res_div.diagnostics[0].message.contains("b cannot be 0"));
    assert!(res_div.diagnostics[1].message.contains("TypeError"));

    let call_throws_vals: Vec<&CallThrowInfo> = res_div.call_throws.values().collect();
    assert!(
        call_throws_vals
            .iter()
            .any(|c| matches!(c, CallThrowInfo::Never))
    );
    assert!(call_throws_vals.iter().any(
        |c| matches!(c, CallThrowInfo::May(errs) if errs.iter().any(|e| &**e == "RangeError"))
    ));

    let (hir_scale, res_scale) = infer_js(
        "function scale(b) {\n  if (b > 10 || b < 0) throw new RangeError('range');\n  return b * 10;\n}\nconst s1 = scale(Math.random());\nconst s2 = scale(15);\n",
        InferOptions::default(),
    );
    assert_eq!(
        binding_display(&hir_scale, &res_scale, "s1"),
        "number ([0, 10))"
    );
    assert_eq!(
        diag_codes(&res_scale),
        vec![TypeDiagCode::CannotInferType, TypeDiagCode::AlwaysThrows]
    );

    let (hir_clamp, res_clamp) = infer_js(
        "function clamp(x, lo, hi) {\n  if (lo > hi) throw new RangeError('bad bounds');\n  if (x < lo) return lo;\n  if (x > hi) return hi;\n  return x;\n}\nconst c1 = clamp(10, 0, 100);\nconst c2 = clamp(10, 100, 0);\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_clamp, &res_clamp, "c1"), "10");
    assert_eq!(
        diag_codes(&res_clamp),
        vec![
            TypeDiagCode::CannotInferType,
            TypeDiagCode::CannotInferType,
            TypeDiagCode::CannotInferType,
            TypeDiagCode::AlwaysThrows
        ]
    );
}

#[test]
fn slice3_inline_throws_assert_predicate_try_catch_and_fail() {
    let (_, res_bi) = infer_js(
        "const a = 10n + 1;\nconst b = 10n / 0n;\nconst c = 10n % 0n;\nconst d = 10n ** -1n;\nconst s = Symbol('k');\nconst t = `${s}`;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_bi).len(), 5);
    assert!(
        diag_codes(&res_bi)
            .iter()
            .all(|&c| c == TypeDiagCode::AlwaysThrows)
    );

    let (hir_pred, res_pred) = infer_js(
        "function isStr(x) {\n  return typeof x === 'string';\n}\nfunction usePred(v) {\n  if (isStr(v)) {\n    const len = v.length;\n    return len;\n  }\n  return 0;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(
        binding_display(&hir_pred, &res_pred, "len"),
        "number (>= 0, int)"
    );
    assert!(res_pred.diagnostics.is_empty());

    let (hir_fail, res_fail) = infer_js(
        "function fail(msg) {\n  throw new Error(msg);\n}\nfunction requirePort(cfg) {\n  return cfg.port ?? fail('missing');\n}\nconst p1 = requirePort({ port: 8080 });\nconst p2 = requirePort({});\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_fail, &res_fail, "p1"), "number");
    assert!(
        res_fail
            .call_throws
            .values()
            .any(|c| matches!(c, CallThrowInfo::Never))
    );
    assert!(
        !res_fail
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::AlwaysThrows)
    );

    let (hir_try, res_try) = infer_js(
        "function safe(a, b) {\n  try {\n    if (b === 0) throw new RangeError('zero');\n    if (typeof a !== 'number') throw new TypeError('num');\n    return a / b;\n  } catch (e) {\n    const caught = e;\n    if (e instanceof RangeError) return 0;\n    throw e;\n  }\n}\n",
        InferOptions::default(),
    );
    let caught_disp = binding_display(&hir_try, &res_try, "caught");
    assert!(caught_disp.contains("RangeError"), "got {caught_disp}");
    assert!(caught_disp.contains("TypeError"), "got {caught_disp}");
}

#[test]
fn slice4_temporal_closures_and_loop_cells() {
    let (_, res_prior) = infer_js(
        "let db = null;\ndb = { close() {} };\nwindow.addEventListener('unload', () => db.close());\n",
        InferOptions::default(),
    );
    assert!(
        res_prior.diagnostics.is_empty(),
        "prior null write should not trigger nullable-access: {:?}",
        res_prior.diagnostics
    );

    let (_, res_post) = infer_js(
        "let tok = 'ok';\nsetTimeout(() => tok.trim(), 0);\ntok = null;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_post), vec![TypeDiagCode::NullableAccess]);

    let (_, res_let_loop) = infer_js(
        "const items = ['a', 'b', 'c'];\nfor (let i = 0; i < items.length; i++) {\n  setTimeout(() => items[i].trim(), 0);\n}\n",
        InferOptions {
            strict: true,
            ..InferOptions::default()
        },
    );
    assert!(
        res_let_loop.diagnostics.is_empty(),
        "for-let per-iteration cell should keep items[i] in-bounds: {:?}",
        res_let_loop.diagnostics
    );

    let (_, res_var_loop) = infer_js(
        "const items = ['a', 'b', 'c'];\nfor (var i = 0; i < items.length; i++) {\n  setTimeout(() => items[i].trim(), 0);\n}\n",
        InferOptions {
            strict: true,
            ..InferOptions::default()
        },
    );
    assert_eq!(
        diag_codes(&res_var_loop),
        vec![TypeDiagCode::NullableAccess],
        "for-var shared cell should widen i and catch possibly undefined items[i]"
    );
}

#[test]
fn slice4_array_facts_bounds_reduce_split_and_alias_invalidation() {
    let strict = InferOptions {
        strict: true,
        ..InferOptions::default()
    };

    let (hir_loop, res_loop) = infer_js(
        "const arr = ['a', 'b'];\nfor (let i = 0; i < arr.length; i++) {\n  const item = arr[i];\n}\n",
        strict.clone(),
    );
    assert_eq!(binding_display(&hir_loop, &res_loop, "item"), "string");

    let (hir_float, res_float) = infer_js(
        "const arr = ['a', 'b'];\nconst item = arr[Math.random() * arr.length];\n",
        strict.clone(),
    );
    assert_eq!(
        binding_display(&hir_float, &res_float, "item"),
        "string | undefined"
    );

    let (hir_alias, res_alias) = infer_js(
        "const arr = ['a', 'b'];\nconst alias = arr;\nalias.pop();\nconst afterPop = arr[1];\n",
        strict.clone(),
    );
    assert_eq!(
        binding_display(&hir_alias, &res_alias, "afterPop"),
        "string | undefined"
    );

    let (_, res_empty_reduce) = infer_js(
        "const empty = [];\nempty.reduce((a, b) => a + b);\n",
        InferOptions::default(),
    );
    assert_eq!(
        diag_codes(&res_empty_reduce),
        vec![TypeDiagCode::AlwaysThrows]
    );

    let (_, res_one_reduce) = infer_js(
        "const one = [1];\none.reduce((a, b) => a + b);\n",
        InferOptions::default(),
    );
    assert!(res_one_reduce.diagnostics.is_empty());
    assert!(
        res_one_reduce
            .call_throws
            .values()
            .any(|t| matches!(t, CallThrowInfo::Never))
    );

    let (hir_split, res_split) = infer_js(
        "function parse(addr) {\n  if (typeof addr !== 'string' || !addr.includes(':')) return;\n  const [host, portStr] = addr.split(':');\n}\n",
        strict,
    );
    assert_eq!(binding_display(&hir_split, &res_split, "host"), "string");
    assert_eq!(binding_display(&hir_split, &res_split, "portStr"), "string");
}

#[test]
fn slice4_freeze_map_has_and_fresh_obj_key() {
    let (_, res_freeze) = infer_js(
        "const cfg = { a: 1 };\nObject.freeze(cfg);\ncfg.a = 2;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_freeze), vec![TypeDiagCode::AlwaysThrows]);

    let (hir_map, res_map) = infer_js(
        "function lookup(cache, key) {\n  const m = new Map();\n  m.set('ok', 'ping');\n  const hit = m.get('ok');\n  if (!m.has(key)) m.set(key, 'pong');\n  const after = m.get(key);\n  const fresh = m.get({ id: 1 });\n}\n",
        InferOptions::default(),
    );
    let hit_disp = binding_display(&hir_map, &res_map, "hit");
    assert!(
        !hit_disp.contains("undefined"),
        "expected non-undefined hit, got {hit_disp}"
    );
    let after_disp = binding_display(&hir_map, &res_map, "after");
    assert!(
        !after_disp.contains("undefined"),
        "expected non-undefined after, got {after_disp}"
    );
    assert_eq!(binding_display(&hir_map, &res_map, "fresh"), "undefined");
}

#[test]
fn slice4_class_private_typestate_and_tuple_correlation() {
    let (hir_ts, res_ts) = infer_js(
        "class Session {\n  #state = 'closed';\n  tryOpen(tok) {\n    if (!tok) return false;\n    this.#state = 'open';\n    return true;\n  }\n  send(msg) {\n    if (this.#state !== 'open') throw new Error('Session closed');\n    return msg.length;\n  }\n  close() { this.#state = 'closed'; }\n}\nfunction flow(tok, unknownHook) {\n  const s = new Session();\n  if (!s.tryOpen(tok)) return 0;\n  console.log(s);\n  s.send('hi');\n  unknownHook(s);\n  s.send('after-hook');\n  s.close();\n  s.send('after-close');\n}\n",
        InferOptions::default(),
    );
    let _ = hir_ts;
    let always_count = res_ts
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::AlwaysThrows)
        .count();
    assert!(
        always_count >= 1,
        "expected AlwaysThrows after close(), got {:?}",
        res_ts.diagnostics
    );
    assert!(
        res_ts
            .call_throws
            .values()
            .any(|t| matches!(t, CallThrowInfo::Never)),
        "expected s.send('hi') after tryOpen to be Never: {:?}",
        res_ts.call_throws
    );
    assert!(
        res_ts
            .call_throws
            .values()
            .any(|t| matches!(t, CallThrowInfo::May(_))),
        "expected s.send('after-hook') after opaque hook to be May: {:?}",
        res_ts.call_throws
    );

    let (_, res_before_open) = infer_js(
        "class Session {\n  #state = 'closed';\n  send(msg) {\n    if (this.#state !== 'open') throw new Error('Session closed');\n    return msg.length;\n  }\n}\nconst s = new Session();\ns.send('boom');\n",
        InferOptions::default(),
    );
    assert_eq!(
        diag_codes(&res_before_open),
        vec![TypeDiagCode::AlwaysThrows]
    );

    let (hir_tup, res_tup) = infer_js(
        "const res = Math.random() > 0.5 ? [{ id: 1 }, null] : [null, new Error('fail')];\n",
        InferOptions::default(),
    );
    let _ = hir_tup;
    assert!(res_tup.diagnostics.is_empty());
}

#[test]
fn slice_v1_promise_reject_typeparam_narrow_and_proxy() {
    let (hir_rej, res_rej) = infer_js(
        "/** @template T @param {T} x @returns {Promise<T>} */\nfunction maybeReject(x) {\n  if (!x) return Promise.reject(new Error('missing'));\n  return Promise.resolve(x);\n}\nconst p = Promise.reject(new Error('boom'));\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_rej, &res_rej, "p"), "Promise<never>");
    assert!(
        res_rej.diagnostics.is_empty(),
        "unexpected diags: {:?}",
        res_rej.diagnostics
    );

    let (hir_clone, res_clone) = infer_js(
        "/** @template T @param {T} entity @returns {T} */\nfunction cloneEntity(entity) {\n  if (Array.isArray(entity)) return /** @type {T} */ (entity.map((item) => cloneEntity(item)));\n  if (typeof entity === 'object' && entity !== null) {\n    /** @type {Record<string, unknown>} */\n    const out = {};\n    for (const [k, v] of Object.entries(entity)) { out[k] = Array.isArray(v) ? v.slice() : v; }\n    return /** @type {T} */ (out);\n  }\n  return entity;\n}\n/** @template {{ id: string }} T */\nclass Repo {\n  /** @type {Map<string, T>} */\n  #records = new Map();\n  /** @param {string} id @returns {T} */\n  getById(id) {\n    const rec = this.#records.get(id);\n    if (!rec) throw new Error('missing');\n    return cloneEntity(rec);\n  }\n}\n",
        InferOptions::default(),
    );
    let _ = hir_clone;
    assert!(
        res_clone.diagnostics.is_empty(),
        "unexpected diags: {:?}",
        res_clone.diagnostics
    );

    let (hir_proxy, res_proxy) = infer_js(
        "/** @template T @param {T} target @returns {T} */\nfunction wrap(target) {\n  return new Proxy(target, {});\n}\n",
        InferOptions::default(),
    );
    let _ = hir_proxy;
    assert!(
        res_proxy.diagnostics.is_empty(),
        "unexpected diags: {:?}",
        res_proxy.diagnostics
    );
}
