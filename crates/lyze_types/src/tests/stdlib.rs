use super::*;

#[test]
fn wave2_infer_new_callee_and_stdlib_integration() {
    let (hir_err, res_err) = infer_js(
        "const err = new RangeError('msg');\n",
        InferOptions::default(),
    );
    assert!(res_err.diagnostics.is_empty());
    assert_eq!(binding_display(&hir_err, &res_err, "err"), "RangeError");
    let range_err_disp = last_ref_display(&hir_err, &res_err, "RangeError");
    assert_ne!(
        range_err_disp, "unknown",
        "expected RangeError callee to be recorded, got unknown"
    );

    let (hir_dom, res_dom) = infer_js(
        "const canvas = document.createElement('canvas');\nconst ctx = canvas.getContext('2d');\nconst w = canvas.width;\ncanvas.addEventListener('click', (e) => console.log(e));\nconst video = document.querySelector('video');\nconst dlg = document.createElement('dialog');\nconst ws = new WebSocket('wss://example.com');\nws.send('hi');\nconst rs = ws.readyState;\nconst io = new IntersectionObserver((entries) => console.log(entries));\nio.disconnect();\nconst ac = new AbortController();\nac.abort();\nconst ab = ac.signal.aborted;\nconst fmt = new Intl.NumberFormat('en-US');\nconst formatted = fmt.format(42);\nconst buf = new Float32Array(16);\nconst bl = buf.byteLength;\nconst audio = new AudioContext();\nconst st = audio.state;\n",
        InferOptions::default(),
    );
    assert_eq!(
        diag_codes(&res_dom),
        vec![TypeDiagCode::MayThrow],
        "expected only WebSocket MayThrow, got: {:?}",
        res_dom.diagnostics
    );
    assert_eq!(
        binding_display(&hir_dom, &res_dom, "canvas"),
        "HTMLCanvasElement"
    );
    assert_eq!(binding_display(&hir_dom, &res_dom, "w"), "number");
    assert_eq!(
        binding_display(&hir_dom, &res_dom, "video"),
        "HTMLVideoElement | null"
    );
    assert_eq!(
        binding_display(&hir_dom, &res_dom, "dlg"),
        "HTMLDialogElement"
    );
    assert_eq!(binding_display(&hir_dom, &res_dom, "ws"), "WebSocket");
    assert_eq!(binding_display(&hir_dom, &res_dom, "ab"), "boolean");
    assert_eq!(binding_display(&hir_dom, &res_dom, "bl"), "number");
    assert_eq!(binding_display(&hir_dom, &res_dom, "audio"), "AudioContext");
    assert_eq!(binding_display(&hir_dom, &res_dom, "formatted"), "string");
    let _ = (
        binding_display(&hir_dom, &res_dom, "ctx"),
        binding_display(&hir_dom, &res_dom, "rs"),
        binding_display(&hir_dom, &res_dom, "st"),
    );

    let (_, res_bad) = infer_js(
        "const canvas = document.createElement('canvas');\ncanvas.nonExistentMethod();\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_bad), vec![TypeDiagCode::PropertyNotFound]);
}

#[test]
fn curated_builtins_do_not_shadow_stdlib_static_or_instance_members() {
    let (hir, res) = infer_js(
        "const sig = AbortSignal.timeout(5000);\n\
         sig.throwIfAborted();\n\
         const aborted = AbortSignal.abort();\n\
         const anySig = AbortSignal.any([sig, aborted]);\n\
         const canParse = URL.canParse('https://example.com');\n\
         const resp = Response.json({ ok: true });\n\
         const now = Date.now();\n\
         const iterSym = Symbol.iterator;\n\
         const grouped = Object.groupBy([1, 2], (x) => String(x));\n\
         const wr = Promise.withResolvers();\n\
         const fmt = new Intl.NumberFormat('en-US').format(42);\n\
         console.log(sig, anySig, canParse, resp, now, iterSym, grouped, wr, fmt);\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected zero diagnostics, got: {:?}",
        res.diagnostics
    );
    assert_eq!(binding_display(&hir, &res, "sig"), "AbortSignal");
    assert_eq!(binding_display(&hir, &res, "aborted"), "AbortSignal");
    assert_eq!(binding_display(&hir, &res, "anySig"), "AbortSignal");
    assert_eq!(binding_display(&hir, &res, "canParse"), "boolean");
    assert_eq!(binding_display(&hir, &res, "resp"), "Response");
    assert_eq!(
        binding_display(&hir, &res, "now"),
        "number ([0, 8640000000000000], int)"
    );
    assert_eq!(binding_display(&hir, &res, "fmt"), "string");

    let (_, bad) = infer_js("AbortSignal.doesNotExist();\n", InferOptions::default());
    assert_eq!(diag_codes(&bad), vec![TypeDiagCode::PropertyNotFound]);
}

#[test]
fn dom_exception_nominal_hierarchy() {
    let mut store = TypeStore::new();
    let _ = builtins::builtin_globals(&mut store, EnvKind::Browser);
    let err = store
        .stdlib_nominal_by_name("Error")
        .expect("Error nominal");
    let dom = store
        .stdlib_nominal_by_name("DOMException")
        .expect("DOMException nominal");
    for name in [
        "AbortError",
        "NotAllowedError",
        "InvalidCharacterError",
        "DataCloneError",
        "QuotaExceededError",
    ] {
        let sub = store.stdlib_nominal_by_name(name).expect(name);
        assert!(
            store.is_nominal_subtype(sub, dom),
            "{name} must be subtype of DOMException"
        );
        assert!(
            store.is_nominal_subtype(sub, err),
            "{name} must be subtype of Error"
        );
    }
    assert!(store.is_nominal_subtype(dom, err));
}

#[test]
fn promise_rejections_and_builtin_sync_throws() {
    let (_, res_uncaught) = infer_js(
        "const res = await fetch('/api');\nconsole.log(res.status);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_uncaught), vec![TypeDiagCode::MayThrow]);
    assert!(
        res_uncaught.diagnostics[0]
            .message
            .contains("AbortError | NotAllowedError | TypeError"),
        "unexpected message: {}",
        res_uncaught.diagnostics[0].message
    );

    let (hir_bound, res_bound) = infer_js(
        "const p = fetch('/api');\nconst res = await p;\nconsole.log(res.status);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_bound), vec![TypeDiagCode::MayThrow]);
    assert_eq!(binding_display(&hir_bound, &res_bound, "res"), "Response");

    let (hir_try, res_try) = infer_js(
        "try {\n  const res = await fetch('/api');\n  console.log(res.status);\n} catch (e) {\n  const caught = e;\n  if (e instanceof DOMException) {\n    const msg = e.message;\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(
        res_try.diagnostics.is_empty(),
        "try/catch around await fetch must emit 0 diagnostics: {:?}",
        res_try.diagnostics
    );
    assert_eq!(
        binding_display(&hir_try, &res_try, "caught"),
        "TypeError | AbortError | NotAllowedError"
    );
    assert_eq!(binding_display(&hir_try, &res_try, "msg"), "string");

    let (_, res_catch) = infer_js(
        "const res = await fetch('/api').catch(() => null);\nconsole.log(res);\n",
        InferOptions::default(),
    );
    assert!(
        res_catch.diagnostics.is_empty(),
        ".catch() must absorb fetch rejections: {:?}",
        res_catch.diagnostics
    );

    let (_, res_then_two) = infer_js(
        "const res = await fetch('/api').then((r) => r.status, () => 0);\nconsole.log(res);\n",
        InferOptions::default(),
    );
    assert!(
        res_then_two.diagnostics.is_empty(),
        ".then(onFulfilled, onRejected) must absorb fetch rejections: {:?}",
        res_then_two.diagnostics
    );

    let (_, res_then_one) = infer_js(
        "const status = await fetch('/api').then((r) => r.status);\nconsole.log(status);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_then_one), vec![TypeDiagCode::MayThrow]);

    let (hir_async, res_async) = infer_js(
        "async function getData() {\n  const res = await fetch('/api');\n  return res.json();\n}\n",
        InferOptions::default(),
    );
    assert!(
        res_async.diagnostics.is_empty(),
        "async helper should bubble rejections, not warn inside: {:?}",
        res_async.diagnostics
    );
    let get_data_idx = hir_async
        .bindings
        .iter()
        .position(|b| &*b.name == "getData")
        .unwrap();
    let get_data_ty = res_async.binding_types[get_data_idx];
    let Ty::Callable(c) = res_async.store.get(get_data_ty) else {
        panic!("expected function type for getData");
    };
    let sig = &c.call_sigs[0];
    assert!(sig.throws.is_empty(), "async fn must not have sync throws");
    let mut rej_names: Vec<String> = sig
        .rejects
        .iter()
        .map(|&t| res_async.store.display(t))
        .collect();
    rej_names.sort();
    assert_eq!(
        rej_names,
        vec!["AbortError", "NotAllowedError", "SyntaxError", "TypeError"]
    );

    let (_, res_sync_bad) = infer_js(
        "function parseRaw(raw) { return JSON.parse(raw); }\nconst raw = globalThis.raw;\nconst unk = globalThis.unk;\nconst data = parseRaw('{}');\nconst dec = atob(raw);\nconst u = new URL(raw);\nconst c = structuredClone(unk);\nconst d = decodeURI(raw);\nlocalStorage.setItem('k', 'v');\nconst okJson = JSON.parse('{\"a\":1}');\nconst okRaw = JSON.rawJSON('123');\nconst okClone = structuredClone({ a: 1 });\nconsole.log(data, dec, u, c, d, okJson, okRaw, okClone);\n",
        InferOptions::default(),
    );
    assert_eq!(res_sync_bad.diagnostics.len(), 6);
    assert!(
        res_sync_bad
            .diagnostics
            .iter()
            .all(|d| d.code == TypeDiagCode::MayThrow)
    );
    assert!(res_sync_bad.diagnostics[0].message.contains("SyntaxError"));
    assert!(
        res_sync_bad.diagnostics[1]
            .message
            .contains("InvalidCharacterError")
    );
    assert!(res_sync_bad.diagnostics[2].message.contains("TypeError"));
    assert!(
        res_sync_bad.diagnostics[3]
            .message
            .contains("DataCloneError")
    );
    assert!(res_sync_bad.diagnostics[4].message.contains("URIError"));
    assert!(
        res_sync_bad.diagnostics[5]
            .message
            .contains("QuotaExceededError")
    );

    let (hir_json_try, res_json_try) = infer_js(
        "function parseRaw(raw) {\n  try {\n    JSON.parse(raw);\n  } catch (e) {\n    const err = e;\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(res_json_try.diagnostics.is_empty());
    assert_eq!(
        binding_display(&hir_json_try, &res_json_try, "err"),
        "SyntaxError"
    );
}

#[test]
fn abort_signal_reason_refines_fetch_rejections() {
    let (_, res_timeout) = infer_js(
        "const res = await fetch(\"https://google.com\", { signal: AbortSignal.timeout(5000) });\n",
        InferOptions::default(),
    );
    assert_eq!(res_timeout.diagnostics.len(), 1);
    assert_eq!(res_timeout.diagnostics[0].code, TypeDiagCode::MayThrow);
    assert!(
        res_timeout.diagnostics[0]
            .message
            .contains("NotAllowedError | TimeoutError | TypeError"),
        "got: {}",
        res_timeout.diagnostics[0].message
    );

    let (_, res_var) = infer_js(
        "const sig = AbortSignal.timeout(5000);\nconst res = await fetch(\"https://google.com\", { signal: sig });\n",
        InferOptions::default(),
    );
    assert_eq!(res_var.diagnostics.len(), 1);
    assert_eq!(res_var.diagnostics[0].code, TypeDiagCode::MayThrow);
    assert!(
        res_var.diagnostics[0]
            .message
            .contains("NotAllowedError | TimeoutError | TypeError"),
        "got: {}",
        res_var.diagnostics[0].message
    );

    let (_, res_any) = infer_js(
        "const sig = AbortSignal.any([new AbortController().signal, AbortSignal.timeout(5000)]);\nawait fetch(\"https://google.com\", { signal: sig });\n",
        InferOptions::default(),
    );
    assert_eq!(res_any.diagnostics.len(), 1);
    assert_eq!(res_any.diagnostics[0].code, TypeDiagCode::MayThrow);
    assert!(
        res_any.diagnostics[0]
            .message
            .contains("AbortError | NotAllowedError | TimeoutError | TypeError"),
        "got: {}",
        res_any.diagnostics[0].message
    );

    let (_, res_custom) = infer_js(
        "await fetch(\"https://google.com\", { signal: AbortSignal.abort(new RangeError(\"stop\")) });\n",
        InferOptions::default(),
    );
    assert_eq!(res_custom.diagnostics.len(), 1);
    assert_eq!(res_custom.diagnostics[0].code, TypeDiagCode::MayThrow);
    assert!(
        res_custom.diagnostics[0]
            .message
            .contains("NotAllowedError | RangeError | TypeError"),
        "got: {}",
        res_custom.diagnostics[0].message
    );

    let (hir_try, res_try) = infer_js(
        "try {\n  await fetch(\"https://google.com\", { signal: AbortSignal.timeout(5000) });\n} catch (e) {\n  if (e.name === \"TimeoutError\") {\n    const te = e;\n  }\n}\n",
        InferOptions::default(),
    );
    assert!(
        res_try.diagnostics.is_empty(),
        "got: {:?}",
        res_try.diagnostics
    );
    assert_eq!(binding_display(&hir_try, &res_try, "te"), "TimeoutError");

    let (_, res_async_fn) = infer_js(
        "async function load() {\n  return await fetch(\"https://google.com\", { signal: AbortSignal.timeout(5000) });\n}\nawait load();\n",
        InferOptions::default(),
    );
    assert_eq!(res_async_fn.diagnostics.len(), 1);
    assert_eq!(res_async_fn.diagnostics[0].code, TypeDiagCode::MayThrow);
    assert!(
        res_async_fn.diagnostics[0]
            .message
            .contains("NotAllowedError | TimeoutError | TypeError"),
        "got: {}",
        res_async_fn.diagnostics[0].message
    );
}

#[test]
fn milestone_a_mdn_exception_catalog_and_range_checks() {
    let (_, res_digest) = infer_js(
        "await window.crypto.subtle.digest('SHA-256', new ArrayBuffer(16));\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_digest), vec![TypeDiagCode::MayThrow]);
    assert!(
        res_digest.diagnostics[0]
            .message
            .contains("NotSupportedError"),
        "got: {}",
        res_digest.diagnostics[0].message
    );

    let (_, res_clip) = infer_js(
        "const text = await navigator.clipboard.readText();\nconsole.log(text);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_clip), vec![TypeDiagCode::MayThrow]);
    assert!(
        res_clip.diagnostics[0].message.contains("NotAllowedError"),
        "got: {}",
        res_clip.diagnostics[0].message
    );

    let (_, res_ws) = infer_js(
        "const ws = new WebSocket('wss://example.com');\nconsole.log(ws);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_ws), vec![TypeDiagCode::MayThrow]);
    assert!(
        res_ws.diagnostics[0].message.contains("SecurityError")
            || res_ws.diagnostics[0].message.contains("SyntaxError"),
        "got: {}",
        res_ws.diagnostics[0].message
    );

    let (_, res_tf_ok) = infer_js("const s = (1.5).toFixed(2);\n", InferOptions::default());
    assert!(
        res_tf_ok.diagnostics.is_empty(),
        "got: {:?}",
        res_tf_ok.diagnostics
    );

    let (_, res_tf_bad) = infer_js("const s = (1.5).toFixed(200);\n", InferOptions::default());
    assert_eq!(diag_codes(&res_tf_bad), vec![TypeDiagCode::AlwaysThrows]);

    let (_, res_tf_may) = infer_js(
        "const n = Math.random();\nconst d = Math.floor(Math.random() * 200);\nconst x = n.toFixed(d);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_tf_may), vec![TypeDiagCode::MayThrow]);

    let (_, res_arr_bad) = infer_js("const a = new Array(-1);\n", InferOptions::default());
    assert_eq!(diag_codes(&res_arr_bad), vec![TypeDiagCode::AlwaysThrows]);

    let (_, res_arr_ok) = infer_js("const a = new Array(3);\n", InferOptions::default());
    assert!(
        res_arr_ok.diagnostics.is_empty(),
        "got: {:?}",
        res_arr_ok.diagnostics
    );

    let (_, res_bi_bad) = infer_js("const b = BigInt(1.5);\n", InferOptions::default());
    assert_eq!(diag_codes(&res_bi_bad), vec![TypeDiagCode::AlwaysThrows]);

    let (_, res_bi_ok) = infer_js("const b = BigInt(42);\n", InferOptions::default());
    assert!(
        res_bi_ok.diagnostics.is_empty(),
        "got: {:?}",
        res_bi_ok.diagnostics
    );
}

#[test]
fn fuzz_soundness_infinity_arithmetic_and_display() {
    let (hir, res) = infer_js(
        "const a = Infinity + Math.random();\nconst b = Math.random() + -Infinity;\nconst c = Infinity * (Math.random() + 1);\nconst d = (Infinity ?? 0);\nconst e = Math.random() > 0.5 ? 0 : Infinity;\nconst f = Math.random() > 0.5 ? -Infinity : 1;\nconst g = Math.ceil(Infinity);\nconst h = Math.floor(Infinity);\nconst i = Math.trunc(-Infinity);\nconst j = Math.round(-Infinity);\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "a"), "+∞");
    assert_eq!(binding_display(&hir, &res, "b"), "-∞");
    assert_eq!(binding_display(&hir, &res, "c"), "+∞");
    let d_disp = binding_display(&hir, &res, "d");
    assert!(!d_disp.contains("[+∞, +∞)"), "got {d_disp}");
    assert_eq!(binding_display(&hir, &res, "e"), "number (0 ∪ +∞)");
    assert_eq!(binding_display(&hir, &res, "f"), "number (-∞ ∪ 1)");
    assert_eq!(binding_display(&hir, &res, "g"), "+∞");
    assert_eq!(binding_display(&hir, &res, "h"), "+∞");
    assert_eq!(binding_display(&hir, &res, "i"), "-∞");
    assert_eq!(binding_display(&hir, &res, "j"), "-∞");
}

#[test]
fn fuzz_soundness_math_round_ecma262() {
    let (hir, res) = infer_js(
        "const a = Math.round(-0.5);\nconst b = Math.round(-1.5);\nconst c = Math.round(0.5);\nconst d = Math.round(1.5);\nconst e = Math.round(-0.6);\nconst f = Math.round(0.49999999999999994);\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "a"), "0");
    assert_eq!(binding_display(&hir, &res, "b"), "-1");
    assert_eq!(binding_display(&hir, &res, "c"), "1");
    assert_eq!(binding_display(&hir, &res, "d"), "2");
    assert_eq!(binding_display(&hir, &res, "e"), "-1");
    assert_eq!(binding_display(&hir, &res, "f"), "0");
}

#[test]
fn fuzz_soundness_array_push_unshift_widens_non_empty_local() {
    let (hir, res) = infer_js(
        "const a = 'abc_123'.split(' ');\na.push(1);\nconst x = a.pop();\nconst b = ['hello'];\nb.unshift(true);\nconst y = b.pop();\n",
        InferOptions::default(),
    );
    let x_disp = binding_display(&hir, &res, "x");
    assert!(
        x_disp.contains("string") && x_disp.contains("number"),
        "expected string | number, got {x_disp}"
    );
    let y_disp = binding_display(&hir, &res, "y");
    assert!(
        y_disp.contains("string") && y_disp.contains("boolean"),
        "expected string | boolean, got {y_disp}"
    );

    let (_, res_ann) = infer_js(
        "/** @type {string[]} */\nconst s = ['a'];\ns.push(1);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_ann), vec![TypeDiagCode::TypeMismatch]);
}

#[test]
fn fuzz_soundness_jsdoc_function_and_object_kind() {
    let (_, res_fn) = infer_js(
        "/** @type {Function} */ const fn = 42;\nfn();\n",
        InferOptions::default(),
    );
    assert!(
        res_fn
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::TypeMismatch),
        "expected TypeMismatch for @type {{Function}} = 42, got {:?}",
        res_fn.diagnostics
    );

    let (_, res_obj) = infer_js(
        "/** @type {object} */ const obj = { a: 1 };\nobj.missing;\n",
        InferOptions::default(),
    );
    assert!(
        res_obj
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected @type {{object}} with concrete initializer to preserve PropertyNotFound, got {:?}",
        res_obj.diagnostics
    );

    let (_, res_param_obj) = infer_js(
        "/** @param {object} obj */ function f(obj) { return obj.missing; }\n",
        InferOptions::default(),
    );
    assert!(
        res_param_obj.diagnostics.is_empty(),
        "expected @param {{object}} to be open without PropertyNotFound, got {:?}",
        res_param_obj.diagnostics
    );

    let (_, res_closed) = infer_js(
        "/** @type {{ a: number }} */ const closed = { a: 1 };\nclosed.missing;\n",
        InferOptions::default(),
    );
    assert!(
        res_closed
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound for closed @type {{{{ a: number }}}}, got {:?}",
        res_closed.diagnostics
    );
}
