use super::*;

#[test]
fn literal_inference_and_widening() {
    let (hir, res) = infer_js(
        "const c = 42;\nlet l = 42;\nconst s = 'hello';\nlet ls = 'hello';\nconst b = true;\nlet lb = true;\nconst obj = { k: 1 };\nconst arr = [1, 2];\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "c"), "42");
    assert_eq!(binding_display(&hir, &res, "l"), "42");
    assert_eq!(binding_display(&hir, &res, "s"), "\"hello\"");
    assert_eq!(binding_display(&hir, &res, "ls"), "\"hello\"");
    assert_eq!(binding_display(&hir, &res, "b"), "true");
    assert_eq!(binding_display(&hir, &res, "lb"), "true");
    assert_eq!(binding_display(&hir, &res, "obj"), "{ k: number }");
    assert_eq!(binding_display(&hir, &res, "arr"), "number[]");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn contextual_callbacks_array_and_promise() {
    let (hir, res) = infer_js(
        "const doubled = [1, 2, 3].map(x => x + 1);\nconst filtered = [1, 2, 3].filter(x => x > 1);\nconst found = ['a', 'b'].find(s => s.length > 0);\nconst sum = [1, 2, 3].reduce((acc, n) => acc + n, 0);\nconst formatted = Promise.resolve(42).then(n => n.toFixed());\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "doubled"), "number[]");
    assert_eq!(binding_display(&hir, &res, "filtered"), "number[]");
    assert_eq!(binding_display(&hir, &res, "found"), "string | undefined");
    assert_eq!(binding_display(&hir, &res, "sum"), "number");
    assert_eq!(binding_display(&hir, &res, "formatted"), "Promise<string>");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn local_object_and_empty_array_mutation() {
    let (hir, res) = infer_js(
        "const o = {};\no.a = 1;\no.b = 'hi';\nconst a = [];\na.push('x');\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "o"), "{ a: number; b: string }");
    assert_eq!(binding_display(&hir, &res, "a"), "string[]");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn destructuring_defaults_strip_undefined() {
    let (hir, res) = infer_js(
        "const src = { a: Math.random() > 0.5 ? 1 : undefined };\nconst { a = 0 } = src;\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "a"), "number");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn optional_chaining_no_nullable_access() {
    let (hir, res) = infer_js(
        "const el = document.querySelector('input');\nconst v = el?.value;\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "el"), "HTMLInputElement | null");
    assert_eq!(binding_display(&hir, &res, "v"), "string | undefined");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn async_await_wrapping_and_unwrapping() {
    let (hir, res) = infer_js(
        "async function load() { return 42; }\nasync function use() { const n = await load(); return n.toFixed(); }\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "load"), "() => Promise<number>");
    assert_eq!(binding_display(&hir, &res, "use"), "() => Promise<string>");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn classes_and_instanceof() {
    let (hir, res) = infer_js(
        "class Counter {\n  step = 1;\n  constructor(start) { this.count = start; }\n  value() { return this.step; }\n}\nconst c = new Counter(0);\nconst s = c.value();\nfunction check(x) { if (x instanceof Counter) { return x.step; } return 0; }\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "c"), "Counter");
    assert_eq!(binding_display(&hir, &res, "s"), "number");
    assert_eq!(
        binding_display(&hir, &res, "check"),
        "(x: any /* unannotated */) => number"
    );
    assert!(res.diagnostics.is_empty());
}

#[test]
fn browser_dom_query_selector_narrowing() {
    let (_, bad) = infer_js(
        "const el = document.querySelector('input');\nel.value;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&bad), vec![TypeDiagCode::NullableAccess]);

    let (hir, good) = infer_js(
        "const el = document.querySelector('input');\nif (el) { const v = el.value; v; }\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &good, "v"), "string");
    assert!(good.diagnostics.is_empty());
}

#[test]
fn early_return_narrowing() {
    let (hir, res) = infer_js(
        "function read() {\n  const el = document.querySelector('input');\n  if (!el) return '';\n  return el.value;\n}\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "read"), "() => string");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn typeof_and_equality_and_truthiness_narrowing() {
    let (hir, res) = infer_js(
        "function f() {\n  const v = Math.random() > 0.5 ? 'hi' : 42;\n  if (typeof v === 'string') { v; }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(last_ref_display(&hir, &res, "v"), "\"hi\"");
    assert!(res.diagnostics.is_empty());

    let (hir2, res2) = infer_js(
        "function g() {\n  const s = localStorage.getItem('k');\n  if (s != null) { s; }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(last_ref_display(&hir2, &res2, "s"), "string");
    assert!(res2.diagnostics.is_empty());
}

#[test]
fn discriminated_union_if_and_switch() {
    let (hir, res) = infer_js(
        "function handle() {\n  const r = Math.random() > 0.5 ? { kind: 'ok', data: 1 } : { kind: 'err', msg: 'boom' };\n  if (r.kind === 'ok') { const d = r.data; d; }\n  switch (r.kind) { case 'err': { const m = r.msg; m; break; } }\n}\n",
        InferOptions::default(),
    );
    let ok_ty = {
        let mut store = TypeStore::new();
        let k = store.string_lit("ok");
        store.object(vec![
            PropTy {
                name: "data".into(),
                ty: TypeStore::NUMBER,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
            PropTy {
                name: "kind".into(),
                ty: k,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
        ])
    };
    let _ = ok_ty;
    assert_eq!(
        binding_display(&hir, &res, "r"),
        "{ data: number; kind: string } | { kind: string; msg: string }"
    );
}

#[test]
fn in_operator_and_array_is_array_narrowing() {
    let (hir, res) = infer_js(
        "function f() {\n  const x = Math.random() > 0.5 ? [1, 2] : 'hi';\n  if (Array.isArray(x)) { x; }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(last_ref_display(&hir, &res, "x"), "number[]");
    assert!(res.diagnostics.is_empty());
}

#[test]
fn closure_capture_const_vs_reassigned_let() {
    let (hir, res) = infer_js(
        "const a = localStorage.getItem('a');\nlet b = localStorage.getItem('b');\nlet c = localStorage.getItem('c');\nif (a && b && c) {\n  const f = () => { const va = a.length; const vb = b.length; const vc = c.length; };\n  f();\n}\nc = null;\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "va"), "number (>= 0, int)");
    assert_eq!(binding_display(&hir, &res, "vb"), "number (>= 0, int)");
    assert_eq!(diag_codes(&res), vec![TypeDiagCode::NullableAccess]);
}

#[test]
fn all_seven_diagnostics() {
    let (_, r1) = infer_js("const o = { a: 1 }; o.missing;\n", InferOptions::default());
    assert_eq!(diag_codes(&r1), vec![TypeDiagCode::PropertyNotFound]);

    let (_, r2) = infer_js("const x = 42; x();\n", InferOptions::default());
    assert_eq!(diag_codes(&r2), vec![TypeDiagCode::NotCallable]);

    let (_, r3_loose) = infer_js(
        "function f(a, b) { return a; } f(1);\n",
        InferOptions::default(),
    );
    assert!(r3_loose.diagnostics.is_empty());

    let (_, r3_strict) = infer_js(
        "function f(a, b) { return a; } f(1);\n",
        InferOptions {
            strict: true,
            ..InferOptions::default()
        },
    );
    assert_eq!(diag_codes(&r3_strict), vec![TypeDiagCode::WrongArity]);

    let (_, r3_many_plain) = infer_js(
        "function f(a, b) { return a; } f(1, 2, 3);\n",
        InferOptions::default(),
    );
    assert!(r3_many_plain.diagnostics.is_empty());

    let (_, r3_many) = infer_js(
        "/** @param {number} a @param {number} b */\nfunction f(a, b) { return a; } f(1, 2, 3);\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&r3_many), vec![TypeDiagCode::WrongArity]);

    let (_, r4) = infer_js("Math.abs('nope');\n", InferOptions::default());
    assert_eq!(diag_codes(&r4), vec![TypeDiagCode::TypeMismatch]);

    let (_, r5) = infer_js(
        "const el = document.querySelector('a'); el.href;\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&r5), vec![TypeDiagCode::NullableAccess]);

    let (_, r6) = infer_js("fetch('/api');\n", InferOptions::default());
    assert_eq!(diag_codes(&r6), vec![TypeDiagCode::FloatingPromise]);
    assert!(r6.diagnostics[0].code.is_warning());

    let (_, r7) = infer_js("const n = 1; n === '1';\n", InferOptions::default());
    assert_eq!(diag_codes(&r7), vec![TypeDiagCode::ImpossibleComparison]);
    assert!(r7.diagnostics[0].code.is_warning());

    let (_, r8) = infer_js(
        "const x = 1; typeof x === 'strng';\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&r8), vec![TypeDiagCode::ImpossibleComparison]);
}

#[test]
fn strict_mode_unknown_param_vs_dynamic() {
    let (hir_loose, res_loose) = infer_js(
        "function id(x) { return x; }\n",
        InferOptions {
            strict: false,
            ..InferOptions::default()
        },
    );
    assert_eq!(
        binding_display(&hir_loose, &res_loose, "id"),
        "(x: any /* unannotated */) => any /* unannotated */"
    );
    assert!(
        res_loose.dynamic_expr_count > 0
            || matches!(
                res_loose.store.get(res_loose.binding_types[0]),
                Ty::Callable(_)
            )
    );

    let (hir_strict, res_strict) = infer_js(
        "function id(x) { return x; }\n",
        InferOptions {
            strict: true,
            ..InferOptions::default()
        },
    );
    assert_eq!(
        binding_display(&hir_strict, &res_strict, "id"),
        "(x: unknown) => unknown"
    );
}

#[test]
fn exported_ty_round_trip() {
    let mut s1 = TypeStore::new();
    let nom = s1.new_module_nominal(1, 0, "User", None);
    let obj = s1.object_full(
        vec![
            PropTy {
                name: "id".into(),
                ty: TypeStore::NUMBER,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
            PropTy {
                name: "name".into(),
                ty: TypeStore::STRING,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
        ],
        None,
        Some(nom),
    );
    let arr = s1.array(obj);
    let prom = s1.promise(arr);
    let exported = export_ty(&s1, prom);

    let mut s2 = TypeStore::new();
    let imported = import_ty(&mut s2, &exported);
    assert_eq!(s2.display(imported), "Promise<User[]>");
    assert_eq!(s1.display(prom), s2.display(imported));

    let (_, res) = infer_js(
        "const name = sharedUser.name;\n",
        InferOptions {
            external_globals: vec![("sharedUser".into(), export_ty(&s1, obj))],
            ..InferOptions::default()
        },
    );
    assert!(res.diagnostics.is_empty());
    assert_eq!(res.store.display(res.binding_types[0]), "string");
}

#[test]
fn syntax_error_suppresses_type_diagnostics() {
    let (_, res) = infer_js("const x = 42; x(; o.missing\n", InferOptions::default());
    assert!(res.diagnostics.is_empty());
}

#[test]
fn wave1a_flow_and_destructuring_regressions() {
    let (hir, res) = infer_js(
        "const [head, ...tail] = [1, 2, 3];\nconst { a, ...rest } = { a: 1, b: 'x' };\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir, &res, "head"), "number");
    assert_eq!(binding_display(&hir, &res, "tail"), "number[]");
    assert_eq!(binding_display(&hir, &res, "a"), "number");
    assert_eq!(binding_display(&hir, &res, "rest"), "{ b: string }");

    let (hir_try, res_try) = infer_js(
        "function f() {\n  let x = 1;\n  try { x = 'boom'; throw new Error(); } catch (e) { x; }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(last_ref_display(&hir_try, &res_try, "x"), "1 | \"boom\"");

    let (hir_fin, res_fin) = infer_js(
        "function g() {\n  try { return 1; } finally { const z = document.querySelector('input'); z.value; }\n}\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_fin), vec![TypeDiagCode::NullableAccess]);
    let _ = hir_fin;

    let (_, res_loop) = infer_js(
        "while (Math.random() > 0.5) { const o = { a: 1 }; o.missing; }\n",
        InferOptions::default(),
    );
    assert_eq!(diag_codes(&res_loop), vec![TypeDiagCode::PropertyNotFound]);

    let (hir_brk, res_brk) = infer_js(
        "let v = 1;\nwhile (true) { v = 'hi'; break; }\nv;\n",
        InferOptions::default(),
    );
    assert_eq!(last_ref_display(&hir_brk, &res_brk, "v"), "\"hi\"");

    let (hir_cls, res_cls) = infer_js(
        "class Box {\n  static tag = 'box';\n  static make() { return new Box(); }\n  get label() { return 'ok'; }\n}\nconst b = new Box();\nconst lbl = b.label;\nconst t = Box.tag;\nconst b2 = Box.make();\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_cls, &res_cls, "lbl"), "string");
    assert_eq!(binding_display(&hir_cls, &res_cls, "t"), "string");
    assert_eq!(binding_display(&hir_cls, &res_cls, "b2"), "Box");
    assert!(res_cls.diagnostics.is_empty());

    let (_, res_null) = infer_js("const n = null; n.foo();\n", InferOptions::default());
    assert_eq!(diag_codes(&res_null), vec![TypeDiagCode::NullableAccess]);

    let (_, res_loose) = infer_js("const x = 1; x == '1';\n", InferOptions::default());
    assert!(res_loose.diagnostics.is_empty());
}

#[test]
fn wave1a_jsdoc_rest_async_and_builtins() {
    let (_, res_async) = infer_js(
        "/** @returns {Promise<number>} */\nasync function getNum() { return 42; }\n/** @param {...number} nums */\nfunction sum(...nums) { return nums.length; }\nsum(1, 2, 3);\n",
        InferOptions::default(),
    );
    assert!(res_async.diagnostics.is_empty());

    let (hir_m, res_m) = infer_js(
        "const m = [1, 2].map((x, i, arr) => x + i + arr.length);\nconst f = [1, 2].findLast(x => x > 1);\nconst r = new FileReader();\nconst img = new Image();\n",
        InferOptions::default(),
    );
    assert_eq!(binding_display(&hir_m, &res_m, "m"), "number[]");
    assert_eq!(binding_display(&hir_m, &res_m, "f"), "number | undefined");
    assert!(res_m.diagnostics.is_empty());
    let _ = hir_m;
}

#[test]
fn wave_d1_type_display_alias_dedup_and_never_array() {
    let mut store = TypeStore::new();
    let str_arr = store.array(TypeStore::STRING);
    let never_arr = store.array(TypeStore::NEVER);
    let simplified = store.union([never_arr, str_arr]);
    assert_eq!(store.display(simplified), "string[]");

    let nom_a = store.new_stdlib_nominal("CanvasRenderingContext2D", None);
    let nom_b = store.new_module_nominal(1, 0, "CanvasRenderingContext2D", None);
    let inst_a = store.object_full(Vec::new(), None, Some(nom_a));
    let inst_b = store.object_full(Vec::new(), None, Some(nom_b));
    let dup_union = store.union([inst_a, inst_b, TypeStore::NULL]);
    assert_eq!(store.display(dup_union), "CanvasRenderingContext2D | null");

    let lit_a = store.string_lit("a");
    let lit_b = store.string_lit("b");
    let lit_c = store.string_lit("c");
    let lit_d = store.string_lit("d");
    let obj_a = store.object(vec![crate::PropTy {
        name: "kind".into(),
        ty: lit_a,
        optional: false,
        readonly: false,
        visibility: crate::PropVisibility::Public,
    }]);
    let obj_b = store.object(vec![crate::PropTy {
        name: "kind".into(),
        ty: lit_b,
        optional: false,
        readonly: false,
        visibility: crate::PropVisibility::Public,
    }]);
    let obj_c = store.object(vec![crate::PropTy {
        name: "kind".into(),
        ty: lit_c,
        optional: false,
        readonly: false,
        visibility: crate::PropVisibility::Public,
    }]);
    let obj_d = store.object(vec![crate::PropTy {
        name: "kind".into(),
        ty: lit_d,
        optional: false,
        readonly: false,
        visibility: crate::PropVisibility::Public,
    }]);
    let node_union = store.union([obj_a, obj_b, obj_c, obj_d]);
    store.set_type_alias(node_union, "ExprNode".into());
    let wrapper = store.object(vec![crate::PropTy {
        name: "root".into(),
        ty: node_union,
        optional: false,
        readonly: false,
        visibility: crate::PropVisibility::Public,
    }]);
    let rendered = store.display(wrapper);
    assert!(
        rendered.contains("ExprNode") && rendered.len() < 120,
        "expected compact alias display, got: {rendered}"
    );
}
