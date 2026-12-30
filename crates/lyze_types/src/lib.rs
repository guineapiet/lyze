mod builtins;
mod domain;
mod heap;
mod infer;
mod stdlib_bridge;
mod summary;
mod trace;
mod ty;
mod type_expr;

pub use crate::builtins::{EnvKind, builtin_globals, list_properties};
pub use crate::domain::{
    BigIntDomain, BigIntInterval, Bound, BoundVal, CHAR_ALL, CHAR_ASCII_OTHER, CHAR_DIGIT,
    CHAR_IDENT_EXTRA, CHAR_LOWER, CHAR_NON_ASCII, CHAR_UPPER, CmpMask, Interval, NanState,
    NumDomain, StrDomain, SymbolDomain, ZeroSign,
};
pub use crate::heap::{
    AllocId, ArrayFact, CollectionFact, HasKeyWitness, HeapFact, HeapOverlay, InstanceTypestate,
    KeyLit, KeyWitness, MutabilityTier, ReduceThrow, ShapeFact, TupleCorrelation, UpperBoundEdge,
};
pub use crate::infer::{
    HtmlDomContext, InferOptions, TypeDiagCode, TypeDiagnostic, UnitInferenceResult, infer_unit,
};
pub use crate::summary::{
    BddArena, BddNode, CallEvalResult, CallThrowInfo, CallbackTemporal, CompiledSummary, ErrShape,
    EscapeKind, ExportedFnSummary, GuardAtom, GuardId, GuardedThrow, HeapDelta, ParamContract,
    ParamMutation, SymBinOp, SymId, SymNode, SymUnaryOp, ThrowKind, ThrowState, Truth3,
    compile_fn_summary, eval_fn_summary, eval_fn_summary_with_this, eval_guard,
    eval_inline_add_throw, eval_inline_bigint_op_throw, eval_inline_template_throw,
};
pub use crate::trace::{EpistemicStats, FlowEvent, FlowEventKind, dynamic_reason_name};
pub use crate::ty::{
    ArityMode, DynamicReason, ExportedFnSig, ExportedObjectTy, ExportedParamTy, ExportedPropTy,
    ExportedTy, FnCallKind, FnSig, NominalId, ObjectTy, ParamTy, PropTy, PropVisibility, Ty,
    TypeId, TypeStore, export_ty, import_ty,
};
pub use crate::type_expr::infer_dts_exports;

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::sync::Arc;

    use lyze_db::{Durability, FileKind, JsUnit, RootDatabase, SourceFile};
    use lyze_hir::{Expr, HirUnit, unit_hir};

    use super::*;

    fn infer_js(src: &str, options: InferOptions) -> (Arc<HirUnit>, UnitInferenceResult) {
        let db = RootDatabase::default();
        let file = SourceFile::builder(PathBuf::from("/test.js"), FileKind::Js, Arc::from(src))
            .durability(Durability::LOW)
            .new(&db);
        let hir = unit_hir(&db, JsUnit::Standalone(file));
        let res = infer_unit(&hir, &options);
        (hir, res)
    }

    fn binding_display(hir: &HirUnit, res: &UnitInferenceResult, name: &str) -> String {
        let idx = hir
            .bindings
            .iter()
            .position(|b| &*b.name == name)
            .unwrap_or_else(|| panic!("binding `{name}` not found"));
        res.store.display(res.binding_types[idx])
    }

    fn last_ref_display(hir: &HirUnit, res: &UnitInferenceResult, name: &str) -> String {
        let (expr_idx, _) = hir
            .exprs
            .iter()
            .enumerate()
            .rev()
            .find(|(_, e)| {
                matches!(e, Expr::Ident { ref_id } if &*hir.references[ref_id.0 as usize].name == name)
            })
            .unwrap_or_else(|| panic!("ref `{name}` not found"));
        res.store.display(res.expr_types[expr_idx])
    }

    fn diag_codes(res: &UnitInferenceResult) -> Vec<TypeDiagCode> {
        res.diagnostics.iter().map(|d| d.code).collect()
    }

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
                    Ty::Function(_)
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
        let nom = s1.new_nominal("User", None);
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
            "number ([1, 99999], int)"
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
        assert_eq!(diag_codes(&res_add), vec![TypeDiagCode::AlwaysThrows]);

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
        assert_eq!(diag_codes(&res_scale), vec![TypeDiagCode::AlwaysThrows]);

        let (hir_clamp, res_clamp) = infer_js(
            "function clamp(x, lo, hi) {\n  if (lo > hi) throw new RangeError('bad bounds');\n  if (x < lo) return lo;\n  if (x > hi) return hi;\n  return x;\n}\nconst c1 = clamp(10, 0, 100);\nconst c2 = clamp(10, 100, 0);\n",
            InferOptions::default(),
        );
        assert_eq!(binding_display(&hir_clamp, &res_clamp, "c1"), "10");
        assert_eq!(diag_codes(&res_clamp), vec![TypeDiagCode::AlwaysThrows]);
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
    fn wave_a_guarded_bigint_and_default_param_no_false_always_throws() {
        let (_, res_div) = infer_js(
            "function guardedBigIntDiv(x) {\n  if (x === 0n) return 0n;\n  return 10n / x;\n}\nconst r = guardedBigIntDiv(0n);\n",
            InferOptions::default(),
        );
        assert!(
            res_div.diagnostics.is_empty(),
            "guardedBigIntDiv(0n) should not throw: {:?}",
            res_div.diagnostics
        );

        let (_, res_add) = infer_js(
            "function guardedBigIntAdd(x) {\n  if (typeof x === 'bigint') return x + 1n;\n  if (typeof x === 'number') return x + 1;\n  return 0;\n}\nconst a = guardedBigIntAdd(5n);\nconst b = guardedBigIntAdd(5);\n",
            InferOptions::default(),
        );
        assert!(
            res_add.diagnostics.is_empty(),
            "guardedBigIntAdd should not throw: {:?}",
            res_add.diagnostics
        );

        let (_, res_def) = infer_js(
            "function withDefault(x = 1) {\n  if (typeof x !== 'number') throw new TypeError('bad');\n  return x + 1;\n}\nconst a = withDefault();\nconst b = withDefault(undefined);\n",
            InferOptions::default(),
        );
        assert!(
            res_def.diagnostics.is_empty(),
            "withDefault should not throw: {:?}",
            res_def.diagnostics
        );
    }

    #[test]
    fn wave_a_nan_inf_rem_regex_trim_and_truthy() {
        let (hir, res) = infer_js(
            "const f = Math.floor(NaN);\nconst m = Infinity % 3;\nconst z = 0 / 0;\nconst ii = Infinity - Infinity;\nconst i0 = Infinity * 0;\nconst t = 'abc'.trim();\nconst ws = '   '.trim();\nconst p = Math.abs(NaN);\n",
            InferOptions::default(),
        );
        assert_eq!(binding_display(&hir, &res, "f"), "NaN");
        assert_eq!(binding_display(&hir, &res, "m"), "NaN");
        assert_eq!(binding_display(&hir, &res, "z"), "NaN");
        assert_eq!(binding_display(&hir, &res, "ii"), "NaN");
        assert_eq!(binding_display(&hir, &res, "i0"), "NaN");
        assert_eq!(binding_display(&hir, &res, "t"), "\"abc\"");
        assert_eq!(binding_display(&hir, &res, "ws"), "\"\"");
        assert_eq!(binding_display(&hir, &res, "p"), "NaN");

        let (_, res_nan_eq) = infer_js(
            "function isSameAsNaN(x) {\n  if (x === NaN) throw new Error('impossible');\n  return x;\n}\nconst r1 = isSameAsNaN(NaN);\nconst r2 = isSameAsNaN(42);\n",
            InferOptions::default(),
        );
        assert!(
            !res_nan_eq
                .diagnostics
                .iter()
                .any(|d| d.code == TypeDiagCode::AlwaysThrows),
            "NaN === NaN must not emit AlwaysThrows: {:?}",
            res_nan_eq.diagnostics
        );

        let (hir_re, res_re) = infer_js(
            "function check(s) {\n  if (typeof s !== 'string') return '';\n  if (/^\\d+$/m.test(s)) return s;\n  return '';\n}\n",
            InferOptions::default(),
        );
        let _ = hir_re;
        let _ = res_re;
        let sd = StrDomain::top().narrow_regex_test("^\\d+$", "m", true);
        assert!(
            sd.is_top(),
            "multiline regex /m must not narrow string domain: {:?}",
            sd
        );

        let (hir_bg, res_bg) = infer_js(
            "function bigGuard(x) {\n  if (typeof x === 'number' && x > 0 && x < 10) {\n    if (x) return x;\n    throw new Error('zero');\n  }\n  return 0;\n}\nconst ok = bigGuard(5);\n",
            InferOptions::default(),
        );
        let _ = hir_bg;
        assert!(
            res_bg.diagnostics.is_empty(),
            "bigGuard(5) should not throw: {:?}",
            res_bg.diagnostics
        );
    }

    #[test]
    fn wave_a_divide_with_number_width_no_type_mismatch() {
        let (_, res) = infer_js(
            "function divide(a, b) {\n  if (typeof a !== 'number' || typeof b !== 'number') throw new TypeError('num');\n  if (b === 0) throw new RangeError('zero');\n  return a / b;\n}\nconst width = Math.random() * 100;\nconst r = divide(10, width);\n",
            InferOptions::default(),
        );
        assert!(
            !res.diagnostics
                .iter()
                .any(|d| d.code == TypeDiagCode::TypeMismatch),
            "divide(10, width) must not emit TypeMismatch: {:?}",
            res.diagnostics
        );
        assert_eq!(diag_codes(&res), vec![TypeDiagCode::MayThrow]);
    }

    #[test]
    fn wave_a_bdd_rebuild_canonical_preserves_order() {
        let mut bdd = BddArena::new();
        let a0 = bdd.atom(GuardAtom::Truthy(SymId(0)));
        let a1 = bdd.atom(GuardAtom::Truthy(SymId(1)));
        let root = bdd.and(a0, a1);
        let (rebuilt, gmap) = bdd.rebuild_canonical(&[root], |s| {
            if s.0 == 0 {
                SymId(1)
            } else if s.0 == 1 {
                SymId(0)
            } else {
                s
            }
        });
        let new_root = gmap[&root];
        let n = rebuilt.node(new_root).unwrap();
        let top_atom = &rebuilt.atoms[n.atom_idx as usize];
        assert_eq!(top_atom.primary_sym(), SymId(0));
    }

    #[test]
    fn wave_b_conditional_this_field_delta() {
        let src = "class Session {\n  #state = 'closed';\n  maybeOpen(cond) { if (cond) { this.#state = 'open'; } }\n  send(msg) { if (this.#state !== 'open') throw new Error('closed'); return msg; }\n}\n";
        let (_, res_true) = infer_js(
            &format!("{src}const s = new Session();\ns.maybeOpen(true);\ns.send('hi');\n"),
            InferOptions::default(),
        );
        assert!(
            res_true.diagnostics.is_empty(),
            "maybeOpen(true) should open session: {:?}",
            res_true.diagnostics
        );
        assert!(
            res_true
                .call_throws
                .values()
                .any(|t| matches!(t, CallThrowInfo::Never))
        );

        let (_, res_maybe) = infer_js(
            &format!(
                "{src}const s = new Session();\ns.maybeOpen(Math.random() > 0.5);\ns.send('hi');\n"
            ),
            InferOptions::default(),
        );
        assert!(
            !res_maybe
                .diagnostics
                .iter()
                .any(|d| d.code == TypeDiagCode::AlwaysThrows),
            "maybeOpen(unknown) must NOT emit bogus always-throws: {:?}",
            res_maybe.diagnostics
        );
        assert!(
            res_maybe
                .call_throws
                .values()
                .any(|t| matches!(t, CallThrowInfo::May(_))),
            "maybeOpen(unknown) followed by send should be May: {:?}",
            res_maybe.call_throws
        );

        let (_, res_false) = infer_js(
            &format!("{src}const s = new Session();\ns.maybeOpen(false);\ns.send('hi');\n"),
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_false), vec![TypeDiagCode::AlwaysThrows]);
    }

    #[test]
    fn wave_b_map_delete_alias_invalidation() {
        let (_, res_var_lit) = infer_js(
            "const m = new Map();\nconst k = 'a';\nm.set(k, 'hello');\nm.delete('a');\nm.get(k).toUpperCase();\n",
            InferOptions::default(),
        );
        assert_eq!(
            diag_codes(&res_var_lit),
            vec![TypeDiagCode::NullableAccess],
            "m.delete('a') must invalidate Var(k) where k: 'a'"
        );

        let (_, res_lit_var) = infer_js(
            "const m = new Map();\nlet k = 'a';\nm.set('a', 'hello');\nm.delete(k);\nm.get('a').toUpperCase();\n",
            InferOptions::default(),
        );
        assert_eq!(
            diag_codes(&res_lit_var),
            vec![TypeDiagCode::NullableAccess],
            "m.delete(k) must invalidate Lit('a') where k: 'a'"
        );

        let (_, res_disjoint) = infer_js(
            "const m = new Map();\nconst k = 'a';\nm.set(k, 'hello');\nm.delete('b');\nm.get(k).toUpperCase();\n",
            InferOptions::default(),
        );
        assert!(
            res_disjoint.diagnostics.is_empty(),
            "m.delete('b') must preserve Var(k) where k: 'a': {:?}",
            res_disjoint.diagnostics
        );
    }

    #[test]
    fn wave_b_inline_freeze_and_reduce() {
        let (_, res_obj) = infer_js(
            "const o1 = Object.freeze({ x: 1 });\no1.x = 2;\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_obj), vec![TypeDiagCode::AlwaysThrows]);

        let (_, res_arr) = infer_js(
            "const a2 = Object.freeze([1]);\na2.push(2);\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_arr), vec![TypeDiagCode::AlwaysThrows]);

        let (_, res_reduce) = infer_js("[].reduce((a, b) => a + b);\n", InferOptions::default());
        assert_eq!(diag_codes(&res_reduce), vec![TypeDiagCode::AlwaysThrows]);
    }

    #[test]
    fn wave_b_temporal_post_capture_heap_mutation() {
        let (_, res) = infer_js(
            "const arr = ['a', 'b', 'c'];\nfor (let i = 0; i < arr.length; i++) {\n  setTimeout(() => { arr[i].toUpperCase(); }, 0);\n}\narr.pop();\n",
            InferOptions {
                strict: true,
                ..InferOptions::default()
            },
        );
        assert_eq!(
            diag_codes(&res),
            vec![TypeDiagCode::NullableAccess],
            "post-loop arr.pop() must invalidate UpperBoundEdge in deferred setTimeout callback"
        );
    }

    #[test]
    fn wave_b_contextual_tuple_return_and_correlation() {
        let (hir, res) = infer_js(
            "/** @returns {[{id: number}, null] | [null, {msg: string}]} */\nfunction getRes() {\n  return [{ id: 1 }, null];\n}\nconst [data, err] = getRes();\nif (err === null) {\n  const id = data.id;\n}\n",
            InferOptions::default(),
        );
        assert!(
            res.diagnostics.is_empty(),
            "contextual tuple return should not fail type-mismatch or nullable-access: {:?}",
            res.diagnostics
        );
        assert_eq!(binding_display(&hir, &res, "id"), "number");
    }

    #[test]
    fn wave_b_cross_module_init_fields_roundtrip() {
        let (hir_a, res_a) = infer_js(
            "class Session {\n  #state = 'closed';\n  send(msg) { if (this.#state !== 'open') throw new Error('closed'); return msg; }\n}\nexport { Session };\n",
            InferOptions::default(),
        );
        let _ = hir_a;
        let session_exp = res_a
            .exports
            .iter()
            .find(|(n, _)| &**n == "Session")
            .unwrap()
            .1
            .clone();
        let db = RootDatabase::default();
        let file_b = SourceFile::builder(
            PathBuf::from("/b.js"),
            FileKind::Js,
            Arc::from(
                "import { Session } from './a.js';\nconst s = new Session();\ns.send('before open');\n",
            ),
        )
        .durability(Durability::LOW)
        .new(&db);
        let hir_b = unit_hir(&db, JsUnit::Standalone(file_b));
        let binding_id = hir_b
            .bindings
            .iter()
            .position(|b| &*b.name == "Session")
            .map(|i| lyze_hir::BindingId(i as u32))
            .unwrap();
        let res_b = infer_unit(
            &hir_b,
            &InferOptions {
                imported_types: vec![(binding_id, session_exp)],
                ..InferOptions::default()
            },
        );
        assert_eq!(
            diag_codes(&res_b),
            vec![TypeDiagCode::AlwaysThrows],
            "cross-module Session.#state init_fields must preserve typestate"
        );
    }

    #[test]
    fn may_throw_top_level_wrapper_try_catch_and_entrypoints() {
        let (_, res_exact) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nconst y = Math.random() - 0.5;\nconst x = div(1, y);\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_exact), vec![TypeDiagCode::MayThrow]);
        assert!(res_exact.diagnostics[0].code.is_warning());
        assert!(
            res_exact.diagnostics[0]
                .message
                .contains("Call may throw `RangeError`"),
            "{:?}",
            res_exact.diagnostics[0]
        );

        let (_, res_safe) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nconst y = Math.random() - 0.5;\nif (y !== 0) { div(1, y); }\nconst y2 = Math.random() + 0.5;\ndiv(1, y2);\ntry { div(1, y); } catch (e) { void e; }\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_safe), Vec::<TypeDiagCode>::new());

        let (_, res_try_finally) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nconst y = Math.random() - 0.5;\ntry { div(1, y); } finally { void 0; }\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_try_finally), vec![TypeDiagCode::MayThrow]);

        let (_, res_wrapper) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nfunction wrapper(a, b) { return div(a, b); }\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_wrapper), Vec::<TypeDiagCode>::new());

        let (_, res_wrapper_call) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nfunction wrapper(a, b) { return div(a, b); }\nconst y = Math.random() - 0.5;\nwrapper(1, y);\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_wrapper_call), vec![TypeDiagCode::MayThrow]);

        let (_, res_timeout) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nconst y = Math.random() - 0.5;\nsetTimeout(() => { div(1, y); }, 0);\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_timeout), vec![TypeDiagCode::MayThrow]);

        let (_, res_nested_in_timeout) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nconst y = Math.random() - 0.5;\nsetTimeout(() => { function helper() { return div(1, y); } return helper; }, 0);\n",
            InferOptions::default(),
        );
        assert_eq!(
            diag_codes(&res_nested_in_timeout),
            Vec::<TypeDiagCode>::new()
        );

        let (_, res_onclick) = infer_js(
            "function div(a, b) { if (b === 0) throw new RangeError('b cannot be 0'); return a / b; }\nconst y = Math.random() - 0.5;\nconst el = document.createElement('button');\nel.onclick = () => { div(1, y); };\n",
            InferOptions::default(),
        );
        assert_eq!(diag_codes(&res_onclick), vec![TypeDiagCode::MayThrow]);

        let (_, res_guard_only) = infer_js(
            "function add(a, b) { if (typeof a !== 'string' || typeof b !== 'string') throw new TypeError('str'); return a + b; }\nfunction use(x, y) { return add(x, y); }\nadd(Math.random(), Math.random());\n",
            InferOptions::default(),
        );
        assert!(
            !res_guard_only
                .diagnostics
                .iter()
                .any(|d| d.code == TypeDiagCode::MayThrow),
            "pure GuardCheck should not emit MayThrow: {:?}",
            res_guard_only.diagnostics
        );
    }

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
        assert_eq!(binding_display(&hir, &res, "now"), "number");
        assert_eq!(binding_display(&hir, &res, "fmt"), "string");

        let (_, bad) = infer_js("AbortSignal.doesNotExist();\n", InferOptions::default());
        assert_eq!(diag_codes(&bad), vec![TypeDiagCode::PropertyNotFound]);
    }

    #[test]
    fn dom_exception_nominal_hierarchy() {
        let mut store = TypeStore::new();
        let _ = builtins::builtin_globals(&mut store, EnvKind::Browser);
        let err = store.nominal_by_name("Error").expect("Error nominal");
        let dom = store
            .nominal_by_name("DOMException")
            .expect("DOMException nominal");
        for name in [
            "AbortError",
            "NotAllowedError",
            "InvalidCharacterError",
            "DataCloneError",
            "QuotaExceededError",
        ] {
            let sub = store.nominal_by_name(name).expect(name);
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
        let Ty::Function(sig) = res_async.store.get(get_data_ty) else {
            panic!("expected function type for getData");
        };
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
            "const data = JSON.parse('{}');\nconst dec = atob('YQ==');\nconst u = new URL('https://example.com');\nconst c = structuredClone({ a: 1 });\nconst d = decodeURI('%20');\nlocalStorage.setItem('k', 'v');\nconsole.log(data, dec, u, c, d);\n",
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
            "try {\n  JSON.parse('{}');\n} catch (e) {\n  const err = e;\n}\n",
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
}
