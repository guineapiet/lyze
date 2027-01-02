use super::*;

#[test]
fn wave_a_guarded_bigint_and_default_param_no_false_always_throws() {
    let (_, res_div) = infer_js(
        "function guardedBigIntDiv(x) {\n  if (x === 0n) return 0n;\n  return 10n / x;\n}\nconst r = guardedBigIntDiv(0n);\n",
        InferOptions::default(),
    );
    assert!(
        res_div
            .diagnostics
            .iter()
            .all(|d| d.code == TypeDiagCode::CannotInferType),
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
    let strict = InferOptions {
        strict: true,
        ..InferOptions::default()
    };
    let (_, res_var_lit) = infer_js(
        "const m = new Map();\nconst k = 'a';\nm.set(k, 'hello');\nm.delete('a');\nm.get(k).toUpperCase();\n",
        strict.clone(),
    );
    assert_eq!(
        diag_codes(&res_var_lit),
        vec![TypeDiagCode::NullableAccess],
        "m.delete('a') must invalidate Var(k) where k: 'a'"
    );

    let (_, res_lit_var) = infer_js(
        "const m = new Map();\nlet k = 'a';\nm.set('a', 'hello');\nm.delete(k);\nm.get('a').toUpperCase();\n",
        strict.clone(),
    );
    assert_eq!(
        diag_codes(&res_lit_var),
        vec![TypeDiagCode::NullableAccess],
        "m.delete(k) must invalidate Lit('a') where k: 'a'"
    );

    let (_, res_disjoint) = infer_js(
        "const m = new Map();\nconst k = 'a';\nm.set(k, 'hello');\nm.delete('b');\nm.get(k).toUpperCase();\n",
        strict,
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
    assert_eq!(binding_display(&hir, &res, "id"), "1");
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
            imported_nominals: res_a.exported_nominals.clone(),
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
