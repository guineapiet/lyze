use std::path::PathBuf;

use lyze_check::{CheckOptions, check_file, infer_file_units};
use lyze_db::{Durability, PositionEncoding, RootDatabase, line_index};
use lyze_ide::{completions, goto_definition, hover, inlay_hints, signature_help};
use lyze_syntax::{JsParseMode, parse_html, parse_importmap, parse_js_diagnostics};
use lyze_types::{
    BigIntDomain, Bound, CHAR_DIGIT, FnSig, NanState, NumDomain, ParamTy, PropTy, StrDomain,
    SymbolDomain, Ty, TypeId, TypeStore,
};

fn build_diverse_store() -> (TypeStore, Vec<TypeId>) {
    let mut store = TypeStore::new();
    let num_42 = store.number_lit(42.0f64.to_bits());
    let num_99 = store.number_lit(99.0f64.to_bits());
    let str_a = store.string_lit("a");
    let str_b = store.string_lit("b");
    let bool_t = store.bool_lit(true);
    let bool_f = store.bool_lit(false);

    let union_num_str = store.union([TypeStore::NUMBER, TypeStore::STRING]);
    let union_str_null = store.union([TypeStore::STRING, TypeStore::NULL]);
    let union_lit_ab = store.union([str_a, str_b]);

    let obj_a = store.object(vec![PropTy {
        name: "a".into(),
        ty: TypeStore::NUMBER,
        optional: false,
        readonly: false,
        visibility: lyze_types::PropVisibility::Public,
    }]);
    let obj_ab = store.object(vec![
        PropTy {
            name: "a".into(),
            ty: TypeStore::NUMBER,
            optional: false,
            readonly: false,
            visibility: lyze_types::PropVisibility::Public,
        },
        PropTy {
            name: "b".into(),
            ty: TypeStore::STRING,
            optional: false,
            readonly: false,
            visibility: lyze_types::PropVisibility::Public,
        },
    ]);
    let obj_tag_a = store.object(vec![PropTy {
        name: "kind".into(),
        ty: str_a,
        optional: false,
        readonly: false,
        visibility: lyze_types::PropVisibility::Public,
    }]);
    let obj_tag_b = store.object(vec![PropTy {
        name: "kind".into(),
        ty: str_b,
        optional: false,
        readonly: false,
        visibility: lyze_types::PropVisibility::Public,
    }]);

    let arr_num = store.array(TypeStore::NUMBER);
    let arr_str = store.array(TypeStore::STRING);
    let tup_num_str = store.intern(Ty::Tuple(vec![TypeStore::NUMBER, TypeStore::STRING]));
    let prom_num = store.promise(TypeStore::NUMBER);
    let map_sn = store.intern(Ty::Map(TypeStore::STRING, TypeStore::NUMBER));
    let set_str = store.intern(Ty::Set(TypeStore::STRING));

    let nom_et = store.new_stdlib_nominal("EventTarget", None);
    let nom_node = store.new_stdlib_nominal("Node", Some(nom_et));
    let nom_elem = store.new_stdlib_nominal("Element", Some(nom_node));
    let nom_html = store.new_stdlib_nominal("HTMLElement", Some(nom_elem));
    let nom_input = store.new_stdlib_nominal("HTMLInputElement", Some(nom_html));
    let ty_et = store.object_full(vec![], None, Some(nom_et));
    let ty_node = store.object_full(vec![], None, Some(nom_node));
    let ty_elem = store.object_full(vec![], None, Some(nom_elem));
    let ty_html = store.object_full(vec![], None, Some(nom_html));
    let ty_input = store.object_full(vec![], None, Some(nom_input));

    let fn_n_to_s = store.function(FnSig::simple(
        vec![ParamTy {
            name: "x".into(),
            ty: TypeStore::NUMBER,
            optional: false,
        }],
        None,
        TypeStore::STRING,
    ));
    let fn_u_to_s = store.function(FnSig::simple(
        vec![ParamTy {
            name: "x".into(),
            ty: TypeStore::UNKNOWN,
            optional: false,
        }],
        None,
        TypeStore::STRING,
    ));

    let num_0_10 = store.refined_number(NumDomain::closed(0.0, 10.0, false, NanState::Latent));
    let num_0_1_open = store.refined_number(NumDomain::unit_open_hi());
    let num_nz = store.refined_number(NumDomain::not_zero(false, NanState::Latent));
    let num_ge0_int = store.refined_number(NumDomain::non_negative_int());
    let num_0_10_nan =
        store.refined_number(NumDomain::closed(0.0, 10.0, false, NanState::Explicit));

    let str_ne = store.refined_string(StrDomain::non_empty());
    let str_pfx = store.refined_string(StrDomain::top().narrow_starts_with("https://", true));
    let str_sfx = store.refined_string(StrDomain::top().narrow_ends_with(".json", true));
    let mut digits_dom = StrDomain::top();
    digits_dom.charset = CHAR_DIGIT;
    digits_dom.len = NumDomain::closed(1.0, 5.0, true, NanState::Absent);
    let str_digits = store.refined_string(digits_dom);

    let bi_ge0 = store.refined_bigint(BigIntDomain::range(Some(0), None));
    let bi_nz = store.refined_bigint(BigIntDomain::not_zero());
    let sym_u1 = store.refined_symbol(SymbolDomain::Unique(1));
    let sym_u2 = store.refined_symbol(SymbolDomain::Unique(2));

    let types = vec![
        TypeStore::NEVER,
        TypeStore::UNKNOWN,
        TypeStore::ANY,
        TypeStore::ERROR,
        TypeStore::DYNAMIC_PARAM,
        TypeStore::DYNAMIC_DTS,
        TypeStore::DYNAMIC_EXTERNAL_URL,
        TypeStore::NUMBER,
        TypeStore::STRING,
        TypeStore::BOOLEAN,
        TypeStore::BIGINT,
        TypeStore::SYMBOL,
        TypeStore::NULL,
        TypeStore::UNDEFINED,
        TypeStore::VOID,
        num_42,
        num_99,
        str_a,
        str_b,
        bool_t,
        bool_f,
        union_num_str,
        union_str_null,
        union_lit_ab,
        obj_a,
        obj_ab,
        obj_tag_a,
        obj_tag_b,
        arr_num,
        arr_str,
        tup_num_str,
        prom_num,
        map_sn,
        set_str,
        ty_et,
        ty_node,
        ty_elem,
        ty_html,
        ty_input,
        fn_n_to_s,
        fn_u_to_s,
        num_0_10,
        num_0_1_open,
        num_nz,
        num_ge0_int,
        num_0_10_nan,
        str_ne,
        str_pfx,
        str_sfx,
        str_digits,
        bi_ge0,
        bi_nz,
        sym_u1,
        sym_u2,
    ];
    let _ = Bound::finite(0.0, true);
    (store, types)
}

#[test]
fn subtyping_and_union_algebraic_laws() {
    let (mut store, types) = build_diverse_store();
    assert!(types.len() >= 25);

    for &t in &types {
        assert!(
            store.is_assignable(t, t),
            "reflexivity failed for {}",
            store.display(t)
        );
        assert!(
            store.is_assignable(TypeStore::NEVER, t),
            "bottom failed for {}",
            store.display(t)
        );
        assert!(
            store.is_assignable(t, TypeStore::UNKNOWN),
            "top failed for {}",
            store.display(t)
        );
        assert_eq!(
            store.union([t, t]),
            t,
            "idempotence failed for {}",
            store.display(t)
        );
        assert_eq!(
            store.union([t, TypeStore::NEVER]),
            t,
            "union identity failed for {}",
            store.display(t)
        );
    }

    for &a in &types {
        for &b in &types {
            assert_eq!(
                store.is_disjoint(a, b),
                store.is_disjoint(b, a),
                "disjoint symmetry failed for ({}, {})",
                store.display(a),
                store.display(b)
            );
            if store.is_disjoint(a, b) && a != TypeStore::NEVER && b != TypeStore::NEVER {
                assert!(
                    !store.is_assignable(a, b),
                    "disjoint types should not be assignable: {} <: {}",
                    store.display(a),
                    store.display(b)
                );
                assert!(
                    !store.is_assignable(b, a),
                    "disjoint types should not be assignable: {} <: {}",
                    store.display(b),
                    store.display(a)
                );
            }
            assert_eq!(
                store.union([a, b]),
                store.union([b, a]),
                "union commutativity failed for ({}, {})",
                store.display(a),
                store.display(b)
            );
            let ab = store.union([a, b]);
            assert!(
                store.is_assignable(a, ab),
                "union upper bound failed: {} <: {}",
                store.display(a),
                store.display(ab)
            );
            assert!(
                store.is_assignable(b, ab),
                "union upper bound failed: {} <: {}",
                store.display(b),
                store.display(ab)
            );
        }
    }
}

#[test]
fn narrowing_non_degeneracy_preserves_wide_types() {
    let cases = [
        (
            "number_eq_throw",
            "export function f(a, b) { /** @type {number} */ const x = a; /** @type {number} */ const y = b; if (x === y) throw new Error('eq'); return x + y; }",
            "number",
        ),
        (
            "string_eq_throw",
            "export function f(a, b) { /** @type {string} */ const x = a; /** @type {string} */ const y = b; if (x === y) throw new Error('eq'); return x; }",
            "string",
        ),
        (
            "boolean_neq",
            "export function f(a, b) { /** @type {boolean} */ const x = a; /** @type {boolean} */ const y = b; if (x !== y) { return x; } return y; }",
            "boolean",
        ),
        (
            "object_eq_throw",
            "export function f() { const x = { a: 1 }; const y = { a: 2 }; if (x === y) throw new Error('eq'); return x.a; }",
            "{ a: number }",
        ),
        (
            "array_eq_throw",
            "export function f() { const x = [1, 2]; const y = [3, 4]; if (x === y) throw new Error('eq'); return x.length; }",
            "number[]",
        ),
        (
            "union_vs_member_neq",
            "export function f() { let x = Math.random() > 0.5 ? 1 : 'hi'; /** @type {number} */ let y = 2; if (x !== y) { return x; } return y; }",
            "1 | \"hi\"",
        ),
    ];

    for (name, src, expected_binding_ty) in cases {
        let mut db = RootDatabase::new();
        db.set_workspace_root(PathBuf::from("/"));
        let file = db
            .set_file_from_path(PathBuf::from("/case.js"), src, Durability::LOW)
            .expect("js file");
        let diags = check_file(&db, file);
        assert!(
            diags.is_empty(),
            "case `{name}` produced unexpected diagnostics: {diags:?}"
        );
        let units = infer_file_units(&db, file, CheckOptions::default());
        assert!(!units.is_empty(), "case `{name}` produced no units");
        let unit = &units[0];
        let x_idx = unit
            .hir
            .bindings
            .iter()
            .position(|b| &*b.name == "x")
            .expect("binding x");
        let ty = unit.inference.binding_types[x_idx];
        let display = unit.inference.store.display(ty);
        assert_ne!(display, "never", "case `{name}` degenerated to never");
        assert_ne!(display, "unknown", "case `{name}` degenerated to unknown");
        assert_eq!(display, expected_binding_ty, "case `{name}` type mismatch");

        for &expr_ty in &unit.inference.expr_types {
            let ed = unit.inference.store.display(expr_ty);
            assert_ne!(ed, "never", "case `{name}` expr degenerated to never");
        }
    }
}

fn sample_boundaries(s: &str, max_samples: usize) -> Vec<usize> {
    let mut bounds: Vec<usize> = s.char_indices().map(|(i, _)| i).collect();
    bounds.push(s.len());
    if bounds.len() <= max_samples {
        return bounds;
    }
    let last = bounds.len() - 1;
    let mut out = Vec::with_capacity(max_samples);
    for i in 0..max_samples {
        let idx = (i * last) / (max_samples - 1);
        out.push(bounds[idx]);
    }
    out.dedup();
    out
}

#[test]
fn prefix_truncation_and_cursor_stress_zero_panics() {
    let fixtures: [(&str, &str); 12] = [
        (
            "/app.js",
            "export class Counter { static n = 0; get val() { return Counter.n; } inc(d = 1) { return d + 1; } }\nconst c = new Counter();\nconsole.log(c.val);",
        ),
        (
            "/flow.js",
            "function run(x) { switch (x) { case 1: x = 2; case 2: return x; default: break; } try { return 1; } catch (e) { return e; } finally { console.log('ok'); } }",
        ),
        (
            "/unicode.js",
            "const msg = 'héllo 🚀 你好\\r\\nworld';\r\nconst len = msg.length;\r\nexport { msg, len };",
        ),
        (
            "/nul.js",
            "const a = 'x\0y';\nconst b = { [a]: 42 };\nexport default b;",
        ),
        (
            "/jsdoc.js",
            "/**\n * @param {{\n *   a: number,\n *   b?: string\n * }} opts\n * @returns {Promise<number>}\n */\nexport async function go(opts) { return opts.a; }",
        ),
        (
            "/index.html",
            "<!doctype html><html><head><base href=\"/app/\"><script type=\"importmap\">{\"imports\":{\"mod\":\"./mod.js\"}}</script></head><body><script type=\"module\">import { x } from 'mod'; console.log(x);</script></body></html>",
        ),
        (
            "/unclosed.html",
            "<html><body><template><script>let a = 1;</script></template><script>const x = document.querySelector('input'); x?.value;",
        ),
        (
            "/html_unicode.html",
            "<html><head><title>日本語 🎉</title></head><body>\r\n<script>const s = 'a\0b'; console.log(s);</script>\r\n</body></html>",
        ),
        (
            "/map.json",
            "{\"imports\":{\"foo\":\"./foo.js\",\"bar\":\"https://esm.sh/bar\"},\"scopes\":{\"/sub/\":{\"baz\":\"./baz.js\"}}}",
        ),
        (
            "/broken_map.json",
            "{\"imports\":{\"a\":123,\"b\":\"./x.js\",},\"scopes\":[]}",
        ),
        (
            "/lib.d.ts",
            "export interface Item { id: number; name?: string; }\nexport function load(id: number): Promise<Item>;\nexport function load(ids: number[]): Promise<Item[]>;",
        ),
        (
            "/complex.d.ts",
            "export type Unwrap<T> = T extends Promise<infer U> ? U : T;\nexport declare const thing: Unwrap<Promise<string>>;",
        ),
    ];

    for (path, content) in fixtures {
        let bounds = sample_boundaries(content, 40);
        for &end in &bounds {
            let slice = &content[..end];
            if path.ends_with(".html") {
                let _ = parse_html(slice);
            } else if path.ends_with(".json") {
                let _ = parse_importmap(slice);
            } else {
                let _ = parse_js_diagnostics(slice, JsParseMode::Module);
            }

            if path.ends_with(".json") {
                continue;
            }

            let mut db = RootDatabase::new();
            db.set_workspace_root(PathBuf::from("/"));
            let Some(file) = db.set_file_from_path(PathBuf::from(path), slice, Durability::LOW)
            else {
                continue;
            };
            let _ = check_file(&db, file);
            let _ = inlay_hints(&db, file, None);

            let idx = line_index(&db, file);
            let text = file.text(&db);
            let cursor_points = [0u32, (slice.len() / 2) as u32, slice.len() as u32];
            for raw_off in cursor_points {
                let _ = idx.line_col(raw_off, PositionEncoding::Utf8, text);
                let _ = idx.line_col(raw_off, PositionEncoding::Utf16, text);
                let _ = hover(&db, file, raw_off);
                let _ = completions(&db, file, raw_off);
                let _ = signature_help(&db, file, raw_off);
                let _ = goto_definition(&db, file, raw_off);
            }
        }
    }
}
