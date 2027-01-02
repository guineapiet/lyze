use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, NominalOrigin, Ty, TypeDiagCode, TypeStore, infer_unit};

fn infer_js(src: &str, options: InferOptions) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_r2.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &options)
}

#[test]
fn r2_user_node_class_does_not_collide_with_dom_node() {
    let res = infer_js(
        "class Node { mul(x) { return this; } }\nconst n = new Node();\nconst m = n.mul(2);\nconst bad = n.appendChild;\n",
        InferOptions {
            file_hash: 42,
            ..InferOptions::default()
        },
    );
    assert!(
        res.diagnostics
            .iter()
            .all(|d| !d.message.contains("does not exist on type `Node`")
                || d.message.contains("appendChild")),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let user_node_ty = res.expr_types.iter().copied().find(|&id| {
        matches!(res.store.get(id), Ty::Object(obj) if obj.nominal.is_some_and(|n| {
            let key = res.store.nominal_key(n);
            key.name.as_ref() == "Node" && matches!(key.origin, NominalOrigin::Module { file_hash: 42, .. })
        }))
    });
    assert!(
        user_node_ty.is_some(),
        "user class Node must have Module origin nominal key"
    );
}

#[test]
fn r2_cross_module_nominal_arena_preserves_deep_hierarchy() {
    let mut db = RootDatabase::new();
    let f_a = db.set_file(
        PathBuf::from("/a.js"),
        FileKind::Js,
        Arc::from(
            "export class Base { baseMethod() { return 1; } }\nexport class Sub1 extends Base { m1() { return 2; } }\nexport class Node extends Sub1 { mul(_x) { return this; } }\n",
        ),
        Durability::LOW,
    );
    let f_b = db.set_file(
        PathBuf::from("/b.js"),
        FileKind::Js,
        Arc::from(
            "import { Node } from './a.js';\nconst n = new Node();\nexport const r = n.mul(3).baseMethod();\nexport const k = n.m1();\n",
        ),
        Durability::LOW,
    );
    let diags_a = lyze_check::check_file(&db, f_a);
    let diags_b = lyze_check::check_file(&db, f_b);
    assert!(diags_a.is_empty(), "a.js diags: {diags_a:?}");
    assert!(diags_b.is_empty(), "b.js diags: {diags_b:?}");
}

#[test]
fn r2_unified_callable_prototype_static_and_assign() {
    let res = infer_js(
        "function Route(path) { this.path = path; }\nRoute.prototype.dispatch = function() { return this.path; };\nRoute.helper = function() { return 42; };\nObject.assign(Route, { tag: 'rt' });\nconst r = new Route('/home');\nconst p = r.dispatch();\nconst h = Route.helper();\nconst t = Route.tag;\n",
        InferOptions {
            file_hash: 7,
            ..InferOptions::default()
        },
    );
    assert!(
        res.diagnostics.is_empty(),
        "expected clean callable prototype/static inference, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn r2_callable_dispatch_invariants() {
    let res_class = infer_js("class Foo {}\nFoo();\n", InferOptions::default());
    assert!(
        res_class
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::ClassRequiresNew),
        "expected ClassRequiresNew, got: {:?}",
        res_class.diagnostics
    );

    let res_arrow = infer_js("const f = () => 1;\nnew f();\n", InferOptions::default());
    assert!(
        res_arrow
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NotConstructible),
        "expected NotConstructible, got: {:?}",
        res_arrow.diagnostics
    );

    let res_abs = infer_js(
        "/** @abstract */\nclass Base { constructor() {} }\nclass Child extends Base { constructor() { super(); } }\nnew Child();\nnew Base();\n",
        InferOptions::default(),
    );
    let abs_count = res_abs
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::AbstractInstantiation)
        .count();
    assert_eq!(
        abs_count, 1,
        "expected exactly 1 AbstractInstantiation, got: {:?}",
        res_abs.diagnostics
    );
}

#[test]
fn r2_callable_proxy_is_callable() {
    let res = infer_js(
        "const fn = (x) => x + 1;\nconst p = new Proxy(fn, {});\nconst y = p(41);\n",
        InferOptions::default(),
    );
    assert!(
        res.diagnostics.iter().all(|d| d.code.is_warning()),
        "expected callable Proxy to produce no errors, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn r2_union_absorption_precedence_and_void_normalization() {
    let mut store = TypeStore::new();
    assert_eq!(
        store.union([
            TypeStore::UNKNOWN,
            TypeStore::DYNAMIC_PARAM,
            TypeStore::ANY,
            TypeStore::ERROR
        ]),
        TypeStore::ERROR
    );
    assert_eq!(
        store.union([TypeStore::UNKNOWN, TypeStore::DYNAMIC_PARAM, TypeStore::ANY]),
        TypeStore::ANY
    );
    assert_eq!(
        store.union([TypeStore::UNKNOWN, TypeStore::DYNAMIC_PARAM]),
        TypeStore::DYNAMIC_PARAM
    );
    assert_eq!(
        store.union([TypeStore::NUMBER, TypeStore::UNKNOWN]),
        TypeStore::UNKNOWN
    );
    assert!(store.is_nullable(TypeStore::VOID));
    assert_eq!(store.remove_nullish(TypeStore::VOID), TypeStore::NEVER);
}
