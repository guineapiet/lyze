use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{
    ExportArena, ExportedNominalDef, ExportedPropTy, ExportedTy, InferOptions, NominalKey,
    NominalOrigin, PropVisibility, TypeDiagCode, TypeDiagnostic, infer_unit,
};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z9.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    infer_unit(&hir, &InferOptions::default())
        .diagnostics
        .into_iter()
        .filter(|d| {
            !matches!(
                d.code,
                TypeDiagCode::MayThrow | TypeDiagCode::FloatingPromise
            )
        })
        .collect()
}

fn check_js_codes(src: &str) -> Vec<TypeDiagCode> {
    check_js(src).into_iter().map(|d| d.code).collect()
}

#[test]
fn z9a_labeled_break_keeps_post_label_reachable() {
    let src = r#"
function run(cond, x) {
    let y = 0;
    let z = 0;
    while (cond) {
        a: {
            if (x > 0) break a;
            y = 1;
        }
        z = x + 1;
    }
    return y + z;
}
run(true, 2);
"#;
    let diags = check_js(src);
    assert!(
        diags
            .iter()
            .all(|d| d.code == TypeDiagCode::CannotInferType),
        "expected 0 errors, got: {diags:?}"
    );

    let labeled_block = r#"
function f(flag) {
    let x = 0;
    done: {
        if (flag) break done;
        x = 1;
    }
    const y = x + 2;
    return y;
}
f(true);
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/z9a_block.js"),
        FileKind::Js,
        Arc::from(labeled_block),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let res = infer_unit(&hir, &InferOptions::default());
    assert!(res.diagnostics.is_empty(), "got {:?}", res.diagnostics);
    let y_idx = hir
        .bindings
        .iter()
        .position(|b| &*b.name == "y")
        .expect("binding y");
    assert!(
        !matches!(
            res.store.get(res.binding_types[y_idx]),
            lyze_types::Ty::Unknown
        ),
        "expected y after labeled break to be typed, not unknown"
    );
}

#[test]
fn z9b_equality_flag_implication_and_false_sentinel_union() {
    let ok_bool_eq = r#"
function write(includeNormals) {
    const w = includeNormals ? { write() {} } : null;
    if (includeNormals === true) {
        w.write();
    }
}
write(true);
"#;
    let diags = check_js(ok_bool_eq);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let bad_bool_eq = r#"
function write(includeNormals) {
    const w = includeNormals ? { write() {} } : null;
    if (includeNormals === false) {
        w.write();
    }
}
write(true);
"#;
    assert_eq!(
        check_js_codes(bad_bool_eq),
        vec![TypeDiagCode::NullableAccess]
    );

    let ok_str_eq = r#"
function run(phase) {
    const buf = phase === "second" ? { flush() {} } : null;
    if (phase === "second") {
        buf.flush();
    }
}
run("second");
"#;
    let diags = check_js(ok_str_eq);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let ok_sentinel = r#"
function hit(ok) {
    if (!ok) return false;
    return { normal: 1 };
}
const r = hit(true);
if (r) {
    const n = r.normal;
    n + 1;
}
"#;
    let diags = check_js(ok_sentinel);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");
}

#[test]
fn z9c_prototype_this_spread_open_delete_and_jsdoc_object() {
    let proto_src = r#"
function CanvasTex(canvas) {
    this._canvas = canvas;
}
CanvasTex.prototype = {
    _canvas: null,
    getWidth: function() {
        return this._canvas.width;
    }
};
new CanvasTex({ width: 10 });
"#;
    let diags = check_js(proto_src);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let spread_delete = r#"
/** @param {object} ctx */
function cloneCtx(ctx) {
    const copy = { ...ctx };
    delete copy.material;
    return copy.extra;
}
cloneCtx({});
"#;
    let diags = check_js(spread_delete);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let jsdoc_obj_ok = r#"
/** @param {Object} msg */
function debug(msg) {
    return msg;
}
debug("hello");
debug(42);
"#;
    let diags = check_js(jsdoc_obj_ok);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let jsdoc_obj_bad = r#"
/** @param {Object} msg */
function debug(msg) {
    return msg;
}
debug(null);
"#;
    assert_eq!(
        check_js_codes(jsdoc_obj_bad),
        vec![TypeDiagCode::TypeMismatch]
    );
}

#[test]
fn z9d_closure_path_narrowing_and_stdlib_members() {
    let closure_src = r#"
function run(api) {
    if (typeof api.instantiateStreaming === "function") {
        Promise.resolve().then(() => {
            api.instantiateStreaming();
        });
    }
}
run({});
"#;
    let diags = check_js(closure_src);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let stdlib_src = r#"
/**
 * @param {WebGL2RenderingContext} gl
 * @param {GPURenderPassEncoder} pass
 */
function render(gl, pass) {
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    pass.executeBundles([]);
    document.querySelectorAll(".item").forEach((el) => {
        el.style.color = "red";
    });
}
"#;
    let diags = check_js(stdlib_src);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");
}

#[test]
fn z9_cross_module_param_truthy_non_null_fields() {
    let key = NominalKey {
        origin: NominalOrigin::Module {
            file_hash: 42,
            def_idx: 0,
        },
        name: Box::from("ShaderPass"),
    };
    let mut arena = ExportArena::default();
    arena.nominals.push(Arc::new(ExportedNominalDef {
        key: key.clone(),
        parent: None,
        properties: vec![ExportedPropTy {
            name: Box::from("uniforms"),
            ty: ExportedTy::Union(vec![
                ExportedTy::Object(lyze_types::ExportedObjectTy {
                    properties: Vec::new(),
                    string_index: None,
                    number_index: None,
                    nominal: None,
                    init_fields: Vec::new(),
                    open: true,
                    frozen: false,
                    null_proto: false,
                }),
                ExportedTy::Null,
            ]),
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        string_index: None,
        number_index: None,
        open: false,
        strict_closed: false,
        init_fields: Vec::new(),
        param_truthy_non_null_fields: vec![(0, Box::from("uniforms"))],
        super_type_args: Vec::new(),
        alias_ty: None,
        abstract_methods: Vec::new(),
        explicit_void_methods: Vec::new(),
    }));
    let ctor_ty = ExportedTy::Callable(lyze_types::ExportedCallableTy {
        call_sigs: Vec::new(),
        ctor_sigs: vec![lyze_types::ExportedFnSig {
            params: vec![lyze_types::ExportedParamTy {
                name: Box::from("shader"),
                ty: ExportedTy::Object(lyze_types::ExportedObjectTy {
                    properties: Vec::new(),
                    string_index: None,
                    number_index: None,
                    nominal: None,
                    init_fields: Vec::new(),
                    open: true,
                    frozen: false,
                    null_proto: false,
                }),
                optional: false,
            }],
            rest_param: None,
            ret: Box::new(ExportedTy::Nominal(key)),
            throws: Vec::new(),
            ambient_throws: Vec::new(),
            rejects: Vec::new(),
            summary: None,
            arity: lyze_types::ArityMode::PlainJs,
            call_kind: lyze_types::FnCallKind::ClassCtor { is_abstract: false },
            this_ty: None,
            returns_this: false,
            type_predicate: None,
            tp_base: 0,
            tp_count: 0,
        }],
        is_abstract_ctor: false,
        static_props: Vec::new(),
        prototype_ty: None,
        nominal: None,
        open: true,
    });
    let src = r#"
const pass = new ShaderPass({ uniforms: {} });
const u = pass.uniforms.amount;
"#;
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/use_pass.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        external_globals: vec![(Box::from("ShaderPass"), ctor_ty)],
        imported_nominals: arena.nominals,
        ..InferOptions::default()
    };
    let res = infer_unit(&hir, &opts);
    assert!(res.diagnostics.is_empty(), "got {:?}", res.diagnostics);
}
