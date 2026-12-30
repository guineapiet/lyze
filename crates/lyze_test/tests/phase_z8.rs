use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z8.js"),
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
fn z8a_scoped_uninit_placeholder_and_null_singleton_and_negatives() {
    let ok_src = r#"
function factory() {
    let instance = null;
    function setup() {
        instance = { value: 42 };
    }
    function read() {
        return instance.value;
    }
    setup();
    return read();
}
factory();
"#;
    let diags = check_js(ok_src);
    assert!(
        diags.is_empty(),
        "expected 0 errors for scoped null singleton, got: {diags:?}"
    );

    let chained_src = r#"
function makeMod() {
    let mod = {};
    let heap;
    function init() {
        mod.HEAP = heap = { len: 8 };
    }
    function size() {
        return heap.len;
    }
    init();
    return size();
}
makeMod();
"#;
    let diags = check_js(chained_src);
    assert!(
        diags.is_empty(),
        "expected 0 errors for chained assign setup write, got: {diags:?}"
    );

    let pre_init_read = r#"
let x;
const y = x.toUpperCase();
function init() {
    x = "hello";
}
init();
"#;
    let codes = check_js_codes(pre_init_read);
    assert!(
        codes.contains(&TypeDiagCode::NullableAccess),
        "expected nullable-access for read before init, got: {codes:?}"
    );

    let partial_branch = r#"
/** @param {boolean} cond */
function f(cond) {
    let x = null;
    if (cond) {
        x = "hi";
    }
    return x.toUpperCase();
}
f(true);
"#;
    let codes = check_js_codes(partial_branch);
    assert!(
        codes.contains(&TypeDiagCode::NullableAccess),
        "expected nullable-access for partial if without else, got: {codes:?}"
    );

    let explicit_reset = r#"
let x = "hi";
x = null;
const n = x.length;
"#;
    let codes = check_js_codes(explicit_reset);
    assert!(
        codes.contains(&TypeDiagCode::NullableAccess),
        "expected nullable-access after explicit x = null reset, got: {codes:?}"
    );
}

#[test]
fn z8b_pass_by_value_invalidation_ctor_setup_and_param_truthy() {
    let pass_by_val = r#"
class Target {
    constructor() {
        this.value = 1;
    }
}
class Renderer {
    /** @param {Target} t */
    initRenderTarget(t) {
        t.value = 2;
    }
}
class Pass {
    constructor() {
        /** @type {Target | null} */
        this._target = new Target();
    }
    /** @param {Renderer} r */
    render(r) {
        if (this._target) {
            r.initRenderTarget(this._target);
            return this._target.value;
        }
        return 0;
    }
}
"#;
    let diags = check_js(pass_by_val);
    assert!(
        diags.is_empty(),
        "expected 0 errors when passing this._target by value, got: {diags:?}"
    );

    let ctor_in_setup = r#"
class Node {
    constructor() {
        /** @type {{ count: number } | null} */
        this._history = { count: 1 };
    }
    setup() {
        return this._history.count;
    }
}
"#;
    let diags = check_js(ctor_in_setup);
    assert!(
        diags.is_empty(),
        "expected 0 errors for ctor-initialized field inside setup(), got: {diags:?}"
    );

    let param_truthy = r#"
class ShaderPass {
    /** @param {{ name: string } | undefined} [shader] */
    constructor(shader) {
        /** @type {{ name: string } | null} */
        this.uniforms = null;
        if (shader) {
            this.uniforms = shader;
        }
    }
}
const p = new ShaderPass({ name: "bleach" });
const n = p.uniforms.name;
"#;
    let diags = check_js(param_truthy);
    assert!(
        diags.is_empty(),
        "expected 0 errors when truthy arg passed to ShaderPass ctor, got: {diags:?}"
    );

    let reset_ctx_neg = r#"
/** @param {{ current: { id: number } | null }} ctx */
function resetContext(ctx) {
    ctx.current = null;
}
/** @param {{ current: { id: number } | null }} ctx */
function use(ctx) {
    if (ctx.current) {
        resetContext(ctx);
        return ctx.current.id;
    }
    return 0;
}
"#;
    let codes = check_js_codes(reset_ctx_neg);
    assert!(
        codes.contains(&TypeDiagCode::NullableAccess),
        "expected nullable-access after resetContext(ctx), got: {codes:?}"
    );
}

#[test]
fn z8c_in_place_const_obj_nested_for_of_and_closed_negative() {
    let ok_src = r#"
const cfg = { enabled: true };
function initCfg() {
    cfg.extra = 42;
}
initCfg();
const v = cfg.extra;

const ns = { sub: { a: 1 } };
ns.sub.b = 2;
const w = ns.sub.b;

const items = [{ name: "a" }];
for (const item of items) {
    item.tag = "ok";
}
const t = items[0].tag;
"#;
    let diags = check_js(ok_src);
    assert!(
        diags.is_empty(),
        "expected 0 errors for in-place const/nested/for-of enrichment, got: {diags:?}"
    );

    let closed_neg = r#"
const o = { count: 5 };
const m = o.missing;
"#;
    let codes = check_js_codes(closed_neg);
    assert!(
        codes.contains(&TypeDiagCode::PropertyNotFound),
        "expected property-not-found on closed unmutated object literal, got: {codes:?}"
    );
}

#[test]
fn z8d_member_splice_empty_array_widening_and_negative() {
    let ok_src = r#"
class Mesh {
    constructor() {
        this.faces = [];
    }
    addFace() {
        this.faces.push(1);
    }
}
const arr = [];
arr.splice(0, 0, "hello");
"#;
    let diags = check_js(ok_src);
    assert!(
        diags.is_empty(),
        "expected 0 errors for member/splice empty-array widening, got: {diags:?}"
    );

    let bad_push = r#"
/** @type {number[]} */
const nums = [1, 2];
nums.push("str");
"#;
    let codes = check_js_codes(bad_push);
    assert!(
        codes.contains(&TypeDiagCode::TypeMismatch),
        "expected type-mismatch pushing string into annotated number[], got: {codes:?}"
    );
}
