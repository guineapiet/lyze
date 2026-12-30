use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z2.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
}

#[test]
fn z2a_deferred_object_literal_method_and_const_arrow_before_init() {
    let html_like = r#"
let camera;
const layers = {
    'Toggle': function () {
        camera.layers.toggle(0);
    },
};
Promise.resolve().then(() => {
    init();
});
function init() {
    camera = { layers: { toggle(n) { return n; } } };
}
export { layers };
"#;
    let res = infer_js(html_like, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "deferred object-literal method before init() should have no nullable-access: {:?}",
        res.diagnostics
    );

    let plugin_like = r#"
let $u;
const prettyUnit = unit => $u.p(unit);
class Duration {
    constructor(u) {
        this.u = prettyUnit(u);
    }
    format() {
        return $u.s(this.u);
    }
}
export default (u) => {
    $u = u;
    return new Duration('ms');
};
"#;
    let plugin_res = infer_js(plugin_like, false);
    assert!(
        !plugin_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "pre-writer const arrow and class method should promote after export default: {:?}",
        plugin_res.diagnostics
    );
}

#[test]
fn z2a_sync_pre_init_call_still_emits_nullable_access() {
    let src = r#"
let x;
const bad = () => x.a;
bad();
x = { a: 1 };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "synchronous pre-init call must still emit nullable-access (V8 Law V3): {:?}",
        res.diagnostics
    );

    let explicit_undef = r#"
let x;
function maybeInit(cond) {
    if (cond) {
        x = { a: 1 };
    } else {
        x = undefined;
    }
}
function use() {
    return x.a;
}
export { maybeInit, use };
"#;
    let undef_res = infer_js(explicit_undef, false);
    assert!(
        undef_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "explicit undefined write must block async promotion: {:?}",
        undef_res.diagnostics
    );
}

#[test]
fn z2a_local_closure_sync_call_propagates_outer_write() {
    let src = r#"
export function run() {
    let is;
    const _loop = function () {
        is = 1;
    };
    _loop();
    return is + 2;
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "local closure sync call should propagate outer write to caller env: {:?}",
        res.diagnostics
    );
}

#[test]
fn z2b_module_lazy_singleton_guard_before_class_use() {
    let src = r#"
let _target = null;
function ensure() {
    if (_target === null) {
        _target = { ok: true };
    }
}
export class C {
    run() {
        ensure();
        return _target.ok;
    }
}
"#;
    let res = infer_js(src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "lazy singleton initialized by ensure() before read should not emit nullable-access: {:?}",
        res.diagnostics
    );

    let partial_branch = r#"
export function check(cond) {
    let x = null;
    if (cond) {
        x = { a: 1 };
    }
    return x.a;
}
"#;
    let partial_res = infer_js(partial_branch, false);
    assert!(
        partial_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "partial branch without lazy guard must still emit nullable-access: {:?}",
        partial_res.diagnostics
    );
}
