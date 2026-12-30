use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z6.js"),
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
fn z6a_constructible_stdlib_literals_and_nested_namespace_ctors() {
    let src = r#"
const audio = new Audio();
const p = audio.play();
void p;

const err = new WebAssembly.RuntimeError("trap");
const msg = err.message;
void msg;

const transform = new XRRigidTransform();
const m = transform.matrix;
void m;

/**
 * @param {XRSession} session
 * @param {WebGL2RenderingContext} gl
 */
function makeXr(session, gl) {
    const binding = new XRWebGLBinding(session, gl);
    const layer = new XRWebGLLayer(session, gl);
    const media = new XRMediaBinding(session);
    void binding;
    void layer;
    void media;
}
void makeXr;

const enc = GPURenderBundleEncoder;
void enc;
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn z6b_stdlib_type_param_defaults_and_constraints() {
    let src = r#"
const bytes = new Uint8Array(16);
const sliced = bytes.buffer.slice(0, 8);
void sliced;

const view = new DataView(new ArrayBuffer(8));
const len = view.buffer.byteLength;
void len;

const list = document.querySelectorAll("button");
const first = list[0];
if (first) {
    first.addEventListener("click", () => {});
}
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn z6c_builtins_webgpu_webxr_wasm_and_feature_detection() {
    let src = r#"
/** @param {() => void} cb */
function fnToString(cb) {
    return cb.toString();
}
void fnToString;

const arr = [1, 2, 3];
const ctor = arr.constructor;
void ctor;

const obj = {};
Error.captureStackTrace(obj);

async function loadWasm() {
    const res = await WebAssembly.instantiateStreaming(fetch("mod.wasm"));
    return res;
}
void loadWasm;

const ex = new WebAssembly.Exception(new WebAssembly.Tag({ parameters: [] }), []);
void ex;

/**
 * @param {HTMLElement} el
 */
function featureDetect(el) {
    if (typeof el.customMethod === "function") {
        el.customMethod();
    }
    if (typeof el.optionalProp !== "undefined") {
        void el.optionalProp;
    }
    if ("inProp" in el) {
        void el.inProp;
    }
}
void featureDetect;

/**
 * @param {GPUDevice} device
 */
function webgpuCheck(device) {
    const qs = device.createQuerySet({ type: "occlusion", count: 1 });
    qs.destroy();
    const bundle = device.createRenderBundleEncoder({ colorFormats: ["bgra8unorm"] });
    bundle.setStencilReference(0);
    bundle.setBlendConstant([0, 0, 0, 1]);
    const usage = GPUTextureUsage.TRANSIENT_ATTACHMENT;
    void usage;
}
void webgpuCheck;

/**
 * @param {XRSession} session
 * @param {XRInputSource} source
 * @param {WebGL2RenderingContext} gl
 */
function webxrCheck(session, source, gl) {
    void session.environmentBlendMode;
    void session.enabledFeatures;
    void session.visibilityState;
    void source.hand;
    void gl.RGB4;
    return gl.makeXRCompatible();
}
void webxrCheck;
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "expected no diagnostics, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn z6c_unguarded_missing_property_still_errors() {
    let src = r#"
/**
 * @param {HTMLElement} el
 */
function bad(el) {
    el.customMethod();
}
void bad;

const fc = document.body.firstChild;
if (fc) {
    void fc.classList;
}
"#;
    let res = infer_js(src, false);
    let prop_errs = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::PropertyNotFound)
        .count();
    assert!(
        prop_errs >= 2,
        "expected at least 2 property-not-found diagnostics, got: {:?}",
        res.diagnostics
    );
}
