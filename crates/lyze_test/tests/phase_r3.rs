use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> (lyze_hir::HirUnit, lyze_types::UnitInferenceResult) {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_r3.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict,
        ..InferOptions::default()
    };
    let res = infer_unit(&hir, &opts);
    ((*hir).clone(), res)
}

fn diag_codes(res: &lyze_types::UnitInferenceResult) -> Vec<TypeDiagCode> {
    res.diagnostics.iter().map(|d| d.code).collect()
}

#[test]
fn r3_complete_if_else_promotes_uninit_let_and_preserves_callable() {
    let src = r#"
function a(x) { return x; }
function b(x) { return x + 1; }
export function make(c) {
  let fn;
  if (c) {
    fn = a;
  } else {
    fn = b;
  }
  fn.setName = () => fn;
  const r = fn.setName();
  return r(1);
}
"#;
    let (hir, res) = infer_js(src, false);
    assert!(
        res.diagnostics
            .iter()
            .all(|d| d.code == TypeDiagCode::CannotInferType),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let fn_idx = hir.bindings.iter().position(|b| &*b.name == "fn").unwrap();
    let fn_ty = res.binding_types[fn_idx];
    assert!(
        !res.store.is_nullable(fn_ty),
        "expected fn to be promoted without undefined, got: {}",
        res.store.display(fn_ty)
    );
}

#[test]
fn r3_scoped_sync_setup_call_and_pre_init_read_soundness() {
    let ok_src = r#"
class Renderer {
  constructor() {
    let state;
    function initGL() {
      state = { ok: true };
    }
    initGL();
    this.ok = state.ok;
  }
}
export const r = new Renderer();
"#;
    let (_, ok_res) = infer_js(ok_src, false);
    assert!(
        ok_res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        ok_res.diagnostics
    );

    let bad_src = r#"
export function run() {
  let state;
  function bad() {
    return state.ok;
  }
  function initGL() {
    state = { ok: true };
  }
  bad();
  initGL();
}
"#;
    let (_, bad_res) = infer_js(bad_src, false);
    assert!(
        diag_codes(&bad_res).contains(&TypeDiagCode::NullableAccess),
        "expected NullableAccess for pre-init read, got: {:?}",
        bad_res.diagnostics
    );
}

#[test]
fn r3_hoisted_class_skeleton_exposes_members_to_earlier_fn() {
    let src = r#"
export function readChunk(c) {
  /** @param {Chunk} chunk */
  function inner(chunk) {
    return chunk.size + chunk.getId();
  }
  return inner(c);
}

class Chunk {
  constructor(id, size) {
    this.id = id;
    this.size = size;
  }
  getId() {
    return this.id;
  }
}
"#;
    let (_, res) = infer_js(src, false);
    assert!(
        !diag_codes(&res).contains(&TypeDiagCode::PropertyNotFound),
        "expected hoisted Chunk members to be found, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn r3_getter_setter_pair_is_writable_getter_only_is_readonly() {
    let src = r#"
class Box {
  constructor() {
    this._material = 1;
    this._version = 0;
  }
  get material() {
    return this._material;
  }
  set material(v) {
    this._material = v;
  }
  get version() {
    return this._version;
  }
}

export function test() {
  const b = new Box();
  b.material = 2;
  b.version = 3;
}
"#;
    let (_, res) = infer_js(src, false);
    let ro_diags: Vec<_> = res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::ReadonlyAssign)
        .collect();
    assert_eq!(
        ro_diags.len(),
        1,
        "expected exactly 1 readonly-assign (for version only), got: {:?}",
        ro_diags
    );
    assert!(
        ro_diags[0].message.contains("version"),
        "expected readonly-assign on version, got: {:?}",
        ro_diags[0]
    );
}

#[test]
fn r3_object_define_properties_on_this_preserves_value_type() {
    let src = r#"
class Vec3 {
  constructor(x) {
    this.x = x;
  }
  set(v) {
    this.x = v;
  }
}

class Obj {
  constructor() {
    const position = new Vec3(0);
    Object.defineProperties(this, {
      position: { value: position, writable: false },
    });
  }
}

export function move() {
  const o = new Obj();
  o.position.set(1);
  return o.position.x;
}
"#;
    let (_, res) = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r3_writer_callee_first_class_method_ordering() {
    let src = r#"
class Inspector {
  constructor() {
    this.currentFrame = null;
  }
  finish() {
    return this.currentFrame.count;
  }
  begin() {
    this.currentFrame = this._createFrame();
  }
  _createFrame() {
    return { count: 0 };
  }
}
export const i = new Inspector();
"#;
    let (_, res) = infer_js(src, false);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
}

#[test]
fn r3_monotonic_init_view_default_vs_external_dispose_and_strict() {
    let src = r#"
class Backend {
  constructor() {
    /** @type {{ draw: () => void } | null} */
    this.device = null;
    this._initialized = false;
  }
  init() {
    if (this._initialized) return Promise.resolve();
    return new Promise((resolve, reject) => {
      if (!globalThis.ok) {
        reject(new Error("no gpu"));
        return;
      }
      this.device = { draw() {} };
      this._initialized = true;
      resolve();
    });
  }
  render() {
    this.device.draw();
  }
  renderDestructured() {
    const { device } = this;
    device.draw();
  }
  dispose() {
    this.device.draw();
    this.device = null;
  }
}

export function ext() {
  const b = new Backend();
  b.device.draw();
}
"#;
    let (_, default_res) = infer_js(src, false);
    let default_nullables: Vec<_> = default_res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NullableAccess)
        .collect();
    assert_eq!(
        default_nullables.len(),
        2,
        "expected exactly 2 NullableAccess (dispose + external), got: {:?}",
        default_nullables
    );

    let (_, strict_res) = infer_js(src, true);
    let strict_nullables: Vec<_> = strict_res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NullableAccess)
        .collect();
    assert!(
        strict_nullables.len() >= 4,
        "expected >= 4 NullableAccess in strict mode, got: {:?}",
        strict_nullables
    );
}
