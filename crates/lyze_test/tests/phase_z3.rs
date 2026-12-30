use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, infer_unit};

fn infer_js(src: &str, strict: bool) -> lyze_types::UnitInferenceResult {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_z3.js"),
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
fn z3c_method_only_this_prop_harvest_and_destructured_deps() {
    let src = r#"
class MyDate {
    constructor(ts) {
        this.parse(ts);
    }
    parse(ts) {
        this.$d = new Date(ts);
        this.init();
    }
    init() {
        const { $d } = this;
        this.$D = $d.getDate();
    }
    day() {
        return Math.min(this.$D, 31);
    }
}
export { MyDate };
"#;
    let res = infer_js(src, false);
    assert!(
        res.diagnostics
            .iter()
            .all(|d| d.code != TypeDiagCode::TypeMismatch && d.code != TypeDiagCode::NullableAccess),
        "method-only this.$D written after destructuring const {{ $d }} = this should be number: {:?}",
        res.diagnostics
    );
}

#[test]
fn z3e_monotonic_init_ordering_and_promise_executor() {
    let src = r#"
class Device {
    draw() {}
}
class NodeMgr {
    constructor() {
        this.count = 1;
    }
}
class Backend {
    constructor() {
        /** @type {?Device} */
        this.device = null;
        /** @type {?NodeMgr} */
        this.nodes = null;
        this._initPromise = null;
    }
    init() {
        this.device = new Device();
        this._initPromise = new Promise(async (resolve) => {
            this.nodes = new NodeMgr();
            resolve();
        });
    }
    render() {
        this.device.draw();
        return this.nodes.count;
    }
    dispose() {
        this.device.draw();
        this.device = null;
        this.nodes = null;
    }
}
const b = new Backend();
b.device.draw();
"#;
    let default_res = infer_js(src, false);
    let default_nulls: Vec<_> = default_res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NullableAccess)
        .collect();
    assert_eq!(
        default_nulls.len(),
        2,
        "expected exactly 2 nullable-access (dispose + external), got: {default_nulls:?}"
    );

    let strict_res = infer_js(src, true);
    let strict_nulls: Vec<_> = strict_res
        .diagnostics
        .iter()
        .filter(|d| d.code == TypeDiagCode::NullableAccess)
        .collect();
    assert!(
        strict_nulls.len() >= 4,
        "strict mode must still report nullable-access inside render(): {strict_nulls:?}"
    );
}

#[test]
fn z3g_exit_flow_this_field_deltas_and_scoped_invalidation() {
    let positive = r#"
class Box {
    constructor() {
        this.min = 0;
    }
    makeEmpty() {}
}
class Geometry {
    constructor() {
        /** @type {Box | null} */
        this.boundingBox = null;
    }
    computeBoundingBox() {
        if (this.boundingBox === null) {
            this.boundingBox = new Box();
        }
        this.boundingBox.makeEmpty();
        return this.boundingBox.min;
    }
}
const g = new Geometry();
g.computeBoundingBox();
const m = g.boundingBox.min;
export { Geometry, m };
"#;
    let pos_res = infer_js(positive, false);
    assert!(
        !pos_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "scoped call invalidation and exit-flow this_field_deltas should preserve boundingBox: {:?}",
        pos_res.diagnostics
    );

    let negative = r#"
class Cursor {
    constructor() {
        this.value = 1;
    }
}
class Ctx {
    constructor() {
        /** @type {?Cursor} */
        this.current = null;
    }
}
function resetContext(ctx) {
    ctx.current = null;
}
/** @param {Ctx} ctx */
function parse(ctx) {
    if (ctx.current !== null) {
        resetContext(ctx);
        return ctx.current.value;
    }
    return 0;
}
export { parse };
"#;
    let neg_res = infer_js(negative, false);
    assert!(
        neg_res
            .diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "passing ctx as argument must invalidate ctx.current (historical bug #28): {:?}",
        neg_res.diagnostics
    );
}

#[test]
fn z3a_ctor_bind_this_preserved() {
    let src = r#"
class Pointer {
    constructor() {
        this.count = 0;
        this.onPointerDown = this.onPointerDown.bind(this);
    }
    onPointerDown() {
        this.count += 1;
    }
    register(cb) {
        cb();
    }
    setup() {
        this.register(this.onPointerDown);
    }
}
export { Pointer };
"#;
    let res = infer_js(src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::UnboundMethod),
        "constructor .bind(this) must not be overwritten by unbound prototype method: {:?}",
        res.diagnostics
    );
}

#[test]
fn z3b_define_property_and_prototype_object_this() {
    let src = r#"
function Widget(value) {
    this.value = value;
}
Widget.prototype = {
    read() {
        return this.value;
    },
};
const target = { count: 1 };
Object.defineProperty(target, "double", {
    get() {
        return this.count * 2;
    },
});
export { Widget, target };
"#;
    let res = infer_js(src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::PropertyNotFound),
        "defineProperty descriptor and prototype literal should bind this to target/instance: {:?}",
        res.diagnostics
    );
}

#[test]
fn z3d_hoisted_subclass_extends_parent() {
    let src = r#"
function make() {
    return new Sub();
}
/** @param {Base} b */
function take(b) {
    return b;
}
take(make());
class Base {}
class Sub extends Base {}
export { make, take, Base, Sub };
"#;
    let res = infer_js(src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::TypeMismatch),
        "hoisted subclass skeleton should resolve super_class: {:?}",
        res.diagnostics
    );
}

#[test]
fn z3f_strict_null_guard_marks_else_unreachable() {
    let src = r#"
class Gen {
    constructor() {
        this._ggx = null;
        this._mat = null;
    }
    build() {
        if (this._ggx === null) {
            this._mat = { id: 1 };
        }
        return this._mat.id;
    }
}
export { Gen };
"#;
    let res = infer_js(src, false);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == TypeDiagCode::NullableAccess),
        "strict null check on null field should treat else branch unreachable: {:?}",
        res.diagnostics
    );
}
