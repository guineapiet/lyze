use std::path::PathBuf;
use std::sync::Arc;

use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d3.js"),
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
                TypeDiagCode::FloatingPromise | TypeDiagCode::MayThrow
            )
        })
        .collect()
}

fn check_js_strict(src: &str) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/wave_d3_strict.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    let hir = unit_hir(&db, JsUnit::Standalone(file));
    let opts = InferOptions {
        strict: true,
        ..InferOptions::default()
    };
    infer_unit(&hir, &opts)
        .diagnostics
        .into_iter()
        .filter(|d| !matches!(d.code, TypeDiagCode::FloatingPromise))
        .collect()
}

fn has_code(diags: &[TypeDiagnostic], code: TypeDiagCode) -> bool {
    diags.iter().any(|d| d.code == code)
}

#[test]
fn d3_1_definite_assignment_private_fields_in_ctor() {
    let pos = r#"
class Grid {
    #count;
    constructor() {
        this.#count = 10;
    }
    getCount() {
        return this.#count.toFixed(0);
    }
}
const g = new Grid();
g.getCount();
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let branch_pos = r#"
class Boxed {
    #val;
    constructor(flag) {
        if (flag) {
            this.#val = 10;
        } else {
            this.#val = 20;
        }
    }
    double() {
        return this.#val * 2;
    }
}
new Boxed(true).double();
"#;
    let diags = check_js_strict(branch_pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let neg = r#"
class MaybeInit {
    #val;
    constructor(flag) {
        if (flag) {
            this.#val = 10;
        }
    }
    get() {
        return this.#val.toFixed(0);
    }
}
new MaybeInit(false).get();
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::NullableAccess),
        "expected NullableAccess for conditionally initialized private field, got: {diags:?}"
    );
}

#[test]
fn d3_2_multi_method_placeholder_null_union_and_cmp() {
    let pos = r#"
class QueryBuilder {
    constructor() {
        this.indexHint = null;
        this.orderSpecs = [];
    }
    execute() {
        if (this.indexHint !== null && this.indexHint.type === 'between') {
            return this.indexHint.min + this.indexHint.max;
        }
        return 0;
    }
    where(col, val) {
        this.indexHint = { type: 'eq', col, val };
        return this;
    }
    whereBetween(col, min, max) {
        this.indexHint = { type: 'between', col, min, max };
        return this;
    }
    orderBy(key, direction) {
        this.orderSpecs.push({ key, direction });
        return this.orderSpecs[0].key;
    }
}
new QueryBuilder().where('a', 1).whereBetween('b', 1, 5).orderBy('a', 'asc');
"#;
    let diags = check_js(pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let pos_obj_arr = r#"
function makeState() {
    const state = { enemies: [] };
    state.enemies.push({ hp: 100 });
    return state.enemies[0].hp;
}
makeState();
"#;
    let diags = check_js(pos_obj_arr);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let neg = r#"
class Fixed {
    constructor() {
        this.count = 0;
    }
    check() {
        return this.count === null;
    }
}
new Fixed().check();
"#;
    let diags = check_js(neg);
    assert!(
        has_code(&diags, TypeDiagCode::ImpossibleComparison),
        "expected ImpossibleComparison for non-nullable number === null, got: {diags:?}"
    );
}

#[test]
fn d3_3_cross_closure_null_widening() {
    let pos = r#"
export function createEffect(fn) {
    let cleanup = null;
    const node = {
        run() {
            if (typeof cleanup === 'function') {
                const prev = cleanup;
                cleanup = null;
                prev();
            }
            const res = fn();
            if (typeof res === 'function') {
                cleanup = res;
            }
        }
    };
    node.run();
    return function dispose() {
        if (typeof cleanup === 'function') {
            const prev = cleanup;
            cleanup = null;
            prev();
        }
    };
}
"#;
    let diags = check_js(pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let neg = r#"
function neverAssigned() {
    const cleanup = null;
    if (typeof cleanup === 'function') {
        cleanup();
    }
}
neverAssigned();
"#;
    let diags = check_js(neg);
    assert!(
        has_code(&diags, TypeDiagCode::NotCallable),
        "expected NotCallable for never-reassigned const null, got: {diags:?}"
    );
}

#[test]
fn d3_4_self_referential_object_literal() {
    let pos = r#"
const node = {
    state: 0,
    disposed: false,
    run() {
        if (node.disposed) return;
        node.state = 1;
    },
    runIfDirty() {
        if (node.state === 2) node.run();
    }
};
node.runIfDirty();
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let neg = r#"
const node = {
    state: 0,
    run() {
        return node.nonExistent;
    }
};
node.run();
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound on self-referential object typo, got: {diags:?}"
    );
}

#[test]
fn d3_5_es5_proto_unbound_define_property_and_expando() {
    let unbound_neg = r#"
function Router() {
    this.routes = [];
}
Router.prototype.find = function (path) {
    return this.routes.length + path.length;
};
const r = new Router();
const f = r.find;
f('/home');
"#;
    let diags = check_js(unbound_neg);
    assert!(
        has_code(&diags, TypeDiagCode::UnboundMethod),
        "expected UnboundMethod for detached ES5 prototype method, got: {diags:?}"
    );

    let define_prop_neg = r#"
function Route(pattern) {
    Object.defineProperty(this, 'pattern', { value: pattern });
}
const r = new Route('/home');
r.pattern = '/hacked';
"#;
    let diags = check_js(define_prop_neg);
    assert!(
        has_code(&diags, TypeDiagCode::ReadonlyAssign),
        "expected ReadonlyAssign for Object.defineProperty default writable:false, got: {diags:?}"
    );

    let expando_pos = r#"
function read() {
    return 1;
}
read.peek = () => 2;
const a = read();
const b = read.peek();
a + b;
"#;
    let diags = check_js(expando_pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");
}

#[test]
fn d3_6_recursive_function_provisional_return() {
    let pos = r#"
/**
 * @param {number[]} bytes
 * @param {number} [offset]
 * @param {number} [end]
 * @param {number} [depth]
 */
export function decodeTlv(bytes, offset = 0, end = bytes.length, depth = 0) {
    let pos = offset;
    const tag = bytes[pos];
    if (tag === 8) {
        const child = decodeTlv(bytes, pos + 1, end, depth + 1);
        pos += child.bytesRead;
        return { entry: child.entry, bytesRead: pos - offset };
    }
    return { entry: tag, bytesRead: pos - offset };
}
const res = decodeTlv([1, 2, 3]);
res.bytesRead + 1;
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");

    let neg = r#"
export function decodeTlv(bytes, offset = 0) {
    if (offset > 0) {
        const child = decodeTlv(bytes, offset - 1);
        return { entry: child.missingField, bytesRead: 1 };
    }
    return { entry: 0, bytesRead: 0 };
}
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound for typo on recursive return shape, got: {diags:?}"
    );
}

#[test]
fn d3_7_closed_es6_class_instance_strict() {
    let neg = r#"
class Span {
    constructor(start, end) {
        this.start = start;
        this.end = end;
    }
}
const s = new Span(0, 5);
s.strt;
"#;
    let diags = check_js_strict(neg);
    assert!(
        has_code(&diags, TypeDiagCode::PropertyNotFound),
        "expected PropertyNotFound for typo on strict ES6 class instance, got: {diags:?}"
    );

    let pos = r#"
class Span {
    constructor(start, end) {
        this.start = start;
        this.end = end;
    }
}
const s = new Span(0, 5);
s.start + s.end;
"#;
    let diags = check_js_strict(pos);
    assert!(diags.is_empty(), "expected 0 diagnostics, got: {diags:?}");
}
