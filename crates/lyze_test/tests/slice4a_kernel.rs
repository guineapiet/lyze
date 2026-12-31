use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, JsUnit, RootDatabase};
use lyze_hir::unit_hir;
use lyze_types::{InferOptions, TypeDiagCode, TypeDiagnostic, infer_unit};

fn check_js(src: &str, strict: bool) -> Vec<TypeDiagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/slice4a.js"),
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
        .diagnostics
        .into_iter()
        .filter(|d| !matches!(d.code, TypeDiagCode::MayThrow))
        .collect()
}

fn check_js_codes(src: &str, strict: bool) -> Vec<TypeDiagCode> {
    check_js(src, strict).into_iter().map(|d| d.code).collect()
}

fn check_multi_js(files: &[(&str, &str)]) -> Vec<(String, String, String)> {
    let mut db = RootDatabase::new();
    let mut sources = Vec::new();
    for &(path, src) in files {
        let sf = db.set_file(
            PathBuf::from(path),
            FileKind::Js,
            Arc::from(src),
            Durability::LOW,
        );
        sources.push((path.to_string(), sf));
    }
    let opts = CheckOptions {
        strict: false,
        ..CheckOptions::default()
    };
    let mut out = Vec::new();
    for (_, sf) in sources {
        for d in check_file_with_options(&db, sf, opts) {
            if d.code != "may-throw" {
                out.push((d.code.to_string(), d.message, format!("{:?}", d.severity)));
            }
        }
    }
    out
}

#[test]
fn path_narrowing_on_discriminated_union_optional_prop() {
    let ok_src = r#"
/**
 * @typedef {{ type: 'markdown', content: string } | { type: 'code', name?: string, content: string }} Block
 * @param {Block} block
 * @returns {string}
 */
function label(block) {
    if (block.type === 'code' && block.name) {
        return block.name.toUpperCase();
    }
    return block.content;
}
"#;
    assert!(
        check_js_codes(ok_src, false).is_empty(),
        "{:?}",
        check_js(ok_src, false)
    );

    let bad_src = r#"
/**
 * @typedef {{ type: 'markdown', content: string } | { type: 'code', name?: string, content: string }} Block
 * @param {Block} block
 * @returns {string}
 */
function label(block) {
    if (block.type === 'code') {
        return block.name.toUpperCase();
    }
    return block.content;
}
"#;
    let codes = check_js_codes(bad_src, false);
    assert!(codes.contains(&TypeDiagCode::NullableAccess), "{codes:?}");
}

#[test]
fn cross_file_imported_callback_and_recursive_union_typedef() {
    let types = r#"
/**
 * @callback Predicate
 * @param {number} n
 * @returns {boolean}
 */

/**
 * @typedef {{ kind: 'Scalar', name: string }} ScalarType
 * @typedef {{ kind: 'List', ofType: SchemaType }} ListType
 * @typedef {ScalarType | ListType} SchemaType
 */

export {};
"#;
    let ok_consumer = r#"
/**
 * @param {number[]} xs
 * @param {import('./types.js').Predicate} pred
 * @returns {number[]}
 */
export function keep(xs, pred) {
    return xs.filter((x) => pred(x));
}

/**
 * @param {import('./types.js').SchemaType} t
 * @returns {string}
 */
export function typeName(t) {
    if (t.kind === 'List') {
        return typeName(t.ofType);
    }
    return t.name;
}
"#;
    let diags = check_multi_js(&[("/w/types.js", types), ("/w/ok.js", ok_consumer)]);
    let errs: Vec<_> = diags.iter().filter(|(_, _, s)| s == "Error").collect();
    assert!(errs.is_empty(), "{errs:?}");

    let bad_consumer = r#"
/**
 * @param {import('./types.js').Predicate} pred
 * @returns {boolean}
 */
export function run(pred) {
    return pred('not-a-number');
}
"#;
    let bad_diags = check_multi_js(&[("/w/types.js", types), ("/w/bad.js", bad_consumer)]);
    assert!(
        bad_diags.iter().any(|(c, _, _)| c == "type-mismatch"),
        "{bad_diags:?}"
    );
}

#[test]
fn class_ctor_this_writes_and_explicit_nullable_annotation() {
    let ok_src = r#"
class Service {
    /** @param {HTMLCanvasElement} canvas */
    constructor(canvas) {
        /** @type {WebGL2RenderingContext | null} */
        this.gl = canvas.getContext('webgl2');
        this.count = 0;
        if (this.gl) {
            this.init(this.gl);
            this.draw(this.gl);
        }
    }

    get available() {
        return this.gl !== null;
    }

    /** @param {WebGL2RenderingContext} gl */
    init(gl) {
        this.count = gl.COLOR_BUFFER_BIT;
    }

    /** @param {WebGL2RenderingContext} gl */
    draw(gl) {
        gl.clear(this.count);
    }
}
"#;
    assert!(
        check_js_codes(ok_src, false).is_empty(),
        "{:?}",
        check_js(ok_src, false)
    );
}

#[test]
fn class_extends_generic_substitution() {
    let repo_src = r#"
/** @typedef {{ id: string, status: string }} TaskRecord */
/** @template {{ id: string }} T */
export class Repo {
    constructor() {
        /** @type {Map<string, T>} */
        this.items = new Map();
    }
    /**
     * @param {string} id
     * @returns {T}
     */
    getById(id) {
        return this.items.get(id);
    }
}
/** @extends {Repo<TaskRecord>} */
export class TaskRepo extends Repo {}
"#;
    let ok_use = r#"
import { TaskRepo } from './repo.js';
/**
 * @param {TaskRepo} repo
 * @returns {string}
 */
export function readStatus(repo) {
    return repo.getById('1').status;
}
"#;
    let ok_diags = check_multi_js(&[("/w/repo.js", repo_src), ("/w/ok.js", ok_use)]);
    let ok_errs: Vec<_> = ok_diags.iter().filter(|(_, _, s)| s == "Error").collect();
    assert!(ok_errs.is_empty(), "{ok_errs:?}");

    let bad_use = r#"
import { TaskRepo } from './repo.js';
/**
 * @param {TaskRepo} repo
 * @returns {number}
 */
export function readBad(repo) {
    return repo.getById('1').status;
}
"#;
    let bad_diags = check_multi_js(&[("/w/repo.js", repo_src), ("/w/bad.js", bad_use)]);
    assert!(
        bad_diags.iter().any(|(c, _, _)| c == "type-mismatch"),
        "{bad_diags:?}"
    );
}

#[test]
fn map_get_default_vs_strict_and_filter_boolean() {
    let src = r#"
/**
 * @param {Map<string, { name: string }>} m
 * @returns {string}
 */
function read(m) {
    return m.get('a').name;
}

/**
 * @param {Array<string | null | undefined>} xs
 * @returns {string[]}
 */
function compact(xs) {
    return xs.filter(Boolean);
}
"#;
    assert!(
        check_js_codes(src, false).is_empty(),
        "{:?}",
        check_js(src, false)
    );
    assert!(check_js_codes(src, true).contains(&TypeDiagCode::NullableAccess));
}

#[test]
fn promise_then_two_arg_and_resolve_harvesting() {
    let ok_src = r#"
function delay() {
    return new Promise((resolve) => {
        resolve(42);
    });
}

/** @returns {number} */
function useOk() {
    delay().then((n) => n + 1, () => 0);
    return 1;
}
"#;
    let ok_diags = check_js_codes(ok_src, false);
    assert!(
        !ok_diags.contains(&TypeDiagCode::FloatingPromise),
        "{ok_diags:?}"
    );

    let bad_src = r#"
function delay() {
    return new Promise((resolve) => {
        resolve(42);
    });
}

/** @returns {string} */
async function useBad() {
    return await delay();
}
"#;
    assert!(check_js_codes(bad_src, false).contains(&TypeDiagCode::TypeMismatch));
}

#[test]
fn new_function_spread_and_svg_create_element_ns() {
    let src = r#"
/**
 * @param {string[]} helpers
 * @param {string[]} deps
 * @param {string} body
 */
function build(helpers, deps, body) {
    return new Function('console', ...helpers, ...deps, body);
}

/** @returns {SVGSVGElement} */
function makeSvg() {
    return document.createElementNS('http://www.w3.org/2000/svg', 'svg');
}
"#;
    assert!(
        check_js_codes(src, false).is_empty(),
        "{:?}",
        check_js(src, false)
    );
}

#[test]
fn compression_stream_structural_pair_and_shorthand_literal_union() {
    let src = r#"
/** @typedef {'EOF' | 'Name'} TokenKind */

/**
 * @param {TokenKind} kind
 * @param {string} value
 * @returns {{ kind: TokenKind, value: string }}
 */
function makeTok(kind, value) {
    const tok = { kind, value };
    return tok;
}

/** @param {{ readable: ReadableStream, writable: WritableStream }} pair */
function acceptPair(pair) {
    return pair.readable;
}

function run() {
    const cs = new CompressionStream('gzip');
    return acceptPair(cs);
}
"#;
    assert!(
        check_js_codes(src, false).is_empty(),
        "{:?}",
        check_js(src, false)
    );
}
