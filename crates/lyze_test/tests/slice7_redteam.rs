use std::path::PathBuf;

use lyze_check::{CheckOptions, Diagnostic, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_hir::TextSpan;
use lyze_ide::{
    code_actions, completions, document_symbols, find_references, goto_definition, hover,
    inlay_hints, signature_help,
};
use lyze_resolve::{ResolutionResult, ResolveMode, resolve_specifier};
use lyze_syntax::{
    count_top_level_commas, find_matching_open_paren, repair_unclosed_calls, scan_call_context,
};
use lyze_types::{PropTy, PropVisibility, TypeId, TypeStore};

fn check_single(path: &str, kind: FileKind, src: &str, opts: CheckOptions) -> Vec<Diagnostic> {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    check_file_with_options(&db, file, opts)
}

fn codes(diags: &[Diagnostic]) -> Vec<&str> {
    diags.iter().map(|d| d.code).collect()
}

fn has_code(diags: &[Diagnostic], code: &str) -> bool {
    diags.iter().any(|d| d.code == code)
}

fn strict_opts() -> CheckOptions {
    CheckOptions {
        strict: true,
        strict_null: true,
        ..CheckOptions::default()
    }
}

#[test]
fn redteam_1_instanceof_meet_preserves_subtypes_and_else_branch() {
    let src = r#"
class Base {
  /** @returns {string} */
  baseMethod() { return "b"; }
}
class Sub1 extends Base {
  /** @returns {number} */
  sub1Only() { return 1; }
}
class Sub2 extends Base {
  /** @returns {boolean} */
  sub2Only() { return true; }
}
class Other {
  /** @returns {string} */
  otherOnly() { return "o"; }
}

/** @param {Sub1 | Sub2 | Other} x */
export function f(x) {
  if (x instanceof Base) {
    const b = x.baseMethod();
    const bad = x.otherOnly();
    return b + String(bad);
  } else {
    return x.otherOnly();
  }
}

/** @param {unknown} u */
export function g(u) {
  if (u instanceof Base) {
    return u.baseMethod();
  }
  return String(u);
}
"#;
    let diags = check_single("/rt/inst.js", FileKind::Js, src, strict_opts());
    let f_diags: Vec<_> = diags
        .iter()
        .filter(|d| d.message.contains("otherOnly") || d.message.contains("baseMethod"))
        .collect();
    assert!(
        has_code(&diags, "property-not-found"),
        "expected property-not-found on x.otherOnly() inside instanceof Base branch, got: {:?}",
        codes(&diags)
    );
    assert!(
        !f_diags.iter().any(|d| d.message.contains("baseMethod")),
        "did not expect diagnostic on x.baseMethod(), got: {f_diags:?}"
    );
    assert!(
        !diags
            .iter()
            .any(|d| d.code == "nullable-access" || d.message.contains("never")),
        "else branch must preserve Other without collapsing to never, got: {diags:?}"
    );
}

#[test]
fn redteam_1_meet_cyclic_nominal_no_stack_overflow() {
    let mut store = TypeStore::new();
    let nom_a = store.new_module_nominal(1, 0, "ValueNode", None);
    let nom_b = store.new_module_nominal(1, 1, "ListValueNode", None);
    let ty_a = store.open_object(
        vec![PropTy {
            name: "next".into(),
            ty: TypeStore::UNKNOWN,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        None,
        Some(nom_a),
    );
    let ty_b = store.open_object(
        vec![PropTy {
            name: "next".into(),
            ty: ty_a,
            optional: true,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        None,
        Some(nom_b),
    );
    store.set_nominal_instance_ty(nom_a, ty_b);
    store.set_nominal_instance_ty(nom_b, ty_a);
    let m1 = store.meet(ty_a, ty_b);
    let m2 = store.meet(TypeStore::UNKNOWN, ty_a);
    let m3 = store.meet(TypeStore::ERROR, ty_a);
    assert_eq!(m1, TypeStore::NEVER);
    assert_eq!(m2, ty_a);
    assert_eq!(m3, TypeStore::ERROR);

    let mut deep: TypeId = TypeStore::NUMBER;
    for _ in 0..30 {
        deep = store.array(deep);
    }
    let m4 = store.meet(deep, deep);
    assert_eq!(m4, deep);
}

#[test]
fn redteam_1_meet_deeply_nested_objects_depth_cap() {
    let mut store = TypeStore::new();
    let mut a = store.open_object(vec![], None, None);
    let mut b = store.open_object(vec![], None, None);
    for i in 0..25 {
        let name: Box<str> = format!("p{i}").into();
        a = store.object(vec![PropTy {
            name: name.clone(),
            ty: a,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }]);
        b = store.object(vec![PropTy {
            name,
            ty: b,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }]);
    }
    let _ = store.meet(a, b);
}

#[test]
fn redteam_2_html_bare_fs_without_importmap_is_unresolved() {
    let html = r#"<!doctype html>
<html><body>
<script type="module">
import fs from 'fs';
console.log(fs);
</script>
</body></html>
"#;
    let mut db = RootDatabase::default();
    let html_file = db.set_file(
        PathBuf::from("/rt/index.html"),
        FileKind::Html,
        html,
        Durability::LOW,
    );
    let res = resolve_specifier(&db, html_file, "fs", ResolveMode::Esm, Some(html_file));
    assert_eq!(
        res,
        ResolutionResult::Unresolved,
        "bare 'fs' inside HTML module script without importmap must be Unresolved, got {res:?}"
    );
    let diags = check_file_with_options(&db, html_file, CheckOptions::default());
    assert!(
        has_code(&diags, "unresolved-import"),
        "expected unresolved-import for bare 'fs' in HTML without importmap, got: {:?}",
        codes(&diags)
    );

    let mjs_file = db.set_file(
        PathBuf::from("/rt/mod.mjs"),
        FileKind::Js,
        "import fs from 'fs';\nconsole.log(fs);\n",
        Durability::LOW,
    );
    let mjs_res = resolve_specifier(&db, mjs_file, "fs", ResolveMode::Esm, None);
    assert_eq!(
        mjs_res,
        ResolutionResult::NodeBuiltin("fs".into()),
        "bare 'fs' in .mjs must resolve to NodeBuiltin(fs), got {mjs_res:?}"
    );
}

#[test]
fn redteam_2_isomorphic_esm_rejects_cjs_globals_allows_node_globals() {
    let esm_src = r#"
export const a = __filename;
export const b = exports;
export const c = module;
export const d = require;
export const ok1 = Buffer;
export const ok2 = process;
export const ok3 = URL;
"#;
    let diags = check_single(
        "/rt/iso.mjs",
        FileKind::Js,
        esm_src,
        CheckOptions::default(),
    );
    for forbidden in ["__filename", "exports", "module", "require"] {
        assert!(
            diags
                .iter()
                .any(|d| d.code == "unresolved-reference" && d.message.contains(forbidden)),
            "expected unresolved-reference for {forbidden} in IsomorphicEsm, got: {diags:?}"
        );
    }
    for allowed in ["Buffer", "process", "URL"] {
        assert!(
            !diags
                .iter()
                .any(|d| d.code == "unresolved-reference" && d.message.contains(allowed)),
            "did not expect unresolved-reference for {allowed} in IsomorphicEsm, got: {diags:?}"
        );
    }
}

#[test]
fn redteam_3_map_has_invalidated_by_delete_clear_and_key_reassign() {
    let src = r#"
/** @param {Map<string, string>} m @param {string} k @param {string} other */
export function testDelete(m, k, other) {
  if (m.has(k)) {
    m.delete(k);
    const v = m.get(k);
    return v.toUpperCase();
  }
  return other;
}

/** @param {Map<string, string>} m @param {string} k */
export function testClear(m, k) {
  if (m.has(k)) {
    m.clear();
    const v = m.get(k);
    return v.toUpperCase();
  }
  return "";
}

/** @param {Map<string, string>} m @param {string} k @param {string} other */
export function testKeyReassign(m, k, other) {
  if (m.has(k)) {
    k = other;
    const v = m.get(k);
    return v.toUpperCase();
  }
  return "";
}
"#;
    let diags = check_single("/rt/map_inv.js", FileKind::Js, src, strict_opts());
    let nullable_count = diags.iter().filter(|d| d.code == "nullable-access").count();
    assert_eq!(
        nullable_count, 3,
        "expected 3 nullable-access errors (delete, clear, key reassign), got {nullable_count}: {diags:?}"
    );
}

#[test]
fn redteam_3_map_has_branch_join_and_negated_early_return() {
    let src = r#"
/** @param {Map<string, string>} m @param {string} k @param {boolean} cond */
export function testJoin(m, k, cond) {
  if (cond) {
    if (!m.has(k)) {
      return "";
    }
  }
  const v = m.get(k);
  return v.toUpperCase();
}

/** @param {Map<string, string>} m @param {string} k */
export function testNegatedEarlyReturn(m, k) {
  if (!m.has(k)) {
    return null;
  }
  return m.get(k).toUpperCase();
}

/** @param {Map<string, string>} m @param {string} k */
export function testPositiveHas(m, k) {
  if (m.has(k)) {
    return m.get(k).toUpperCase();
  }
  return null;
}
"#;
    let diags = check_single("/rt/map_ctrl.js", FileKind::Js, src, strict_opts());
    let nullable: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "nullable-access")
        .collect();
    assert_eq!(
        nullable.len(),
        1,
        "expected ONLY testJoin to emit nullable-access (not negated early return or positive has), got: {diags:?}"
    );
}

#[test]
fn redteam_4_object_freeze_computed_index_write() {
    let src = r#"
const f = Object.freeze({ a: 1 });
f['b'] = 2;
f['a'] = 3;
export { f };
"#;
    let diags = check_single(
        "/rt/freeze_idx.js",
        FileKind::Js,
        src,
        CheckOptions::default(),
    );
    let freeze_diags: Vec<_> = diags
        .iter()
        .filter(|d| d.code == "readonly-assign" || d.code == "always-throws")
        .collect();
    assert_eq!(
        freeze_diags.len(),
        2,
        "expected 2 diagnostics for computed writes f['b']=2 and f['a']=3 on frozen object, got: {diags:?}"
    );
}

#[test]
fn redteam_4_fn_call_zero_args_no_underflow() {
    let src = r#"
/** @param {number} x @returns {number} */
function needOne(x) { return x + 1; }
export const bad = needOne.call();
export const ok = needOne.call(null, 42);
"#;
    let diags = check_single(
        "/rt/fn_call0.js",
        FileKind::Js,
        src,
        CheckOptions::default(),
    );
    assert!(
        has_code(&diags, "wrong-arity"),
        "expected wrong-arity for needOne.call() with 0 args, got: {:?}",
        codes(&diags)
    );
    let wrong_arity_count = diags.iter().filter(|d| d.code == "wrong-arity").count();
    assert_eq!(
        wrong_arity_count, 1,
        "expected only 1 wrong-arity (not on valid call), got: {diags:?}"
    );
}

#[test]
fn redteam_4_fn_apply_missing_or_nullish_args() {
    let src = r#"
/** @param {number} x @returns {number} */
function needOne(x) { return x + 1; }
/** @returns {number} */
function needZero() { return 1; }

export const bad1 = needOne.apply(null);
export const bad2 = needOne.apply(null, []);
export const bad3 = needOne.apply(null, null);
export const bad4 = needOne.apply(null, undefined);
export const ok1 = needZero.apply(null);
export const ok2 = needZero.apply(null, null);
export const ok3 = needOne.apply(null, [1]);
"#;
    let diags = check_single(
        "/rt/fn_apply.js",
        FileKind::Js,
        src,
        CheckOptions::default(),
    );
    let wrong_arity_count = diags.iter().filter(|d| d.code == "wrong-arity").count();
    assert_eq!(
        wrong_arity_count, 4,
        "expected 4 wrong-arity errors (bad1..bad4), got {wrong_arity_count}: {diags:?}"
    );
}

#[test]
fn redteam_5_ide_scan_utf8_emoji_unclosed_regex_and_templates() {
    let cases = [
        r#"const r = /🚀"test/g; this.method(a, b"#,
        r#"/unclosed"#,
        r#"const r = /unclosed\"#,
        r#"function f() { return /"foo/.test(x); } bar(1, "#,
        r#"const d = (a + b) / c; baz(1, 2"#,
        "const s = `${a.replace(/\"/g, \"'\")}`; this.method(x, ",
        "const s = `🚀${f(1, `🎉${g(2, 3)}`)}\n`; ok(4, ",
        "const s = 'unclosed\\",
        "const s = \"🚀🎉🔥\"; foo(bar",
    ];
    for src in cases {
        for off in 0..=src.len() {
            let _ = scan_call_context(src, off as u32);
            let _ = repair_unclosed_calls(src, off as u32);
            let _ = count_top_level_commas(src, 0, off);
            if src.as_bytes().get(off) == Some(&b')') {
                let _ = find_matching_open_paren(src, off);
            }
        }
    }
    let ctx = scan_call_context(
        "const s = `${a.replace(/\"/g, \"'\")}`; this.method(x, ",
        "const s = `${a.replace(/\"/g, \"'\")}`; this.method(x, ".len() as u32,
    )
    .expect("should find this.method call context");
    assert_eq!(ctx.callee_text, "this.method");
    assert_eq!(ctx.active_parameter, 1);

    let ctx_return_regex = scan_call_context(
        r#"function f() { return /"foo/.test(x); } bar(1, "#,
        r#"function f() { return /"foo/.test(x); } bar(1, "#.len() as u32,
    )
    .expect("should find bar call context after return regex");
    assert_eq!(ctx_return_regex.callee_text, "bar");
    assert_eq!(ctx_return_regex.active_parameter, 1);
}

#[test]
fn redteam_5_all_9_ide_functions_mid_utf8_no_panic() {
    let src = "const 🚀 = \"🎉\";\nconst r = /🚀\"test/g;\n/** @param {string} s */\nexport function greet(s) {\n  return `${s.replace(/\"/g, \"'\")}` + 🚀;\n}\nconst u = /unclosed";
    let mut db = RootDatabase::default();
    let file = db.set_file(
        PathBuf::from("/rt/utf8.js"),
        FileKind::Js,
        src,
        Durability::LOW,
    );
    let opts = CheckOptions::default();
    for off in 0..=src.len() {
        let u = off as u32;
        let _ = hover(&db, file, u);
        let _ = goto_definition(&db, file, u);
        let _ = find_references(&db, file, u);
        let _ = completions(&db, file, u);
        let _ = signature_help(&db, file, u);
        let _ = code_actions(&db, file, TextSpan::new(u, u), opts);
    }
    let _ = document_symbols(&db, file);
    let _ = inlay_hints(&db, file, None);
}

#[test]
fn redteam_5_multi_html_different_importmaps_do_not_bleed() {
    let mut db = RootDatabase::default();
    let _v1 = db.set_file(
        PathBuf::from("/rt_map/v1.js"),
        FileKind::Js,
        "/** @type {number} */\nexport const x = 42;\n",
        Durability::LOW,
    );
    let _v2 = db.set_file(
        PathBuf::from("/rt_map/v2.js"),
        FileKind::Js,
        "/** @type {string} */\nexport const x = 'hello';\n",
        Durability::LOW,
    );
    let _shared = db.set_file(
        PathBuf::from("/rt_map/shared_consumer.js"),
        FileKind::Js,
        "import { x } from 'pkg';\nexport const out = x;\n",
        Durability::LOW,
    );
    let a_html = db.set_file(
        PathBuf::from("/rt_map/a.html"),
        FileKind::Html,
        r#"<!doctype html>
<html><head>
<script type="importmap">{ "imports": { "pkg": "./v1.js" } }</script>
</head><body>
<script type="module">
import { out } from './shared_consumer.js';
export const n = out + 1;
</script>
</body></html>"#,
        Durability::LOW,
    );
    let b_html = db.set_file(
        PathBuf::from("/rt_map/b.html"),
        FileKind::Html,
        r#"<!doctype html>
<html><head>
<script type="importmap">{ "imports": { "pkg": "./v2.js" } }</script>
</head><body>
<script type="module">
import { out } from './shared_consumer.js';
export const s = out.toUpperCase();
</script>
</body></html>"#,
        Durability::LOW,
    );
    let opts = strict_opts();
    let a_diags = check_file_with_options(&db, a_html, opts);
    let b_diags = check_file_with_options(&db, b_html, opts);
    assert!(
        !has_code(&a_diags, "property-not-found") && !has_code(&a_diags, "type-mismatch"),
        "a.html should see out: number from v1.js, got: {a_diags:?}"
    );
    assert!(
        !has_code(&b_diags, "property-not-found") && !has_code(&b_diags, "type-mismatch"),
        "b.html should see out: string from v2.js (no bleed from a.html), got: {b_diags:?}"
    );
}

#[test]
fn redteam_6_has_own_property_accepts_property_key() {
    let src = r#"
/** @param {object} target @param {string | symbol | number} key */
export function hasKey(target, key) {
  return Object.prototype.hasOwnProperty.call(target, key) && Object.hasOwn(target, key);
}
"#;
    let diags = check_single("/rt/propkey.js", FileKind::Js, src, CheckOptions::default());
    assert!(
        !has_code(&diags, "type-mismatch"),
        "hasOwnProperty/Object.hasOwn must accept string | number | symbol, got: {diags:?}"
    );
}

#[test]
fn redteam_6_recursive_union_typedef_member_lookup() {
    let src = r#"
/**
 * @typedef {{ kind: 'range', start: string, end: string } | { kind: 'call', args: Expr[] }} Expr
 */
/** @param {Expr} expr */
export function inspect(expr) {
  if (expr.kind === 'call') {
    for (const arg of expr.args) {
      if (arg.kind === 'range') {
        return `${arg.start}:${arg.end}`;
      }
    }
  }
  return '';
}
"#;
    let diags = check_single(
        "/rt/rec_union.js",
        FileKind::Js,
        src,
        CheckOptions::default(),
    );
    assert!(
        !has_code(&diags, "property-not-found"),
        "recursive union typedef member lookup should unwrap alias, got: {diags:?}"
    );
}

#[test]
fn redteam_6_generic_class_export_preserves_type_predicate() {
    let mut db = RootDatabase::default();
    let _schema = db.set_file(
        PathBuf::from("/rt_gen/schema.js"),
        FileKind::Js,
        r#"
/** @template T */
export class Schema {
  /** @param {(v: unknown) => v is T} guard */
  constructor(guard) {
    this.guard = guard;
  }
  /** @param {unknown} v @returns {asserts v is T} */
  assert(v) {
    if (!this.guard(v)) throw new Error('invalid');
  }
}
/** @type {Schema<{ email: string }>} */
export const userSchema = new Schema((v) => typeof v === 'object' && v !== null && 'email' in v);
"#,
        Durability::LOW,
    );
    let consumer = db.set_file(
        PathBuf::from("/rt_gen/use.js"),
        FileKind::Js,
        r#"
import { userSchema } from './schema.js';
/** @param {unknown} raw */
export function getEmail(raw) {
  userSchema.assert(raw);
  return raw.email;
}
"#,
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, consumer, CheckOptions::default());
    assert!(
        !has_code(&diags, "property-not-found"),
        "generic class instance export should preserve substituted type predicate, got: {diags:?}"
    );
}

#[test]
fn redteam_6_dts_object_type_call_signatures_are_callable() {
    let mut db = RootDatabase::default();
    let _dts = db.set_file(
        PathBuf::from("/rt_dts/parser.d.ts"),
        FileKind::Dts,
        r#"
export interface ParserOpts {
  async?: boolean;
}
export declare class Parser {
  parse: {
    (src: string, opts: ParserOpts & { async: true }): Promise<string>;
    (src: string, opts: ParserOpts & { async: false }): string;
    (src: string, opts?: ParserOpts | null): string | Promise<string>;
  };
}
"#,
        Durability::LOW,
    );
    let consumer = db.set_file(
        PathBuf::from("/rt_dts/use.js"),
        FileKind::Js,
        r#"
import { Parser } from './parser.d.ts';
export function render(md) {
  const p = new Parser();
  return p.parse(md, { async: false });
}
"#,
        Durability::LOW,
    );
    let diags = check_file_with_options(&db, consumer, CheckOptions::default());
    assert!(
        !has_code(&diags, "not-callable"),
        "DTS object type literal with call signatures must remain callable, got: {diags:?}"
    );
}

#[test]
fn redteam_6_undef_guarded_jsdoc_param_optional_in_default_mode_only() {
    let src = r#"
/** @param {{ retries?: number }} options */
export function errorBoundary(options) {
  const opts = options || {};
  return opts.retries || 0;
}
export const ok = errorBoundary();
"#;
    let def_diags = check_single("/rt/opt.js", FileKind::Js, src, CheckOptions::default());
    assert!(
        !has_code(&def_diags, "wrong-arity"),
        "default mode should allow omitting undef-guarded @param options, got: {def_diags:?}"
    );
    let strict_diags = check_single("/rt/opt.js", FileKind::Js, src, strict_opts());
    assert!(
        has_code(&strict_diags, "wrong-arity"),
        "strict mode must still require explicit @param options, got: {strict_diags:?}"
    );
}
