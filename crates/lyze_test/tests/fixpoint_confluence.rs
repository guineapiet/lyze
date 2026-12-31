use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options, host_context_for_file, module_summary};
use lyze_db::{Durability, FileKind, RootDatabase};

fn strict_check(src: &str) -> Vec<lyze_check::Diagnostic> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        "/test.js",
        FileKind::Js,
        Arc::<str>::from(src),
        Durability::LOW,
    );
    check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    )
}

#[test]
fn while_loop_array_pop_heap_backedge_catches_nullable_access() {
    let src = r#"
/** @param {number} n */
export function f(n) {
  const a = [{ x: 42 }];
  while (n > 0) {
    a.pop().x;
    n -= 1;
  }
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on a.pop().x inside while loop, got: {diags:?}"
    );
}

#[test]
fn while_loop_this_cell_path_narrowing_backedge_catches_nullable_access() {
    let src = r#"
export class C {
  constructor() {
    /** @type {{ n: number } | null} */
    this.cell = { n: 1 };
  }
  /** @param {number} k */
  m(k) {
    if (this.cell !== null) {
      while (k > 0) {
        this.cell.n.toFixed();
        this.cell = null;
        k -= 1;
      }
    }
  }
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on this.cell.n inside while loop, got: {diags:?}"
    );
}

#[test]
fn while_loop_four_hop_shift_converges_to_nullable() {
    let src = r#"
/** @param {boolean} cond */
export function shift(cond) {
  let a = { x: 1 };
  let b = { x: 1 };
  let c = { x: 1 };
  /** @type {{ x: number } | null} */
  let d = null;
  while (cond) {
    a.x;
    a = b;
    b = c;
    c = d;
  }
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access after 4-hop shift inside while loop, got: {diags:?}"
    );
}

#[test]
fn do_while_loop_backedge_catches_second_iteration_null() {
    let src = r#"
/** @param {boolean} cond */
export function loopDo(cond) {
  /** @type {{ x: number } | null} */
  let a = { x: 1 };
  /** @type {{ x: number } | null} */
  let b = { x: 1 };
  do {
    b.x;
    b = a;
    a = null;
  } while (cond);
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on b.x in do..while second iteration, got: {diags:?}"
    );
}

#[test]
fn pre_init_closure_capture_does_not_retroactively_promote() {
    let src = r#"
/** @param {() => number} fn */
function invokeImmediately(fn) {
  return fn();
}
let topBox;
export const crashed = invokeImmediately(() => topBox.val);
topBox = { val: 99 };
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on pre-init captured topBox.val, got: {diags:?}"
    );
}

#[test]
fn class_split_init_early_return_preserves_nullability() {
    let src = r#"
export class Service {
  constructor() {
    /** @type {{ port: number } | null} */
    this.cfg = null;
  }
  /** @param {boolean} ready */
  init(ready) {
    if (!ready) return;
    this.cfg = { port: 8080 };
  }
  start() {
    this.init(false);
    return this.cfg.port;
  }
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access on this.cfg.port after conditional init(), got: {diags:?}"
    );
}

#[test]
fn cyclic_modules_converge_identically_regardless_of_query_order() {
    let a_src = r#"
import { bVal } from './b.js';
export const aBase = 1;
export function aVal() { return bVal() + aBase; }
"#;
    let b_src = r#"
import { aVal } from './a.js';
export const bBase = 2;
export function bVal() { return aVal() + bBase; }
"#;

    let setup = || {
        let mut db = RootDatabase::new();
        let a = db.set_file(
            "/ws/a.js",
            FileKind::Js,
            Arc::<str>::from(a_src),
            Durability::LOW,
        );
        let b = db.set_file(
            "/ws/b.js",
            FileKind::Js,
            Arc::<str>::from(b_src),
            Durability::LOW,
        );
        (db, a, b)
    };

    let (db_ab, a1, b1) = setup();
    let ctx_a1 = host_context_for_file(&db_ab, a1);
    let ctx_b1 = host_context_for_file(&db_ab, b1);
    let sa1 = module_summary(&db_ab, a1, ctx_a1).clone();
    let sb1 = module_summary(&db_ab, b1, ctx_b1).clone();
    let da1 = check_file_with_options(&db_ab, a1, CheckOptions::default());
    let db1 = check_file_with_options(&db_ab, b1, CheckOptions::default());

    let (db_ba, a2, b2) = setup();
    let ctx_b2 = host_context_for_file(&db_ba, b2);
    let ctx_a2 = host_context_for_file(&db_ba, a2);
    let sb2 = module_summary(&db_ba, b2, ctx_b2).clone();
    let sa2 = module_summary(&db_ba, a2, ctx_a2).clone();
    let db2 = check_file_with_options(&db_ba, b2, CheckOptions::default());
    let da2 = check_file_with_options(&db_ba, a2, CheckOptions::default());

    assert_eq!(sa1, sa2, "a.js ModuleSummary must be order-independent");
    assert_eq!(sb1, sb2, "b.js ModuleSummary must be order-independent");
    assert_eq!(da1, da2, "a.js diagnostics must be order-independent");
    assert_eq!(db1, db2, "b.js diagnostics must be order-independent");

    let (db_par, ap, bp) = setup();
    let (par_a, par_b) = std::thread::scope(|s| {
        let snap_a = db_par.snapshot();
        let snap_b = db_par.snapshot();
        let ta = s.spawn(move || check_file_with_options(&snap_a, ap, CheckOptions::default()));
        let tb = s.spawn(move || check_file_with_options(&snap_b, bp, CheckOptions::default()));
        (ta.join().unwrap(), tb.join().unwrap())
    });
    assert_eq!(par_a, da1);
    assert_eq!(par_b, db1);
}

#[test]
fn triple_nested_while_two_hop_shift_widens_soundly() {
    let src = r#"
/**
 * @param {boolean} c1
 * @param {boolean} c2
 * @param {boolean} c3
 */
export function nested(c1, c2, c3) {
  /** @type {{ x: number } | null} */
  let a = { x: 1 };
  /** @type {{ x: number } | null} */
  let b = { x: 1 };
  while (c1) {
    while (c2) {
      while (c3) {
        a.x;
        a = b;
        b = null;
      }
    }
  }
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access in triple-nested while 2-hop shift, got: {diags:?}"
    );
}

#[test]
fn top_level_while_seven_hop_shift_widens_soundly() {
    let src = r#"
/** @param {boolean} cond */
export function shift7(cond) {
  let a = { x: 1 };
  let b = { x: 1 };
  let c = { x: 1 };
  let d = { x: 1 };
  let e = { x: 1 };
  let f = { x: 1 };
  let g = { x: 1 };
  /** @type {{ x: number } | null} */
  let h = null;
  while (cond) {
    a.x;
    a = b;
    b = c;
    c = d;
    d = e;
    e = f;
    f = g;
    g = h;
  }
}
"#;
    let diags = strict_check(src);
    assert!(
        diags.iter().any(|d| d.code == "nullable-access"),
        "expected nullable-access after 7-hop shift inside while loop, got: {diags:?}"
    );
}

#[test]
fn asymmetric_cyclic_modules_converge_to_string_or_number_not_dynamic() {
    let a_src = r#"
import { f } from './b.js';
export const x = 'hello';
/** @param {boolean} c */
export function g(c) { return c ? x : f(false); }
"#;
    let b_src = r#"
import { g } from './a.js';
export const y = 42;
/** @param {boolean} c */
export function f(c) { return c ? y : g(false); }
"#;

    let setup = || {
        let mut db = RootDatabase::new();
        let a = db.set_file(
            "/asym/a.js",
            FileKind::Js,
            Arc::<str>::from(a_src),
            Durability::LOW,
        );
        let b = db.set_file(
            "/asym/b.js",
            FileKind::Js,
            Arc::<str>::from(b_src),
            Durability::LOW,
        );
        (db, a, b)
    };

    let (db_ab, a1, b1) = setup();
    let ctx_a1 = host_context_for_file(&db_ab, a1);
    let ctx_b1 = host_context_for_file(&db_ab, b1);
    let sa1 = module_summary(&db_ab, a1, ctx_a1).clone();
    let sb1 = module_summary(&db_ab, b1, ctx_b1).clone();

    let (db_ba, a2, b2) = setup();
    let ctx_b2 = host_context_for_file(&db_ba, b2);
    let ctx_a2 = host_context_for_file(&db_ba, a2);
    let sb2 = module_summary(&db_ba, b2, ctx_b2).clone();
    let sa2 = module_summary(&db_ba, a2, ctx_a2).clone();

    assert_eq!(sa1, sa2, "a.js summary must be order-independent");
    assert_eq!(sb1, sb2, "b.js summary must be order-independent");

    let check_ret_is_str_or_num = |summary: &lyze_check::ModuleSummary, fn_name: &str| {
        let (_, exp) = summary
            .exports
            .iter()
            .find(|(n, _)| n.as_ref() == fn_name)
            .unwrap_or_else(|| panic!("missing export {fn_name}"));
        let lyze_types::ExportedTy::Callable(c) = exp.as_ref() else {
            panic!("{fn_name} should be Callable, got: {exp:?}");
        };
        let ret = c.call_sigs[0].ret.as_ref();
        assert!(
            !matches!(
                ret,
                lyze_types::ExportedTy::Dynamic(_) | lyze_types::ExportedTy::Any
            ),
            "{fn_name} return type collapsed to Dynamic/Any: {ret:?}"
        );
    };
    check_ret_is_str_or_num(&sa1, "g");
    check_ret_is_str_or_num(&sb1, "f");
}
