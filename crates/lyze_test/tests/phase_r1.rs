use std::path::PathBuf;
use std::sync::Arc;

use lyze_check::{CheckOptions, check_file_with_options};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_js(src: &str, strict: bool) -> Vec<&'static str> {
    let mut db = RootDatabase::new();
    let file = db.set_file(
        PathBuf::from("/test/phase_r1.js"),
        FileKind::Js,
        Arc::from(src),
        Durability::LOW,
    );
    check_file_with_options(
        &db,
        file,
        CheckOptions {
            strict,
            verify_invariants: false,
            ..Default::default()
        },
    )
    .into_iter()
    .map(|d| d.code)
    .collect()
}

#[test]
fn sequence_preserves_super_before_this_order() {
    let ok = check_js(
        "class Base {}\n\
         class Sub extends Base {\n\
           constructor() {\n\
             (super(), this.a = 1);\n\
           }\n\
         }\n",
        false,
    );
    assert!(
        !ok.contains(&"super-before-this"),
        "expected no super-before-this for (super(), this.a = 1), got: {ok:?}"
    );

    let bad = check_js(
        "class Base {}\n\
         class Sub extends Base {\n\
           constructor() {\n\
             (this.a = 1, super());\n\
           }\n\
         }\n",
        false,
    );
    assert!(
        bad.contains(&"super-before-this"),
        "expected super-before-this for (this.a = 1, super()), got: {bad:?}"
    );
}

#[test]
fn call_arg_spread_unpacks_push_set_and_tuple_and_dynamic_array() {
    let push_ok = check_js(
        "/** @type {number[]} */\n\
         const arr = [1];\n\
         /** @type {Set<number>} */\n\
         const s = new Set([2, 3]);\n\
         arr.push(...s);\n",
        false,
    );
    assert!(
        !push_ok.contains(&"type-mismatch"),
        "expected arr.push(...numberSet) to be valid, got: {push_ok:?}"
    );

    let push_bad = check_js(
        "/** @type {number[]} */\n\
         const arr = [1];\n\
         /** @type {Set<string>} */\n\
         const s = new Set(['a', 'b']);\n\
         arr.push(...s);\n",
        false,
    );
    assert!(
        push_bad.contains(&"type-mismatch"),
        "expected arr.push(...stringSet) to report type-mismatch, got: {push_bad:?}"
    );

    let dyn_ok = check_js(
        "/**\n\
          * @param {number} x\n\
          * @param {number} y\n\
          */\n\
         function lineTo(x, y) { return x + y; }\n\
         /** @type {number[]} */\n\
         const point = [10, 20];\n\
         lineTo(...point);\n",
        true,
    );
    assert!(
        !dyn_ok.contains(&"wrong-arity") && !dyn_ok.contains(&"type-mismatch"),
        "expected lineTo(...number[]) to pass without wrong-arity, got: {dyn_ok:?}"
    );

    let dyn_bad = check_js(
        "/**\n\
          * @param {number} x\n\
          * @param {number} y\n\
          */\n\
         function lineTo(x, y) { return x + y; }\n\
         /** @type {string[]} */\n\
         const point = ['a', 'b'];\n\
         lineTo(...point);\n",
        true,
    );
    assert!(
        dyn_bad.contains(&"type-mismatch"),
        "expected lineTo(...string[]) to report type-mismatch, got: {dyn_bad:?}"
    );

    let tuple_ok = check_js(
        "/**\n\
          * @param {number} a\n\
          * @param {string} b\n\
          */\n\
         function pair(a, b) { return b.length + a; }\n\
         /** @param {[number, string]} p */\n\
         function callOk(p) { pair(...p); }\n\
         console.log(callOk);\n",
        true,
    );
    assert!(
        !tuple_ok.contains(&"wrong-arity") && !tuple_ok.contains(&"type-mismatch"),
        "expected pair(...[number, string]) to pass, got: {tuple_ok:?}"
    );

    let tuple_bad = check_js(
        "/**\n\
          * @param {number} a\n\
          * @param {string} b\n\
          */\n\
         function pair(a, b) { return b.length + a; }\n\
         /** @param {[string, number]} p */\n\
         function callBad(p) { pair(...p); }\n\
         console.log(callBad);\n",
        true,
    );
    assert!(
        tuple_bad.contains(&"type-mismatch"),
        "expected pair(...[string, number]) to report type-mismatch, got: {tuple_bad:?}"
    );
}

#[test]
fn object_method_constructability_and_lexical_arrow_this() {
    let fn_prop_ok = check_js(
        "const mod = { Memory: function(opts) { this.opts = opts; } };\n\
         const mem = new mod.Memory({ initial: 1 });\n\
         console.log(mem);\n",
        false,
    );
    assert!(
        !fn_prop_ok.contains(&"not-constructible"),
        "expected function expression property to be constructible, got: {fn_prop_ok:?}"
    );

    let concise_bad = check_js(
        "const obj = { m() { return 1; } };\n\
         const x = new obj.m();\n\
         console.log(x);\n",
        false,
    );
    assert!(
        concise_bad.contains(&"not-constructible"),
        "expected concise method to be not-constructible, got: {concise_bad:?}"
    );

    let arrow_this_ok = check_js(
        "class Lexer {\n\
           getToken() { return 'tok'; }\n\
           iter() {\n\
             return { next: () => this.getToken() };\n\
           }\n\
         }\n\
         console.log(new Lexer().iter().next());\n",
        false,
    );
    assert!(
        !arrow_this_ok.contains(&"unknown-property") && !arrow_this_ok.contains(&"not-callable"),
        "expected arrow in object literal to preserve lexical this, got: {arrow_this_ok:?}"
    );

    let arrow_in_ctor_ok = check_js(
        "class Base {}\n\
         class Derived extends Base {\n\
           constructor() {\n\
             const getVal = () => this.val;\n\
             super();\n\
             this.val = 42;\n\
             console.log(getVal);\n\
           }\n\
         }\n",
        false,
    );
    assert!(
        !arrow_in_ctor_ok.contains(&"super-before-this"),
        "expected non-sync arrow in derived ctor not to emit super-before-this, got: {arrow_in_ctor_ok:?}"
    );
}

#[test]
fn destructuring_pattern_tdz_clears_left_to_right() {
    let valid = check_js(
        "const total = 10;\n\
         const opts = { start: 2 };\n\
         const { start = 0, count = total - start } = opts;\n\
         const [a = 1, b = a + 1] = [10];\n\
         console.log(count, b);\n",
        false,
    );
    assert!(
        !valid.contains(&"tdz-violation"),
        "expected left-to-right pattern defaults to be valid, got: {valid:?}"
    );

    let self_ref = check_js(
        "const opts = {};\n\
         const { a = a } = opts;\n\
         console.log(a);\n",
        false,
    );
    assert!(
        self_ref.contains(&"tdz-violation"),
        "expected self-reference in pattern default to report tdz-violation, got: {self_ref:?}"
    );

    let forward_ref = check_js(
        "const opts = {};\n\
         const { a = b, b = 1 } = opts;\n\
         console.log(a, b);\n",
        false,
    );
    assert!(
        forward_ref.contains(&"tdz-violation"),
        "expected forward-reference in pattern default to report tdz-violation, got: {forward_ref:?}"
    );
}
