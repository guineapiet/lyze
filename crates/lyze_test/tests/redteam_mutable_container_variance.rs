use std::path::PathBuf;

use lyze_check::{CheckOptions, Diagnostic, Severity, check_file_with_options_and_stats};
use lyze_db::{Durability, FileKind, RootDatabase};

fn check_single(
    path: &str,
    kind: FileKind,
    src: &str,
    opts: CheckOptions,
) -> (Vec<Diagnostic>, lyze_types::EpistemicStats) {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    check_file_with_options_and_stats(&db, file, opts)
}

fn check_project(
    files: &[(&str, FileKind, &str)],
    entry: &str,
    opts: CheckOptions,
) -> (Vec<Diagnostic>, lyze_types::EpistemicStats) {
    let mut db = RootDatabase::default();
    let mut entry_file = None;
    for &(path, kind, src) in files {
        let sf = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
        if path == entry {
            entry_file = Some(sf);
        }
    }
    let sf = entry_file.expect("entry file must be present");
    check_file_with_options_and_stats(&db, sf, opts)
}

fn errors(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn redteam_rest_param_fn_subtyping() {
    let (bad, _) = check_single(
        "/rt/rest_bad.js",
        FileKind::Js,
        "/** @param {...number} xs @returns {number} */\nfunction sum(...xs) { return xs.length; }\n/** @type {(a: number, b: string) => number} */\nexport const f = sum;\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&bad).is_empty(),
        "expected mismatch on rest number vs string"
    );

    let (ok, stats) = check_single(
        "/rt/rest_ok.js",
        FileKind::Js,
        "/** @param {...number} xs @returns {number} */\nfunction sum(...xs) { return xs.length; }\n/** @type {(a: number, b: number) => number} */\nexport const f = sum;\n",
        CheckOptions::default(),
    );
    assert!(errors(&ok).is_empty(), "unexpected errors: {ok:?}");
    assert_eq!(stats.any, 0);

    let (contra_ok, _) = check_single(
        "/rt/rest_contra.js",
        FileKind::Js,
        "/** @param {...(number | string)} xs @returns {number} */\nfunction count(...xs) { return xs.length; }\n/** @type {(a: number, b: number) => number} */\nexport const f = count;\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&contra_ok).is_empty(),
        "contravariant rest supertype should be valid: {contra_ok:?}"
    );

    let (fe_bad, _) = check_single(
        "/rt/foreach_push.js",
        FileKind::Js,
        "/** @type {number[]} */\nconst nums = [1, 2];\n[\"a\", \"b\"].forEach((s) => nums.push(s));\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&fe_bad).is_empty(),
        "expected error pushing string into number[]"
    );
}

#[test]
fn redteam_typed_frozen_readonly_and_spread_invariance() {
    let mut_fn = "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push(\"x\"); }\n";
    let bad_cases = [
        (
            "braced",
            "/** @type {number[]} */\nconst nums = [1, 2];\nmutateArray(nums);\n",
        ),
        (
            "braceless",
            "/** @type number[] */\nconst nums = [1, 2];\nmutateArray(nums);\n",
        ),
        (
            "param",
            "/** @param {number[]} nums */\nexport function f(nums) { mutateArray(nums); }\n",
        ),
        (
            "returns_tuple",
            "/** @returns {number[]} */\nfunction getNums() { return [1, 2]; }\nmutateArray(getNums());\n",
        ),
        (
            "class_field",
            "class C {\n  /** @type {number[]} */\n  nums = [1, 2];\n  m() { mutateArray(this.nums); }\n}\nexport { C };\n",
        ),
        (
            "obj_prop",
            "/** @type {{ nums: number[] }} */\nconst obj = { nums: [1, 2] };\nmutateArray(obj.nums);\n",
        ),
        (
            "frozen",
            "const nums = Object.freeze([1, 2, 3]);\nmutateArray(nums);\n",
        ),
        (
            "readonly",
            "/** @type {ReadonlyArray<number>} */\nconst ro = [1, 2, 3];\nmutateArray(ro);\n",
        ),
    ];
    for (name, body) in bad_cases {
        let (diags, _) = check_single(
            &format!("/rt/inv_{name}.js"),
            FileKind::Js,
            &format!("{mut_fn}{body}"),
            CheckOptions::default(),
        );
        assert!(!errors(&diags).is_empty(), "expected error for {name}");
    }

    let (ro_pop, _) = check_single(
        "/rt/ro_pop.js",
        FileKind::Js,
        "function dropLast(items) { return items.pop(); }\n/** @type {ReadonlyArray<number>} */\nconst ro = [1, 2, 3];\ndropLast(ro);\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&ro_pop).is_empty(),
        "expected error on ReadonlyArray pop"
    );

    let (spread_bad, _) = check_single(
        "/rt/spread_bad.js",
        FileKind::Js,
        "function f(items, strs) { items.push(...strs); }\n/** @type {number[]} */\nconst nums = [1, 2, 3];\n/** @type {string[]} */\nconst strs = [\"a\"];\nf(nums, strs);\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&spread_bad).is_empty(),
        "expected error on push(...strs) into number[]"
    );

    let (del_ok, del_stats) = check_single(
        "/rt/del_ok.js",
        FileKind::Js,
        "function del(items) { return items.splice(0, 1); }\n/** @type {number[]} */\nconst nums = [1, 2, 3];\ndel(nums);\n",
        CheckOptions::default(),
    );
    assert!(
        errors(&del_ok).is_empty(),
        "delete-only splice should pass: {del_ok:?}"
    );
    assert_eq!(del_stats.any, 0);

    let (cmeth_bad, _) = check_single(
        "/rt/cmeth_bad.js",
        FileKind::Js,
        "class Mutator {\n  /** @param {(number | string)[]} a */\n  run(a) { a.push(\"x\"); }\n}\n/** @type {number[]} */\nconst nums = [1, 2];\nnew Mutator().run(nums);\n",
        CheckOptions::default(),
    );
    assert!(
        !errors(&cmeth_bad).is_empty(),
        "expected error on class method mutator"
    );
}

#[test]
fn redteam_local_array_widening_and_alias_escape_hygiene() {
    let mut_fn = "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push(\"x\"); }\n";

    let (branch_bad, _) = check_single(
        "/rt/branch_widen.js",
        FileKind::Js,
        &format!(
            "{mut_fn}const numbers = [1, 2, 3];\nif (Math.random() > 0.5) {{ mutateArray(numbers); }}\n/** @type {{number}} */\nexport const n = numbers[0];\n"
        ),
        CheckOptions::default(),
    );
    assert!(
        !errors(&branch_bad).is_empty(),
        "expected error after conditional widening"
    );

    let (nested_bad, _) = check_single(
        "/rt/nested_esc.js",
        FileKind::Js,
        &format!(
            "{mut_fn}const a = [1, 2];\n/** @type {{number[][]}} */\nconst nested = [a];\nmutateArray(a);\nexport {{ nested }};\n"
        ),
        CheckOptions::default(),
    );
    assert!(
        !errors(&nested_bad).is_empty(),
        "expected error on nested array literal escape"
    );

    let (alias_bad, _) = check_single(
        "/rt/alias_esc.js",
        FileKind::Js,
        &format!(
            "{mut_fn}const a = [1, 2];\nconst b = a;\nmutateArray(a);\n/** @type {{number}} */\nexport const x = b[0];\n"
        ),
        CheckOptions::default(),
    );
    assert!(
        !errors(&alias_bad).is_empty(),
        "expected error on unannotated alias escape"
    );

    let (ret_bad, _) = check_single(
        "/rt/ret_esc.js",
        FileKind::Js,
        &format!(
            "{mut_fn}/** @returns {{number[]}} */\nexport function f() {{\n  const a = [1, 2];\n  mutateArray(a);\n  return a;\n}}\n"
        ),
        CheckOptions::default(),
    );
    assert!(
        !errors(&ret_bad).is_empty(),
        "expected error returning widened array as number[]"
    );

    let (strict_bad, _) = check_single(
        "/rt/strict_widen.js",
        FileKind::Js,
        &format!(
            "{mut_fn}const numbers = [1, 2, 3];\nmutateArray(numbers);\nexport const s = numbers[0].toFixed(2);\n"
        ),
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        !errors(&strict_bad).is_empty(),
        "expected strict error on widened numbers[0].toFixed"
    );
}

#[test]
fn redteam_cross_module_html_cjs_esm_and_template_interactions() {
    let util_cjs = "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push(\"x\"); }\nmodule.exports = { mutateArray };\n";
    let bridge_mjs = "import { mutateArray } from \"./util.cjs\";\nexport { mutateArray };\n";
    let bad_html = r#"<!DOCTYPE html>
<html><head><script type="importmap">{"imports":{"mut":"./bridge.mjs"}}</script></head>
<body><script type="module">
import { mutateArray } from "mut";
/** @type number[] */
const nums = [1, 2];
mutateArray(nums);
</script></body></html>"#;
    let ok_html = r#"<!DOCTYPE html>
<html><head><script type="importmap">{"imports":{"mut":"./bridge.mjs"}}</script></head>
<body><script type="module">
import { mutateArray } from "mut";
const nums = [1, 2];
mutateArray(nums);
console.log(nums.length);
</script></body></html>"#;

    let (bad_diags, _) = check_project(
        &[
            ("/rt/m/util.cjs", FileKind::Js, util_cjs),
            ("/rt/m/bridge.mjs", FileKind::Js, bridge_mjs),
            ("/rt/m/bad.html", FileKind::Html, bad_html),
        ],
        "/rt/m/bad.html",
        CheckOptions::default(),
    );
    assert!(
        !errors(&bad_diags).is_empty(),
        "expected cross-module HTML invariance error"
    );

    let (ok_diags, ok_stats) = check_project(
        &[
            ("/rt/m/util.cjs", FileKind::Js, util_cjs),
            ("/rt/m/bridge.mjs", FileKind::Js, bridge_mjs),
            ("/rt/m/ok.html", FileKind::Html, ok_html),
        ],
        "/rt/m/ok.html",
        CheckOptions::default(),
    );
    assert!(
        errors(&ok_diags).is_empty(),
        "unexpected ok_html errors: {ok_diags:?}"
    );
    assert_eq!(ok_stats.any, 0);

    let (sk_bad, _) = check_single(
        "/rt/sk_mut.js",
        FileKind::Js,
        "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push(\"x\"); }\n/** @template T @param {T[]} xs */\nexport function f(xs) { mutateArray(xs); }\n",
        CheckOptions::default(),
    );
    assert!(!errors(&sk_bad).is_empty(), "expected rigid template error");
}
