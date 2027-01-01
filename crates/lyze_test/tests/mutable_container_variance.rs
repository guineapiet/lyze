use std::path::PathBuf;

use lyze_check::{
    CheckOptions, Diagnostic, Severity, check_file_with_options_and_stats, explain_file,
};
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

fn explain_type_at(path: &str, kind: FileKind, src: &str, line: u32, col: u32) -> String {
    let mut db = RootDatabase::default();
    let file = db.set_file(PathBuf::from(path), kind, src, Durability::LOW);
    let report = explain_file(&db, file, Some((line, col)), CheckOptions::default());
    report.point.map(|p| p.flow_type).unwrap_or_default()
}

fn errors_of(diags: &[Diagnostic]) -> Vec<&Diagnostic> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect()
}

#[test]
fn part1_post_call_flow_types_and_zero_any() {
    let src_ann = "\
/** @param {(number | string)[]} items */
function mutateArray(items) { items.push('not a number'); }
const numbers = [1, 2, 3];
mutateArray(numbers);
void numbers;
";
    let (da, sa) = check_single(
        "/mv1_ann.mjs",
        FileKind::Js,
        src_ann,
        CheckOptions::default(),
    );
    assert!(errors_of(&da).is_empty(), "got: {da:?}");
    assert_eq!(sa.any, 0);
    assert_eq!(
        explain_type_at("/mv1_ann.mjs", FileKind::Js, src_ann, 5, 6),
        "(number | string)[]"
    );

    let src_unann = "\
function mutateArray(items) { items.push('not a number'); }
const numbers = [1, 2, 3];
mutateArray(numbers);
void numbers;
";
    let (du, su) = check_single(
        "/mv1_unann.mjs",
        FileKind::Js,
        src_unann,
        CheckOptions::default(),
    );
    assert!(errors_of(&du).is_empty(), "got: {du:?}");
    assert_eq!(su.any, 0);
    assert_eq!(
        explain_type_at("/mv1_unann.mjs", FileKind::Js, src_unann, 4, 6),
        "(number | string)[]"
    );

    let src_trans = "\
/** @param {(number | string)[]} items */
function inner(items) { items.push('x'); }
function outer(items) { inner(items); }
const numbers = [1, 2, 3];
outer(numbers);
void numbers;
";
    let (dt, st) = check_single(
        "/mv1_trans.mjs",
        FileKind::Js,
        src_trans,
        CheckOptions::default(),
    );
    assert!(errors_of(&dt).is_empty(), "got: {dt:?}");
    assert_eq!(st.any, 0);
    assert_eq!(
        explain_type_at("/mv1_trans.mjs", FileKind::Js, src_trans, 6, 6),
        "(number | string)[]"
    );

    let src_ro = "\
/** @param {(number | string)[]} items */
function printAll(items) { for (const x of items) { void x; } }
function dropLast(items) { items.pop(); items.reverse(); }
const numbers = [1, 2, 3];
printAll(numbers);
dropLast(numbers);
void numbers;
";
    let (dr, sr) = check_single("/mv1_ro.mjs", FileKind::Js, src_ro, CheckOptions::default());
    assert!(errors_of(&dr).is_empty(), "got: {dr:?}");
    assert_eq!(sr.any, 0);
    assert_eq!(
        explain_type_at("/mv1_ro.mjs", FileKind::Js, src_ro, 7, 6),
        "number[]"
    );
}

#[test]
fn part2_valid_end_to_end_consumption() {
    let src = "\
/** @param {(number | string)[]} items */
function mutateArray(items) { items.push('not a number'); }
/** @param {(number | string)[]} items */
function pushZero(items) { items.push(0); }
/** @param {(number | string)[]} items */
function printAll(items) { for (const x of items) { void x; } }
function dropLast(items) { items.pop(); items.reverse(); }

const local = [1, 2, 3];
mutateArray(local);
export const mapped = local.map((x) => String(x));

/** @type {number[]} */
const typed = [1, 2, 3];
printAll(typed);
dropLast(typed);
pushZero(typed);
export const formatted = typed[0].toFixed(2);

mutateArray([1, 2, 3]);
";
    let (diags, stats) = check_single("/mv2.mjs", FileKind::Js, src, CheckOptions::default());
    assert!(errors_of(&diags).is_empty(), "got: {diags:?}");
    assert_eq!(stats.any, 0);
}

#[test]
fn part3_negative_fault_injection_probes() {
    for (label, src, expected_code) in [
        (
            "annotated push str into number[]",
            "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push('not a number'); }\n/** @type {number[]} */\nconst numbers = [1, 2, 3];\nmutateArray(numbers);\n",
            "type-mismatch",
        ),
        (
            "unannotated push str into number[]",
            "function mutateUnann(items) { items.push('not a number'); }\n/** @type {number[]} */\nconst numbers = [1, 2, 3];\nmutateUnann(numbers);\n",
            "type-mismatch",
        ),
        (
            "transitive 2-hop push str into number[]",
            "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push('not a number'); }\nfunction outer(items) { mutateArray(items); }\n/** @type {number[]} */\nconst numbers = [1, 2, 3];\nouter(numbers);\n",
            "type-mismatch",
        ),
        (
            "index assign str into number[]",
            "/** @param {(number | string)[]} items */\nfunction setFirst(items) { items[0] = 'str'; }\n/** @type {number[]} */\nconst numbers = [1, 2, 3];\nsetFirst(numbers);\n",
            "type-mismatch",
        ),
        (
            "splice insert str into number[]",
            "/** @param {(number | string)[]} items */\nfunction spliceStr(items) { items.splice(0, 1, 'str'); }\n/** @type {number[]} */\nconst numbers = [1, 2, 3];\nspliceStr(numbers);\n",
            "type-mismatch",
        ),
        (
            "fill str into number[]",
            "/** @param {(number | string)[]} items */\nfunction fillStr(items) { items.fill('str'); }\n/** @type {number[]} */\nconst numbers = [1, 2, 3];\nfillStr(numbers);\n",
            "type-mismatch",
        ),
        (
            "post-widening assign to number fails in default mode",
            "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push('not a number'); }\nconst numbers = [1, 2, 3];\nmutateArray(numbers);\n/** @type {number} */\nconst n = numbers[0];\nvoid n;\n",
            "type-mismatch",
        ),
        (
            "aliased unannotated literal",
            "/** @param {(number | string)[]} items */\nfunction mutateArray(items) { items.push('not a number'); }\nconst numbers = [1, 2, 3];\n/** @type {number[]} */\nconst alias = numbers;\nvoid alias;\nmutateArray(numbers);\n",
            "type-mismatch",
        ),
        (
            "Set<number> mutated with string",
            "/** @param {Set<number | string>} s */\nfunction addStr(s) { s.add('x'); }\n/** @type {Set<number>} */\nconst nums = new Set([1, 2]);\naddStr(nums);\n",
            "type-mismatch",
        ),
        (
            "Map<string, number> mutated with string value",
            "/** @param {Map<string, number | string>} m */\nfunction setStr(m) { m.set('a', 'x'); }\n/** @type {Map<string, number>} */\nconst map = new Map([['a', 1]]);\nsetStr(map);\n",
            "type-mismatch",
        ),
    ] {
        let (diags, _) = check_single("/mv3_bad.mjs", FileKind::Js, src, CheckOptions::default());
        assert!(
            diags.iter().any(|d| d.code == expected_code),
            "{label} must fail with `{expected_code}`, got: {diags:?}"
        );
    }
}

#[test]
fn part4_cross_module_html_importmap_template_and_strict_tiers() {
    let lib_src = "\
/** @param {(number | string)[]} items */
export function mutateArray(items) { items.push('x'); }
";
    let html_bad = "\
<!doctype html>
<html>
<head>
<script type=\"importmap\">
{ \"imports\": { \"mut\": \"./mut.mjs\" } }
</script>
</head>
<body>
<script type=\"module\">
import { mutateArray } from 'mut';
/** @type {number[]} */
const numbers = [1, 2, 3];
mutateArray(numbers);
</script>
</body>
</html>
";
    let (hbd, _) = check_project(
        &[
            ("/mut.mjs", FileKind::Js, lib_src),
            ("/bad.html", FileKind::Html, html_bad),
        ],
        "/bad.html",
        CheckOptions::default(),
    );
    assert!(
        hbd.iter().any(|d| d.code == "type-mismatch"),
        "HTML module mutateArray(number[]) must fail with type-mismatch, got: {hbd:?}"
    );

    let html_ok = "\
<!doctype html>
<html>
<head>
<script type=\"importmap\">
{ \"imports\": { \"mut\": \"./mut.mjs\" } }
</script>
</head>
<body>
<script type=\"module\">
import { mutateArray } from 'mut';
const numbers = [1, 2, 3];
mutateArray(numbers);
void numbers.map((x) => String(x));
</script>
</body>
</html>
";
    let (hod, hos) = check_project(
        &[
            ("/mut.mjs", FileKind::Js, lib_src),
            ("/ok.html", FileKind::Html, html_ok),
        ],
        "/ok.html",
        CheckOptions::default(),
    );
    assert!(errors_of(&hod).is_empty(), "got: {hod:?}");
    assert_eq!(hos.any, 0);

    let esm_bad = "\
import { mutateArray } from './mut.mjs';
/** @type {number[]} */
const numbers = [1, 2, 3];
mutateArray(numbers);
";
    for opts in [
        CheckOptions::default(),
        CheckOptions {
            strict_null: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
        CheckOptions {
            certified: true,
            verify_invariants: true,
            ..CheckOptions::default()
        },
    ] {
        let (d, _) = check_project(
            &[
                ("/mut.mjs", FileKind::Js, lib_src),
                ("/bad.mjs", FileKind::Js, esm_bad),
            ],
            "/bad.mjs",
            opts,
        );
        assert!(
            d.iter().any(|x| x.code == "type-mismatch"),
            "cross-module mutateArray(number[]) must fail under tier {opts:?}, got: {d:?}"
        );
    }

    let cert_unann = "\
/** @param {(number | string)[]} items */
function mutateArray(items) { items.push('x'); }
const numbers = [1, 2, 3];
mutateArray(numbers);
";
    let (cd, _) = check_single(
        "/mv4_cert.mjs",
        FileKind::Js,
        cert_unann,
        CheckOptions {
            certified: true,
            verify_invariants: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        cd.iter().any(|x| x.code == "type-mismatch"),
        "--certified must enforce strict invariance even on unannotated array literals, got: {cd:?}"
    );

    let strict_to_fixed = "\
/** @param {(number | string)[]} items */
function mutateArray(items) { items.push('not a number'); }
const numbers = [1, 2, 3];
mutateArray(numbers);
void numbers[0].toFixed(2);
";
    let (sd, _) = check_single(
        "/mv4_strict_fixed.mjs",
        FileKind::Js,
        strict_to_fixed,
        CheckOptions {
            strict: true,
            ..CheckOptions::default()
        },
    );
    assert!(
        sd.iter().any(|x| x.code == "property-not-found"),
        "--strict must report property-not-found on widened (number | string)[][0].toFixed(2), got: {sd:?}"
    );
}

#[test]
fn part5_braceless_jsdoc_symbolic_elem_writes_and_pre_unify_widening() {
    let braceless = "\
/** @param {(number | string)[]} items */
function mutateArray(items) { items.push('not a number'); }
/** @type number[] */
const numbers = [1, 2, 3];
mutateArray(numbers);
";
    let (bd, _) = check_single(
        "/mv5_braceless.mjs",
        FileKind::Js,
        braceless,
        CheckOptions::default(),
    );
    assert!(
        bd.iter().any(|d| d.code == "type-mismatch"),
        "braceless /** @type number[] */ must be enforced as annotated, got: {bd:?}"
    );

    let sym_ok = "\
/**
 * @param {(number | string)[]} a
 * @param {number | string} x
 */
function pushItem(a, x) { a.push(x); }
/** @type {number[]} */
const typedNums = [1, 2, 3];
pushItem(typedNums, 42);

/**
 * @param {Function} cls
 * @param {number | string} key
 * @param {Map<number | string, Function>} lib
 */
function addType(cls, key, lib) { lib.set(key, cls); }
/** @type {Map<number, Function>} */
const numMap = new Map();
addType(() => 1, 7, numMap);
";
    let (sod, sos) = check_single(
        "/mv5_sym_ok.mjs",
        FileKind::Js,
        sym_ok,
        CheckOptions::default(),
    );
    assert!(errors_of(&sod).is_empty(), "got: {sod:?}");
    assert_eq!(sos.any, 0);

    let sym_bad = "\
/**
 * @param {(number | string)[]} a
 * @param {number | string} x
 */
function pushItem(a, x) { a.push(x); }
/** @type {number[]} */
const typedNums = [1, 2, 3];
pushItem(typedNums, 'oops');
";
    let (sbd, _) = check_single(
        "/mv5_sym_bad.mjs",
        FileKind::Js,
        sym_bad,
        CheckOptions::default(),
    );
    assert!(
        sbd.iter().any(|d| d.code == "type-mismatch"),
        "pushItem(typedNums, 'oops') must fail with type-mismatch, got: {sbd:?}"
    );

    let sym_map_bad = "\
/**
 * @param {Function} cls
 * @param {number | string} key
 * @param {Map<number | string, Function>} lib
 */
function addType(cls, key, lib) { lib.set(key, cls); }
/** @type {Map<number, Function>} */
const numMap = new Map();
addType(() => 1, 'bad-key', numMap);
";
    let (smbd, _) = check_single(
        "/mv5_sym_map_bad.mjs",
        FileKind::Js,
        sym_map_bad,
        CheckOptions::default(),
    );
    assert!(
        smbd.iter().any(|d| d.code == "type-mismatch"),
        "addType(..., 'bad-key', numMap) must fail with type-mismatch, got: {smbd:?}"
    );

    let pre_unify = "\
function setFirst(arr) { arr[0] = 'x'; return arr; }
const empty = [];
export const r1 = setFirst(empty);
const nums = [1, 2];
export const r2 = setFirst(nums);
void r1; void r2;
";
    let (pud, pus) = check_single(
        "/mv5_pre_unify.mjs",
        FileKind::Js,
        pre_unify,
        CheckOptions::default(),
    );
    assert!(errors_of(&pud).is_empty(), "got: {pud:?}");
    assert_eq!(pus.any, 0);

    let obj_alias_bad = "\
/** @param {(number | string)[]} items */
function mutateArray(items) { items.push('x'); }
const numbers = [1, 2, 3];
/** @type {{ arr: number[] }} */
const holder = { arr: numbers };
void holder;
mutateArray(numbers);
";
    let (oad, _) = check_single(
        "/mv5_obj_alias_bad.mjs",
        FileKind::Js,
        obj_alias_bad,
        CheckOptions::default(),
    );
    assert!(
        oad.iter().any(|d| d.code == "type-mismatch"),
        "holder = {{ arr: numbers }} must prevent widening numbers, got: {oad:?}"
    );
}
