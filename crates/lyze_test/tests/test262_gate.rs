use std::path::PathBuf;

use lyze_syntax::{JsParseMode, parse_js_diagnostics};

#[test]
fn ecma262_early_errors_positive_and_negative() {
    let must_reject = [
        ("function f(a, a) { 'use strict'; }", JsParseMode::Script),
        ("function f(a, a) {}", JsParseMode::Module),
        ("const f = (a, a) => a;", JsParseMode::Module),
        ("function f(a = 1, a) {}", JsParseMode::Script),
        (
            "class A { constructor() { super(); } }",
            JsParseMode::Module,
        ),
        ("function f() { return super.x; }", JsParseMode::Module),
        (
            "class A { m() { return this.#missing; } }",
            JsParseMode::Module,
        ),
        ("class A { #x = 1; #x = 2; }", JsParseMode::Module),
        (
            "class A { m() { return #missing in this; } }",
            JsParseMode::Module,
        ),
        ("break;", JsParseMode::Script),
        ("continue;", JsParseMode::Script),
        ("outer: { continue outer; }", JsParseMode::Script),
        ("while (true) { break missing; }", JsParseMode::Script),
        ("'use strict'; with ({}) {}", JsParseMode::Script),
        ("'use strict'; var x = 1; delete x;", JsParseMode::Script),
        ("'use strict'; eval = 1;", JsParseMode::Script),
        ("'use strict'; arguments++;", JsParseMode::Script),
        (
            "export const x = 1; export const x = 2;",
            JsParseMode::Module,
        ),
    ];
    for (src, mode) in must_reject {
        let diags = parse_js_diagnostics(src, mode);
        assert!(
            !diags.is_empty(),
            "expected ECMA-262 early error for `{src}` ({mode:?})"
        );
    }

    let must_accept = [
        ("function f(a, a) {}", JsParseMode::Script),
        (
            "class A { #x = 1; m() { return this.#x; } }",
            JsParseMode::Module,
        ),
        (
            "class A { get #x() { return 1; } set #x(v) { void v; } }",
            JsParseMode::Module,
        ),
        (
            "class Base {} class Sub extends Base { constructor() { super(); } }",
            JsParseMode::Module,
        ),
        ("outer: while (true) { break outer; }", JsParseMode::Script),
        (
            "outer: for (let i = 0; i < 3; i++) { continue outer; }",
            JsParseMode::Script,
        ),
        ("switch (1) { case 1: break; }", JsParseMode::Script),
    ];
    for (src, mode) in must_accept {
        let diags = parse_js_diagnostics(src, mode);
        assert!(
            diags.is_empty(),
            "unexpected early error for valid JS `{src}` ({mode:?}): {diags:?}"
        );
    }
}

#[test]
fn test262_language_smoke_gate() {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.join("../../../bs/.cache/test262/test/language");
    if !root.is_dir() {
        return;
    }
    let subdirs = [
        "expressions/super",
        "statements/class",
        "statements/let",
        "statements/const",
        "statements/break",
        "statements/continue",
        "statements/with",
        "expressions/delete",
    ];
    let mut visited = 0usize;
    let mut neg_total = 0usize;
    let mut neg_caught = 0usize;
    let mut pos_total = 0usize;
    let mut pos_fp = Vec::new();
    for sd in subdirs {
        let dir = root.join(sd);
        if !dir.is_dir() {
            continue;
        }
        let mut stack = vec![dir];
        while let Some(cur) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&cur) else {
                continue;
            };
            for entry in entries.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    stack.push(p);
                } else if p.extension().is_some_and(|e| e == "js")
                    && !p.to_string_lossy().contains("_FIXTURE")
                {
                    let Ok(src) = std::fs::read_to_string(&p) else {
                        continue;
                    };
                    visited += 1;
                    let is_module = src.contains("flags:") && src.contains("module");
                    let only_strict = src.contains("flags:") && src.contains("onlyStrict");
                    let effective_src = if only_strict && !is_module {
                        format!("\"use strict\";\n{src}")
                    } else {
                        src.clone()
                    };
                    let mode = if is_module {
                        JsParseMode::Module
                    } else {
                        JsParseMode::Script
                    };
                    let diags = parse_js_diagnostics(&effective_src, mode);
                    let is_neg_parse = src.contains("phase: parse") || src.contains("phase: early");
                    let is_any_neg = src.contains("negative:");
                    if is_neg_parse {
                        neg_total += 1;
                        if !diags.is_empty() {
                            neg_caught += 1;
                        }
                    } else if !is_any_neg {
                        pos_total += 1;
                        if !diags.is_empty() {
                            pos_fp.push(format!("{}: {}", p.display(), diags[0].message));
                        }
                    }
                }
            }
        }
    }
    println!(
        "Test262 in-process gate: {visited} files | pos={pos_total} fp={} | neg={neg_total} caught={neg_caught}",
        pos_fp.len()
    );
    assert!(visited >= 1000, "expected >= 1000 Test262 files visited");
    assert!(
        pos_fp.is_empty(),
        "unexpected early-error false positives on positive Test262 files ({}):\n{}",
        pos_fp.len(),
        pos_fp
            .iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
    if neg_total > 0 {
        let recall = neg_caught as f64 / neg_total as f64;
        assert!(
            recall >= 0.70,
            "expected >= 70% negative parse/early-error recall, got {:.1}% ({neg_caught}/{neg_total})",
            recall * 100.0
        );
    }
}
