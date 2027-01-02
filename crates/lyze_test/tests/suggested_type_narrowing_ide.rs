use std::path::PathBuf;

use lyze_check::{CheckOptions, EpistemicStats};
use lyze_db::{FileKind, RootDatabase, SourceFile};
use lyze_hir::TextSpan;
use lyze_ide::{TextEdit, code_actions, completions, hover, signature_help};

fn apply_edits(src: &str, edits: &[TextEdit]) -> String {
    let mut sorted = edits.to_vec();
    sorted.sort_by_key(|a| std::cmp::Reverse(a.span.start));
    let mut out = src.to_string();
    for e in sorted {
        out.replace_range(e.span.start as usize..e.span.end as usize, &e.new_text);
    }
    out
}

#[test]
fn part1_hover_keeps_structural_contract_and_suggests_string() {
    let src = "export function solve(input) { return input.split(\"\\n\"); }\nconst ok = solve({ split: () => [\"a\"] });\nvoid ok;\n";
    let db = RootDatabase::new();
    let file = SourceFile::new(&db, PathBuf::from("/solve.js"), FileKind::Js, src.into());

    let opts = CheckOptions::default();
    let diags = lyze_check::check_file_with_options(&db, file, opts);
    assert!(diags.is_empty(), "expected 0 errors, got: {diags:?}");

    let units = lyze_check::infer_file_units(&db, file, opts);
    let mut stats = EpistemicStats::default();
    for u in &units {
        stats.merge(&EpistemicStats::compute(&u.inference));
    }
    assert_eq!(stats.any, 0, "expected stats.any == 0");

    let input_off = src.find("input)").expect("input param") as u32;
    let h = hover(&db, file, input_off).expect("hover on input");
    assert!(
        h.contents.contains("split"),
        "hover should retain real structural type, got:\n{}",
        h.contents
    );
    assert!(
        h.contents.contains("*Suggested built-in match: `string`*"),
        "hover should suggest string, got:\n{}",
        h.contents
    );
}

#[test]
fn part2_forward_chain_hof_callback_sighelp_and_code_action() {
    let chain_src =
        "function solve(input) {\n    const parts = input.split(\"\\n\");\n    parts.\n}\n";
    let db = RootDatabase::new();
    let chain_file = SourceFile::new(
        &db,
        PathBuf::from("/chain.js"),
        FileKind::Js,
        chain_src.into(),
    );
    let parts_off = chain_src.find("parts.").expect("parts.") as u32 + "parts.".len() as u32;
    let parts_items = completions(&db, chain_file, parts_off);
    for method in ["map", "filter", "toSorted", "join"] {
        let item = parts_items
            .iter()
            .find(|i| i.label == method)
            .unwrap_or_else(|| {
                panic!(
                    "expected suggested `{method}` on parts., got: {:?}",
                    parts_items
                        .iter()
                        .take(15)
                        .map(|i| (&i.label, &i.detail))
                        .collect::<Vec<_>>()
                )
            });
        let detail = item.detail.as_deref().unwrap_or("");
        assert!(
            detail.contains("(suggested: string[])") || detail.contains("(suggested: Array)"),
            "expected suggested Array/string[] detail for `{method}`, got: {detail}"
        );
    }

    let hof_src = "function solve(input) {\n    input.split(\"\\n\").map((line) => line.);\n}\n";
    let hof_file = SourceFile::new(&db, PathBuf::from("/hof.js"), FileKind::Js, hof_src.into());
    let line_off = hof_src.find("line.").expect("line.") as u32 + "line.".len() as u32;
    let line_items = completions(&db, hof_file, line_off);
    for method in ["trim", "startsWith", "toUpperCase"] {
        let item = line_items
            .iter()
            .find(|i| i.label == method)
            .unwrap_or_else(|| {
                panic!(
                    "expected suggested `{method}` on line., got: {:?}",
                    line_items
                        .iter()
                        .take(15)
                        .map(|i| (&i.label, &i.detail))
                        .collect::<Vec<_>>()
                )
            });
        let detail = item.detail.as_deref().unwrap_or("");
        assert!(
            detail.contains("(suggested: string)"),
            "expected suggested string detail for `{method}`, got: {detail}"
        );
    }

    let slice_src = "function sliceHead(xs) {\n    const h = xs.slice(0, 3);\n    h.\n}\n";
    let slice_file = SourceFile::new(
        &db,
        PathBuf::from("/slice.js"),
        FileKind::Js,
        slice_src.into(),
    );
    let h_off = slice_src.find("h.").expect("h.") as u32 + "h.".len() as u32;
    let h_items = completions(&db, slice_file, h_off);
    assert!(
        !h_items.is_empty(),
        "expected suggested completions for sliceHead"
    );
    let first_suggested = h_items.iter().find(|i| {
        i.detail
            .as_deref()
            .is_some_and(|d| d.contains("suggested:"))
    });
    assert!(
        first_suggested.is_some(),
        "expected at least one suggested item on h., got: {:?}",
        h_items
            .iter()
            .take(10)
            .map(|i| (&i.label, &i.detail))
            .collect::<Vec<_>>()
    );
    let first_detail = first_suggested.unwrap().detail.as_deref().unwrap_or("");
    assert!(
        first_detail.contains(" | ")
            || first_detail.contains("Array")
            || first_detail.contains("string"),
        "expected shared Array/string first on h., got: {first_detail}"
    );

    let map_src =
        "function sliceMap(xs) {\n    const h = xs.slice(0, 3);\n    h.map((v) => v);\n    h.\n}\n";
    let map_file = SourceFile::new(&db, PathBuf::from("/map.js"), FileKind::Js, map_src.into());
    let hm_off = map_src.rfind("h.").expect("h.") as u32 + "h.".len() as u32;
    let hm_items = completions(&db, map_file, hm_off);
    assert!(
        !hm_items.iter().any(|i| i
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("suggested: string"))),
        "string should drop out once .map(...) is used, got: {:?}",
        hm_items
            .iter()
            .filter(|i| i.detail.as_deref().is_some_and(|d| d.contains("string")))
            .map(|i| (&i.label, &i.detail))
            .collect::<Vec<_>>()
    );

    let sig_src = "function solve(input) {\n    input.split(\"\\n\").slice();\n}\n";
    let sig_file = SourceFile::new(&db, PathBuf::from("/sig.js"), FileKind::Js, sig_src.into());
    let sig_off = sig_src.find("slice(").expect("slice(") as u32 + "slice(".len() as u32;
    let sig = signature_help(&db, sig_file, sig_off).expect("signature help for slice(");
    assert!(
        sig.signatures
            .iter()
            .any(|s| s.label.contains("start") || s.label.contains("end")),
        "expected Array.slice signature help, got: {sig:?}"
    );

    let ca_src = "export function solve(input) {\n    return input.split(\"\\n\");\n}\n";
    let ca_file = SourceFile::new(&db, PathBuf::from("/ca.js"), FileKind::Js, ca_src.into());
    let ca_off = ca_src.find("input)").expect("input param") as u32 + 2;
    let acts = code_actions(
        &db,
        ca_file,
        TextSpan::new(ca_off, ca_off),
        CheckOptions::default(),
    );
    let action = acts
        .iter()
        .find(|a| a.title.contains("Constrain parameter `input` to `string`"))
        .unwrap_or_else(|| panic!("expected constrain-param code action, got: {acts:?}"));
    let patched = apply_edits(ca_src, &action.edits);
    assert!(
        patched.contains("@param {string} input"),
        "expected @param {{string}} input in:\n{patched}"
    );
    let patched_file = SourceFile::new(
        &db,
        PathBuf::from("/ca_patched.js"),
        FileKind::Js,
        patched.into(),
    );
    let diags = lyze_check::check_file_with_options(&db, patched_file, CheckOptions::default());
    assert!(
        diags.is_empty(),
        "expected 0 errors after applying action, got: {diags:?}"
    );
}

#[test]
fn part3_negative_probes_unconstrained_and_disjoint_custom_method() {
    let db = RootDatabase::new();

    let id_src = "function id(x) {\n    x.\n    return x;\n}\n";
    let id_file = SourceFile::new(&db, PathBuf::from("/id.js"), FileKind::Js, id_src.into());
    let id_off = id_src.find("x.").expect("x.") as u32 + "x.".len() as u32;
    let id_items = completions(&db, id_file, id_off);
    let id_suggested: Vec<_> = id_items
        .iter()
        .filter(|i| {
            i.detail
                .as_deref()
                .is_some_and(|d| d.contains("suggested:"))
        })
        .collect();
    assert!(
        id_suggested.is_empty(),
        "unconstrained id(x) must produce 0 suggested completions, got: {id_suggested:?}"
    );

    let custom_src =
        "function custom(x) {\n    x.split(\"\\n\");\n    x.myCustomRopeOp();\n    x.\n}\n";
    let custom_file = SourceFile::new(
        &db,
        PathBuf::from("/custom.js"),
        FileKind::Js,
        custom_src.into(),
    );
    let custom_off = custom_src.rfind("x.").expect("x.") as u32 + "x.".len() as u32;
    let custom_items = completions(&db, custom_file, custom_off);
    let custom_suggested: Vec<_> = custom_items
        .iter()
        .filter(|i| {
            i.detail
                .as_deref()
                .is_some_and(|d| d.contains("suggested:"))
        })
        .collect();
    assert!(
        custom_suggested.is_empty(),
        "disjoint custom method must drop string suggestions, got: {custom_suggested:?}"
    );
    assert!(
        custom_items.iter().any(|i| i.label == "myCustomRopeOp"),
        "expected proven myCustomRopeOp completion"
    );
    assert!(
        custom_items.iter().any(|i| i.label == "split"),
        "expected proven split completion"
    );
}

#[test]
fn part4_html_classic_and_module_script_parity() {
    let db = RootDatabase::new();

    for script_tag in ["<script>", "<script type=\"module\">"] {
        let html_src = format!(
            "<html><body>{script_tag}\nfunction solve(input) {{\n    const parts = input.split(\"\\n\");\n    parts.\n}}\n</script></body></html>"
        );
        let html_file = SourceFile::new(
            &db,
            PathBuf::from(if script_tag.contains("module") {
                "/mod.html"
            } else {
                "/classic.html"
            }),
            FileKind::Html,
            html_src.clone().into(),
        );
        let parts_off = html_src.find("parts.").expect("parts.") as u32 + "parts.".len() as u32;
        let items = completions(&db, html_file, parts_off);
        assert!(
            items.iter().any(|i| i.label == "map"
                && i.detail
                    .as_deref()
                    .is_some_and(|d| d.contains("suggested:"))),
            "expected suggested map completion inside {script_tag}, got: {:?}",
            items
                .iter()
                .take(10)
                .map(|i| (&i.label, &i.detail))
                .collect::<Vec<_>>()
        );

        let valid_html_src = format!(
            "<html><body>{script_tag}\nfunction solve(input) {{\n    const parts = input.split(\"\\n\");\n    return parts;\n}}\n</script></body></html>"
        );
        let valid_html_file = SourceFile::new(
            &db,
            PathBuf::from(if script_tag.contains("module") {
                "/mod_valid.html"
            } else {
                "/classic_valid.html"
            }),
            FileKind::Html,
            valid_html_src.clone().into(),
        );
        let input_off = valid_html_src.find("input)").expect("input)") as u32 + 1;
        let h = hover(&db, valid_html_file, input_off).expect("hover inside HTML script");
        assert!(
            h.contents.contains("*Suggested built-in match: `string`*"),
            "expected suggested string hover inside {script_tag}, got:\n{}",
            h.contents
        );

        let acts = code_actions(
            &db,
            valid_html_file,
            TextSpan::new(input_off, input_off),
            CheckOptions::default(),
        );
        assert!(
            acts.iter()
                .any(|a| a.title.contains("Constrain parameter `input` to `string`")),
            "expected constrain-param action inside {script_tag}, got: {acts:?}"
        );
    }
}

#[test]
fn part5_arrow_var_decl_code_action_and_sort_reduce_callbacks() {
    let db = RootDatabase::new();

    let arrow_src = "export const solve = (input) => input.split(\"\\n\");\n";
    let arrow_file = SourceFile::new(
        &db,
        PathBuf::from("/arrow.js"),
        FileKind::Js,
        arrow_src.into(),
    );
    let input_off = arrow_src.find("input)").expect("input)") as u32 + 2;
    let acts = code_actions(
        &db,
        arrow_file,
        TextSpan::new(input_off, input_off),
        CheckOptions::default(),
    );
    let action = acts
        .iter()
        .find(|a| a.title.contains("Constrain parameter `input` to `string`"))
        .unwrap_or_else(|| panic!("expected constrain-param code action on arrow, got: {acts:?}"));
    let patched = apply_edits(arrow_src, &action.edits);
    assert!(
        patched.contains("/** @param {string} input */\nexport const solve ="),
        "expected @param above export const solve, got:\n{patched}"
    );
    let patched_file = SourceFile::new(
        &db,
        PathBuf::from("/arrow_patched.js"),
        FileKind::Js,
        patched.into(),
    );
    let diags = lyze_check::check_file_with_options(&db, patched_file, CheckOptions::default());
    assert!(
        diags.is_empty(),
        "expected 0 errors after arrow code action, got: {diags:?}"
    );
    let units = lyze_check::infer_file_units(&db, patched_file, CheckOptions::default());
    let mut stats = EpistemicStats::default();
    for u in &units {
        stats.merge(&EpistemicStats::compute(&u.inference));
    }
    assert_eq!(stats.any, 0, "expected stats.any == 0 after arrow action");

    let sort_src = "function s(input) {\n    input.split(\"\\n\").sort((a, b) => b.);\n}\n";
    let sort_file = SourceFile::new(
        &db,
        PathBuf::from("/sort.js"),
        FileKind::Js,
        sort_src.into(),
    );
    let b_off = sort_src.find("b.").expect("b.") as u32 + "b.".len() as u32;
    let b_items = completions(&db, sort_file, b_off);
    assert!(
        b_items.iter().any(|i| i.label == "localeCompare"
            && i.detail
                .as_deref()
                .is_some_and(|d| d.contains("(suggested: string)"))),
        "expected suggested string completion on sort param b., got: {:?}",
        b_items
            .iter()
            .take(15)
            .map(|i| (&i.label, &i.detail))
            .collect::<Vec<_>>()
    );

    let red_line_src =
        "function r(input) {\n    input.split(\"\\n\").reduce((acc, line) => line.);\n}\n";
    let red_line_file = SourceFile::new(
        &db,
        PathBuf::from("/red_line.js"),
        FileKind::Js,
        red_line_src.into(),
    );
    let line_off = red_line_src.find("line.").expect("line.") as u32 + "line.".len() as u32;
    let line_items = completions(&db, red_line_file, line_off);
    assert!(
        line_items.iter().any(|i| i.label == "trim"
            && i.detail
                .as_deref()
                .is_some_and(|d| d.contains("(suggested: string)"))),
        "expected suggested string completion on reduce currentValue line., got: {:?}",
        line_items
            .iter()
            .take(15)
            .map(|i| (&i.label, &i.detail))
            .collect::<Vec<_>>()
    );

    let red_acc_src =
        "function r(input) {\n    input.split(\"\\n\").reduce((acc, line) => acc.);\n}\n";
    let red_acc_file = SourceFile::new(
        &db,
        PathBuf::from("/red_acc.js"),
        FileKind::Js,
        red_acc_src.into(),
    );
    let acc_off = red_acc_src.find("acc.").expect("acc.") as u32 + "acc.".len() as u32;
    let acc_items = completions(&db, red_acc_file, acc_off);
    assert!(
        !acc_items.iter().any(|i| i
            .detail
            .as_deref()
            .is_some_and(|d| d.contains("suggested: string"))),
        "reduce accumulator acc (param 0) must NOT falsely suggest string, got: {:?}",
        acc_items
            .iter()
            .filter(|i| i
                .detail
                .as_deref()
                .is_some_and(|d| d.contains("suggested:")))
            .take(10)
            .map(|i| (&i.label, &i.detail))
            .collect::<Vec<_>>()
    );
}
