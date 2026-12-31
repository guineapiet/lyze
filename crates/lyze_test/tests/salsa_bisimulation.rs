use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use lyze_db::{Durability, FileKind, RootDatabase};
use lyze_hir::TextSpan;
use lyze_ide::{
    CheckOptions, code_actions, completions, diagnostics, document_symbols, find_references,
    goto_definition, hover, inlay_hints, prepare_rename, rename, signature_help,
};

#[derive(Debug, PartialEq, Eq)]
struct FileSnapshot {
    diagnostics: Vec<lyze_ide::Diagnostic>,
    document_symbols: Vec<lyze_ide::DocumentSymbol>,
    inlay_hints: Vec<lyze_ide::InlayHint>,
    sampled: Vec<OffsetSnapshot>,
}

#[derive(Debug, PartialEq, Eq)]
struct OffsetSnapshot {
    offset: u32,
    hover: Option<lyze_ide::HoverResult>,
    goto_def: Option<lyze_ide::Location>,
    references: Vec<lyze_ide::Location>,
    signature_help: Option<lyze_ide::SignatureHelpResult>,
    completions: Vec<lyze_ide::CompletionItem>,
    code_actions: Vec<lyze_ide::CodeAction>,
    prepare_rename: Option<lyze_ide::PrepareRenameResult>,
    rename: Option<BTreeMap<PathBuf, Vec<lyze_ide::TextEdit>>>,
}

fn sample_offsets(text: &str) -> Vec<u32> {
    let mut offsets = vec![0u32];
    for (idx, ch) in text.char_indices() {
        if ch.is_ascii_alphabetic()
            && (idx == 0 || !text.as_bytes()[idx - 1].is_ascii_alphanumeric())
        {
            offsets.push(idx as u32);
        }
    }
    offsets.sort_unstable();
    offsets.dedup();
    offsets.truncate(16);
    offsets
}

fn query_all_10(db: &RootDatabase, path: &Path) -> FileSnapshot {
    let file = db.file_for_path(path).expect("file must exist in db");
    let text = file.text(db).clone();
    let opts = CheckOptions::default();
    let sampled = sample_offsets(&text)
        .into_iter()
        .map(|offset| {
            let range = TextSpan::new(offset, offset);
            OffsetSnapshot {
                offset,
                hover: hover(db, file, offset),
                goto_def: goto_definition(db, file, offset),
                references: find_references(db, file, offset),
                signature_help: signature_help(db, file, offset),
                completions: completions(db, file, offset),
                code_actions: code_actions(db, file, range, opts),
                prepare_rename: prepare_rename(db, file, offset),
                rename: rename(db, file, offset, "renamedSym"),
            }
        })
        .collect();

    FileSnapshot {
        diagnostics: diagnostics(db, file, opts),
        document_symbols: document_symbols(db, file),
        inlay_hints: inlay_hints(db, file, None),
        sampled,
    }
}

fn build_cold(
    files: &BTreeMap<PathBuf, (FileKind, String)>,
    virtuals: &BTreeMap<PathBuf, String>,
) -> RootDatabase {
    let mut db = RootDatabase::new();
    for (path, text) in virtuals {
        db.set_virtual_file(path, Arc::<str>::from(text.as_str()));
    }
    for (path, (kind, text)) in files {
        db.set_file(
            path,
            *kind,
            Arc::<str>::from(text.as_str()),
            Durability::LOW,
        );
    }
    db
}

fn assert_bisimilar(
    label: &str,
    inc: &RootDatabase,
    files: &BTreeMap<PathBuf, (FileKind, String)>,
    virtuals: &BTreeMap<PathBuf, String>,
) {
    let cold = build_cold(files, virtuals);
    for path in files.keys() {
        let a = query_all_10(inc, path);
        let b = query_all_10(&cold, path);
        assert_eq!(
            a,
            b,
            "10-endpoint divergence at {label} for {}",
            path.display()
        );
    }
}

#[test]
fn html_importmap_added_after_js_open_matches_cold_db() {
    let mut inc = RootDatabase::new();
    let mut files = BTreeMap::new();
    let virtuals = BTreeMap::new();

    let app_path = PathBuf::from("/ws_im/app.js");
    let math_path = PathBuf::from("/ws_im/math.js");
    let html_path = PathBuf::from("/ws_im/index.html");

    let app_src = "import { add } from '@pkg/math';\nexport const sum = add(1, 2);\n";
    let math_src = "/** @param {number} a @param {number} b @returns {number} */\nexport function add(a, b) { return a + b; }\n";
    let html_src = "<!doctype html><html><head><script type=\"importmap\">{\"imports\":{\"@pkg/math\":\"./math.js\"}}</script></head><body><script type=\"module\" src=\"./app.js\"></script></body></html>";

    inc.set_file(&app_path, FileKind::Js, app_src, Durability::LOW);
    files.insert(app_path.clone(), (FileKind::Js, app_src.to_string()));
    inc.set_file(&math_path, FileKind::Js, math_src, Durability::LOW);
    files.insert(math_path.clone(), (FileKind::Js, math_src.to_string()));
    assert_bisimilar("before_html_importmap", &inc, &files, &virtuals);

    inc.set_file(&html_path, FileKind::Html, html_src, Durability::LOW);
    files.insert(html_path, (FileKind::Html, html_src.to_string()));
    assert_bisimilar("after_html_importmap", &inc, &files, &virtuals);
}

#[test]
fn package_json_exports_edit_matches_cold_db() {
    let mut inc = RootDatabase::new();
    let mut files = BTreeMap::new();
    let mut virtuals = BTreeMap::new();

    let pkg_path = PathBuf::from("/ws_pkg/package.json");
    let v1_path = PathBuf::from("/ws_pkg/v1.js");
    let v2_path = PathBuf::from("/ws_pkg/v2.js");
    let main_path = PathBuf::from("/ws_pkg/main.js");

    let pkg_v1 = r#"{"name":"demo","type":"module","exports":{"./sub":"./v1.js"}}"#;
    let pkg_v2 = r#"{"name":"demo","type":"module","exports":{"./sub":"./v2.js"}}"#;
    let v1_src = "export const val = 'one';\n";
    let v2_src = "export const val = 2;\n";
    let main_src = "import { val } from 'demo/sub';\nexport const out = val;\n";

    inc.set_virtual_file(&pkg_path, pkg_v1);
    virtuals.insert(pkg_path.clone(), pkg_v1.to_string());
    inc.set_file(&v1_path, FileKind::Js, v1_src, Durability::LOW);
    files.insert(v1_path, (FileKind::Js, v1_src.to_string()));
    inc.set_file(&v2_path, FileKind::Js, v2_src, Durability::LOW);
    files.insert(v2_path, (FileKind::Js, v2_src.to_string()));
    inc.set_file(&main_path, FileKind::Js, main_src, Durability::LOW);
    files.insert(main_path, (FileKind::Js, main_src.to_string()));
    assert_bisimilar("pkg_v1", &inc, &files, &virtuals);

    inc.set_virtual_file(&pkg_path, pkg_v2);
    virtuals.insert(pkg_path, pkg_v2.to_string());
    assert_bisimilar("pkg_v2", &inc, &files, &virtuals);
}

#[test]
fn remove_file_and_recreate_matches_cold_db() {
    let mut inc = RootDatabase::new();
    let mut files = BTreeMap::new();
    let virtuals = BTreeMap::new();

    let helper_path = PathBuf::from("/ws_del/helper.js");
    let main_path = PathBuf::from("/ws_del/main.js");
    let helper_src = "export function greet() { return 'hi'; }\n";
    let main_src = "import { greet } from './helper.js';\nexport const msg = greet();\n";

    inc.set_file(&helper_path, FileKind::Js, helper_src, Durability::LOW);
    files.insert(helper_path.clone(), (FileKind::Js, helper_src.to_string()));
    inc.set_file(&main_path, FileKind::Js, main_src, Durability::LOW);
    files.insert(main_path.clone(), (FileKind::Js, main_src.to_string()));
    assert_bisimilar("before_delete", &inc, &files, &virtuals);

    assert!(inc.remove_file(&helper_path));
    files.remove(&helper_path);
    assert_bisimilar("after_delete", &inc, &files, &virtuals);
    let diags = diagnostics(
        &inc,
        inc.file_for_path(&main_path).unwrap(),
        CheckOptions::default(),
    );
    assert!(diags.iter().any(|d| d.code == "unresolved-import"));

    inc.set_file(&helper_path, FileKind::Js, helper_src, Durability::LOW);
    files.insert(helper_path, (FileKind::Js, helper_src.to_string()));
    assert_bisimilar("after_recreate", &inc, &files, &virtuals);
}

#[test]
fn cyclic_modules_ten_edit_steps_match_cold_db() {
    let mut inc = RootDatabase::new();
    let mut files = BTreeMap::new();
    let virtuals = BTreeMap::new();

    let a_path = PathBuf::from("/ws_cyc/a.js");
    let b_path = PathBuf::from("/ws_cyc/b.js");

    for step in 0..10 {
        let a_src = format!(
            "import {{ bFn }} from './b.js';\nexport const aNum = {step};\nexport function aFn() {{ return bFn() + aNum; }}\n"
        );
        let b_src = format!(
            "import {{ aFn }} from './a.js';\nexport const bNum = {};\nexport function bFn() {{ return aFn() + bNum; }}\n",
            step * 2
        );
        if step % 2 == 0 {
            inc.set_file(&a_path, FileKind::Js, a_src.as_str(), Durability::LOW);
            files.insert(a_path.clone(), (FileKind::Js, a_src));
            if step == 0 {
                inc.set_file(&b_path, FileKind::Js, b_src.as_str(), Durability::LOW);
                files.insert(b_path.clone(), (FileKind::Js, b_src));
            }
        } else {
            inc.set_file(&b_path, FileKind::Js, b_src.as_str(), Durability::LOW);
            files.insert(b_path.clone(), (FileKind::Js, b_src));
        }
        assert_bisimilar(&format!("cycle_step_{step}"), &inc, &files, &virtuals);
    }
}
