use std::fs;
use std::path::{Path, PathBuf};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("workspace crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

#[test]
fn pure_query_crates_have_no_std_fs() {
    let root = workspace_root();
    let pure_crates = [
        "lyze_syntax",
        "lyze_hir",
        "lyze_types",
        "lyze_ide",
        "lyze_proof",
        "lyze_witness",
    ];
    let mut violations = Vec::new();
    for krate in pure_crates {
        let src_dir = root.join("crates").join(krate).join("src");
        let mut files = Vec::new();
        collect_rs_files(&src_dir, &mut files);
        for file in files {
            let text = fs::read_to_string(&file).expect("read rs file");
            if text.contains("std::fs") {
                violations.push(format!("{}", file.display()));
            }
        }
    }
    assert!(
        violations.is_empty(),
        "std::fs found in pure query crates:\n{}",
        violations.join("\n")
    );
}

#[test]
fn all_src_files_under_800_lines_and_no_unreachable_or_unsafe() {
    let root = workspace_root();
    let crates_dir = root.join("crates");
    let mut size_violations = Vec::new();
    let mut unreachable_violations = Vec::new();
    let mut unsafe_violations = Vec::new();

    for entry in fs::read_dir(&crates_dir)
        .expect("read crates dir")
        .flatten()
    {
        let src_dir = entry.path().join("src");
        if !src_dir.is_dir() {
            continue;
        }
        let mut files = Vec::new();
        collect_rs_files(&src_dir, &mut files);
        for file in files {
            let text = fs::read_to_string(&file).expect("read rs file");
            let lines = text.lines().count();
            if lines >= 800 {
                size_violations.push(format!("{} ({lines} lines)", file.display()));
            }
            if text.contains("unreachable!(") {
                unreachable_violations.push(format!("{}", file.display()));
            }
            if text.contains("unsafe {") || text.contains("unsafe fn ") {
                unsafe_violations.push(format!("{}", file.display()));
            }
        }
    }

    assert!(
        size_violations.is_empty(),
        "src files >= 800 lines:\n{}",
        size_violations.join("\n")
    );
    assert!(
        unreachable_violations.is_empty(),
        "unreachable!() found in src files:\n{}",
        unreachable_violations.join("\n")
    );
    assert!(
        unsafe_violations.is_empty(),
        "unsafe found in src files:\n{}",
        unsafe_violations.join("\n")
    );
}
