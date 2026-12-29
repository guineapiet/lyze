use std::fs;
use std::path::{Path, PathBuf};

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries =
        fs::read_dir(dir).unwrap_or_else(|err| panic!("failed to read {}: {err}", dir.display()));
    for entry in entries {
        let path = entry
            .unwrap_or_else(|err| panic!("failed to read entry in {}: {err}", dir.display()))
            .path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

fn find_comments(source: &str) -> Vec<(usize, usize, &'static str)> {
    let bytes = source.as_bytes();
    let mut i = 0;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut found = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];

        if b == b'/' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            if next == b'/' {
                found.push((line, col, "//"));
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            if next == b'*' {
                found.push((line, col, "/*"));
                i += 2;
                col += 2;
                let mut depth = 1usize;
                while i < bytes.len() && depth > 0 {
                    if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                        depth += 1;
                        i += 2;
                        col += 2;
                    } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                        depth -= 1;
                        i += 2;
                        col += 2;
                    } else if bytes[i] == b'\n' {
                        line += 1;
                        col = 1;
                        i += 1;
                    } else {
                        i += 1;
                        col += 1;
                    }
                }
                continue;
            }
        }

        if let Some(after_raw) = skip_raw_string(bytes, i) {
            advance_pos(bytes, &mut i, &mut line, &mut col, after_raw);
            continue;
        }

        if b == b'"' || ((b == b'b' || b == b'c') && i + 1 < bytes.len() && bytes[i + 1] == b'"') {
            let quote_idx = if b == b'"' { i } else { i + 1 };
            advance_pos(bytes, &mut i, &mut line, &mut col, quote_idx + 1);
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    let step = (i + 2).min(bytes.len());
                    advance_pos(bytes, &mut i, &mut line, &mut col, step);
                } else if bytes[i] == b'"' {
                    i += 1;
                    col += 1;
                    break;
                } else if bytes[i] == b'\n' {
                    line += 1;
                    col = 1;
                    i += 1;
                } else {
                    i += 1;
                    col += 1;
                }
            }
            continue;
        }

        if let Some(after_char) = skip_char_literal(bytes, i) {
            advance_pos(bytes, &mut i, &mut line, &mut col, after_char);
            continue;
        }

        if b == b'\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
        i += 1;
    }

    found
}

fn advance_pos(bytes: &[u8], i: &mut usize, line: &mut usize, col: &mut usize, target: usize) {
    while *i < target {
        if bytes[*i] == b'\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        *i += 1;
    }
}

fn skip_raw_string(bytes: &[u8], start: usize) -> Option<usize> {
    let prefix_end = if bytes[start] == b'r' {
        start + 1
    } else if matches!(bytes[start], b'b' | b'c')
        && start + 1 < bytes.len()
        && bytes[start + 1] == b'r'
    {
        start + 2
    } else {
        return None;
    };

    if start > 0 && is_ident_continue(bytes[start - 1]) {
        return None;
    }

    let mut hashes = 0usize;
    let mut j = prefix_end;
    while j < bytes.len() && bytes[j] == b'#' {
        hashes += 1;
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b'"' {
        return None;
    }
    j += 1;

    while j < bytes.len() {
        if bytes[j] == b'"' {
            let mut k = 0usize;
            while k < hashes && j + 1 + k < bytes.len() && bytes[j + 1 + k] == b'#' {
                k += 1;
            }
            if k == hashes {
                return Some(j + 1 + hashes);
            }
        }
        j += 1;
    }
    Some(bytes.len())
}

fn skip_char_literal(bytes: &[u8], start: usize) -> Option<usize> {
    let quote_idx = if bytes[start] == b'\'' {
        start
    } else if bytes[start] == b'b'
        && start + 1 < bytes.len()
        && bytes[start + 1] == b'\''
        && (start == 0 || !is_ident_continue(bytes[start - 1]))
    {
        start + 1
    } else {
        return None;
    };

    let mut j = quote_idx + 1;
    if j >= bytes.len() {
        return None;
    }
    if bytes[j] == b'\\' {
        j += 1;
        if j >= bytes.len() {
            return None;
        }
        if bytes[j] == b'u' && j + 1 < bytes.len() && bytes[j + 1] == b'{' {
            j += 2;
            while j < bytes.len() && bytes[j] != b'}' {
                j += 1;
            }
            j += 1;
        } else if bytes[j] == b'x' && j + 2 < bytes.len() {
            j += 3;
        } else {
            j += 1;
        }
    } else {
        let step = utf8_char_len(bytes[j]);
        j = (j + step).min(bytes.len());
    }

    (j < bytes.len() && bytes[j] == b'\'').then_some(j + 1)
}

fn utf8_char_len(first: u8) -> usize {
    if first & 0x80 == 0 {
        1
    } else if first & 0xE0 == 0xC0 {
        2
    } else if first & 0xF0 == 0xE0 {
        3
    } else {
        4
    }
}

fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

#[test]
fn crates_contain_zero_rust_comments() {
    let crates_dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("lyze_test should live inside crates/");
    let mut files = Vec::new();
    collect_rs_files(crates_dir, &mut files);
    files.sort();
    assert!(!files.is_empty(), "expected .rs files under crates/");

    let mut violations = Vec::new();
    for path in files {
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|err| panic!("failed to read {}: {err}", path.display()));
        for (line, col, kind) in find_comments(&source) {
            violations.push(format!(
                "{}:{line}:{col}: forbidden `{kind}` comment",
                path.display()
            ));
        }
    }

    assert!(
        violations.is_empty(),
        "found Rust comments in crates/:\n{}",
        violations.join("\n")
    );
}

#[test]
fn scanner_ignores_strings_raw_strings_chars_and_lifetimes() {
    let sample = r###"
fn f<'a>(s: &'a str) -> char {
    let a = "// not a comment";
    let b = "/* also not */";
    let c = r#"// raw string"#;
    let d = br##"/* raw bytes */"##;
    let e = c"http://example.com";
    let g = "escaped \" // still string";
    let h = '/';
    let _ = (s, a, b, c, d, e, g, h);
    '*'
}
"###;
    assert!(find_comments(sample).is_empty());
    assert_eq!(find_comments("let x = 1; // real"), vec![(1, 12, "//")]);
    assert_eq!(find_comments("/* block */ let x = 1;"), vec![(1, 1, "/*")]);
    assert_eq!(find_comments("/// doc"), vec![(1, 1, "//")]);
    assert_eq!(find_comments("//! inner doc"), vec![(1, 1, "//")]);
}
