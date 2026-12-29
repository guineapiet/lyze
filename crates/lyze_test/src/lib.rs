use std::fs;
use std::path::Path;

use lyze_check::{Diagnostic, Severity, check_file};
use lyze_db::{Durability, PositionEncoding, RootDatabase, line_index};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExpectationKind {
    Diagnostic {
        severity: Severity,
        code: Option<String>,
        message: String,
    },
    Revealed {
        ty: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expectation {
    pub line: u32,
    pub kind: ExpectationKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixtureFile {
    pub path: String,
    pub lang: String,
    pub content: String,
    pub expectations: Vec<Expectation>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestCase {
    pub name: String,
    pub files: Vec<FixtureFile>,
}

pub fn run_mdtest_str(suite_name: &str, markdown: &str) -> Result<(), String> {
    let cases = parse_mdtest(suite_name, markdown)?;
    let mut failures = Vec::new();

    for case in &cases {
        if let Err(err) = run_test_case(suite_name, case) {
            failures.push(err);
        }
    }

    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures.join("\n\n"))
    }
}

pub fn run_mdtest_file(path: &Path) -> Result<(), String> {
    let markdown = fs::read_to_string(path)
        .map_err(|err| format!("failed to read mdtest file {}: {err}", path.display()))?;
    let suite_name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("<unknown>");
    run_mdtest_str(suite_name, &markdown)
}

pub fn parse_mdtest(suite_name: &str, markdown: &str) -> Result<Vec<TestCase>, String> {
    let mut cases: Vec<TestCase> = Vec::new();
    let mut current_name: Option<String> = None;
    let mut current_files: Vec<FixtureFile> = Vec::new();
    let mut saw_heading = false;

    let lines: Vec<&str> = markdown.lines().collect();
    let mut idx = 0;

    while idx < lines.len() {
        let line = lines[idx];

        if let Some(heading) = line.strip_prefix("## ") {
            if let Some(prev_name) = current_name.take() {
                cases.push(TestCase {
                    name: prev_name,
                    files: std::mem::take(&mut current_files),
                });
            } else if !current_files.is_empty() {
                cases.push(TestCase {
                    name: suite_name.to_string(),
                    files: std::mem::take(&mut current_files),
                });
            }
            saw_heading = true;
            current_name = Some(heading.trim().to_string());
            idx += 1;
            continue;
        }

        if let Some((fence_len, info)) = parse_fence_open(line) {
            let start = idx + 1;
            idx = start;
            let mut closed = false;
            while idx < lines.len() {
                if is_fence_close(lines[idx], fence_len) {
                    closed = true;
                    break;
                }
                idx += 1;
            }
            if !closed {
                let case_label = current_name.as_deref().unwrap_or(suite_name);
                return Err(format!(
                    "[{suite_name} :: {case_label}] unclosed fenced code block starting at line {}",
                    start
                ));
            }

            let block_lines = &lines[start..idx];
            idx += 1;

            if let Some((lang, path)) = parse_block_header(info) {
                if current_files.iter().any(|f| f.path == path) {
                    let case_label = current_name.as_deref().unwrap_or(suite_name);
                    return Err(format!(
                        "[{suite_name} :: {case_label}] duplicate fixture path '{path}'"
                    ));
                }
                let content = block_lines.join("\n");
                let expectations = parse_expectations(&content);
                current_files.push(FixtureFile {
                    path,
                    lang,
                    content,
                    expectations,
                });
            }
            continue;
        }

        idx += 1;
    }

    if let Some(name) = current_name {
        cases.push(TestCase {
            name,
            files: current_files,
        });
    } else if !saw_heading && !current_files.is_empty() {
        cases.push(TestCase {
            name: suite_name.to_string(),
            files: current_files,
        });
    }

    Ok(cases)
}

fn severity_label(severity: Severity) -> &'static str {
    match severity {
        Severity::Error => "error",
        Severity::Warning => "warning",
    }
}

fn run_test_case(suite_name: &str, case: &TestCase) -> Result<(), String> {
    for file in &case.files {
        for exp in &file.expectations {
            if let ExpectationKind::Revealed { ty } = &exp.kind {
                return Err(format!(
                    "[{suite_name} :: {}] {}:{} uses `// revealed: {ty}`, which is not yet supported before Milestone 2 type inference",
                    case.name,
                    file.path,
                    exp.line + 1
                ));
            }
        }
    }

    let mut db = RootDatabase::new();
    let mut registered = Vec::with_capacity(case.files.len());

    for file in &case.files {
        let source_file = db
            .set_file_from_path(&file.path, file.content.as_str(), Durability::LOW)
            .ok_or_else(|| {
                format!(
                    "[{suite_name} :: {}] unsupported fixture file path '{}'",
                    case.name, file.path
                )
            })?;
        registered.push((file, source_file));
    }

    let mut mismatches = Vec::new();

    for (fixture, source_file) in registered {
        let diags = check_file(&db, source_file);
        let idx = line_index(&db, source_file);
        let text = source_file.text(&db);

        let actual_with_lines: Vec<(u32, &Diagnostic)> = diags
            .iter()
            .map(|diag| {
                let line = idx
                    .line_col(diag.span.start, PositionEncoding::Utf8, text)
                    .line;
                (line, diag)
            })
            .collect();

        let mut matched_actual = vec![false; actual_with_lines.len()];
        let mut missing_expected: Vec<&Expectation> = Vec::new();

        let mut exp_order: Vec<usize> = (0..fixture.expectations.len()).collect();
        exp_order.sort_by_key(|&i| match &fixture.expectations[i].kind {
            ExpectationKind::Diagnostic { code: Some(_), .. } => 0,
            ExpectationKind::Diagnostic { code: None, .. } => 1,
            ExpectationKind::Revealed { .. } => 2,
        });

        let mut exp_matched = vec![false; fixture.expectations.len()];

        for exp_idx in exp_order {
            let exp = &fixture.expectations[exp_idx];
            let ExpectationKind::Diagnostic {
                severity,
                code,
                message,
            } = &exp.kind
            else {
                continue;
            };
            let needle = message.to_ascii_lowercase();

            if let Some((actual_idx, _)) =
                actual_with_lines
                    .iter()
                    .enumerate()
                    .find(|(actual_idx, (actual_line, diag))| {
                        !matched_actual[*actual_idx]
                            && *actual_line == exp.line
                            && diag.severity == *severity
                            && code.as_deref().is_none_or(|expected| diag.code == expected)
                            && diag.message.to_ascii_lowercase().contains(&needle)
                    })
            {
                matched_actual[actual_idx] = true;
                exp_matched[exp_idx] = true;
            }
        }

        for (i, matched) in exp_matched.into_iter().enumerate() {
            if !matched {
                missing_expected.push(&fixture.expectations[i]);
            }
        }

        for exp in missing_expected {
            let ExpectationKind::Diagnostic {
                severity,
                code,
                message,
            } = &exp.kind
            else {
                continue;
            };
            let label = severity_label(*severity);
            let code_fmt = code
                .as_deref()
                .map(|c| format!("[{c}]"))
                .unwrap_or_default();
            mismatches.push(format!(
                "  {}:{}: missing expected {label}{code_fmt}: {message}",
                fixture.path,
                exp.line + 1
            ));
        }

        for (i, matched) in matched_actual.into_iter().enumerate() {
            if !matched {
                let (line, diag) = actual_with_lines[i];
                let label = severity_label(diag.severity);
                mismatches.push(format!(
                    "  {}:{}: unexpected {label}[{}]: {}",
                    fixture.path,
                    line + 1,
                    diag.code,
                    diag.message
                ));
            }
        }
    }

    if mismatches.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "FAIL [{suite_name} :: {}]\n{}",
            case.name,
            mismatches.join("\n")
        ))
    }
}

fn parse_fence_open(line: &str) -> Option<(usize, &str)> {
    let fence_len = line.bytes().take_while(|&b| b == b'`').count();
    if fence_len < 3 {
        return None;
    }
    let info = line[fence_len..].trim();
    Some((fence_len, info))
}

fn is_fence_close(line: &str, min_len: usize) -> bool {
    let fence_len = line.bytes().take_while(|&b| b == b'`').count();
    fence_len >= min_len && line[fence_len..].trim().is_empty()
}

fn parse_block_header(info: &str) -> Option<(String, String)> {
    let mut parts = info.split_whitespace();
    let lang = parts.next()?.to_ascii_lowercase();

    let mut path_override: Option<String> = None;
    for part in parts {
        if let Some(raw) = part.strip_prefix("path=") {
            let cleaned = raw
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .or_else(|| raw.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
                .unwrap_or(raw);
            if !cleaned.is_empty() {
                path_override = Some(cleaned.to_string());
            }
        }
    }

    let path = match lang.as_str() {
        "js" => path_override.unwrap_or_else(|| "main.js".to_string()),
        "mjs" => path_override.unwrap_or_else(|| "main.mjs".to_string()),
        "cjs" => path_override.unwrap_or_else(|| "main.cjs".to_string()),
        "jsx" => path_override.unwrap_or_else(|| "main.jsx".to_string()),
        "d.ts" => path_override.unwrap_or_else(|| "main.d.ts".to_string()),
        "html" | "htm" => path_override.unwrap_or_else(|| "index.html".to_string()),
        "ts" => {
            let p = path_override?;
            let lower = p.to_ascii_lowercase();
            if lower.ends_with(".d.ts") || lower.ends_with(".d.mts") || lower.ends_with(".d.cts") {
                p
            } else {
                return None;
            }
        }
        _ => return None,
    };

    Some((lang, path))
}

fn parse_expectations(content: &str) -> Vec<Expectation> {
    let mut expectations = Vec::new();

    for (line_idx, line) in content.lines().enumerate() {
        let line_num = line_idx as u32;
        let mut html_comment_ranges = Vec::new();

        let mut search_from = 0;
        while let Some(rel_start) = line[search_from..].find("<!--") {
            let start = search_from + rel_start;
            let body_start = start + 4;
            let Some(rel_end) = line[body_start..].find("-->") else {
                break;
            };
            let body_end = body_start + rel_end;
            let end = body_end + 3;
            html_comment_ranges.push(start..end);

            if let Some(kind) = parse_expectation_body(line[body_start..body_end].trim()) {
                expectations.push(Expectation {
                    line: line_num,
                    kind,
                });
            }
            search_from = end;
        }

        let mut js_search = 0;
        while let Some(rel_slash) = line[js_search..].find("//") {
            let slash_pos = js_search + rel_slash;
            let inside_html = html_comment_ranges
                .iter()
                .any(|range| range.contains(&slash_pos));
            if !inside_html {
                let comment_body = line[slash_pos + 2..].trim();
                if let Some(kind) = parse_expectation_body(comment_body) {
                    expectations.push(Expectation {
                        line: line_num,
                        kind,
                    });
                    break;
                }
            }
            js_search = slash_pos + 2;
        }
    }

    expectations
}

fn parse_severity_expectation(
    body: &str,
    prefix: &str,
    severity: Severity,
) -> Option<ExpectationKind> {
    let bracket_prefix = format!("{prefix}[");
    if let Some(rest) = body.strip_prefix(&bracket_prefix) {
        let close = rest.find("]:")?;
        let code = rest[..close].trim();
        let message = rest[close + 2..].trim();
        if code.is_empty() || message.is_empty() {
            return None;
        }
        return Some(ExpectationKind::Diagnostic {
            severity,
            code: Some(code.to_string()),
            message: message.to_string(),
        });
    }

    let plain_prefix = format!("{prefix}:");
    if let Some(rest) = body.strip_prefix(&plain_prefix) {
        let message = rest.trim();
        if message.is_empty() {
            return None;
        }
        return Some(ExpectationKind::Diagnostic {
            severity,
            code: None,
            message: message.to_string(),
        });
    }

    None
}

fn parse_expectation_body(body: &str) -> Option<ExpectationKind> {
    if let Some(kind) = parse_severity_expectation(body, "error", Severity::Error) {
        return Some(kind);
    }

    if let Some(kind) = parse_severity_expectation(body, "warning", Severity::Warning) {
        return Some(kind);
    }

    if let Some(rest) = body.strip_prefix("revealed:") {
        let ty = rest.trim();
        if ty.is_empty() {
            return None;
        }
        return Some(ExpectationKind::Revealed { ty: ty.to_string() });
    }

    None
}
