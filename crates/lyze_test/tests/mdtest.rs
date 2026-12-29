use std::fs;
use std::path::PathBuf;

use lyze_check::Severity;
use lyze_test::{ExpectationKind, parse_mdtest, run_mdtest_file, run_mdtest_str};

#[test]
fn run_all_mdtest_suites() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("mdtest");
    let mut entries: Vec<PathBuf> = fs::read_dir(&dir)
        .unwrap_or_else(|err| panic!("failed to read {}: {err}", dir.display()))
        .filter_map(|entry| entry.ok().map(|e| e.path()))
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("md"))
        .collect();
    entries.sort();

    assert!(
        !entries.is_empty(),
        "expected at least one .md suite in {}",
        dir.display()
    );

    let mut failures = Vec::new();
    for path in entries {
        if let Err(err) = run_mdtest_file(&path) {
            failures.push(err);
        }
    }

    assert!(
        failures.is_empty(),
        "mdtest suite failures:\n\n{}",
        failures.join("\n\n")
    );
}

#[test]
fn fails_on_unexpected_diagnostic() {
    let md = "\
## Unexpected error case

```js
const x = ;
```
";
    let err = run_mdtest_str("unit.md", md).expect_err("expected unexpected diagnostic failure");
    assert!(err.contains("unit.md :: Unexpected error case"), "{err}");
    assert!(err.contains("main.js:1:"), "{err}");
    assert!(err.contains("unexpected error[js-syntax]"), "{err}");
}

#[test]
fn fails_on_missing_expected_diagnostic() {
    let md = "\
## Missing error case

```js
const x = 1; // error[js-syntax]: Unexpected token
```
";
    let err = run_mdtest_str("unit.md", md).expect_err("expected missing diagnostic failure");
    assert!(err.contains("unit.md :: Missing error case"), "{err}");
    assert!(err.contains("main.js:1:"), "{err}");
    assert!(
        err.contains("missing expected error[js-syntax]: Unexpected token"),
        "{err}"
    );
}

#[test]
fn fails_on_wrong_diagnostic_code() {
    let md = "\
## Wrong code case

```js
const x = ; // error[html-syntax]: Unexpected token
```
";
    let err = run_mdtest_str("unit.md", md).expect_err("expected wrong-code mismatch");
    assert!(err.contains("missing expected error[html-syntax]"), "{err}");
    assert!(err.contains("unexpected error[js-syntax]"), "{err}");
}

#[test]
fn revealed_expectation_matches_and_reports_mismatches() {
    let md_ok = "\
## Revealed match

```js
const x = 1; // revealed: 1
let y = 1; // revealed: number
```
";
    run_mdtest_str("unit.md", md_ok).expect("revealed types should match");

    let md_mismatch = "\
## Revealed mismatch

```js
const x = 1; // revealed: string
```
";
    let err = run_mdtest_str("unit.md", md_mismatch).expect_err("expected revealed type mismatch");
    assert!(
        err.contains("expected revealed type 'string', got '1'"),
        "{err}"
    );
}

#[test]
fn parses_document_without_heading_and_multiple_html_comments() {
    let md = r#"```html
<div><!-- error[html-syntax]: first --> <!-- error: second --></div>
```
"#;
    let cases = parse_mdtest("single.md", md).expect("parse should succeed");
    assert_eq!(cases.len(), 1);
    assert_eq!(cases[0].name, "single.md");
    assert_eq!(cases[0].files[0].path, "index.html");
    assert_eq!(cases[0].files[0].expectations.len(), 2);
    assert_eq!(
        cases[0].files[0].expectations[0].kind,
        ExpectationKind::Diagnostic {
            severity: Severity::Error,
            code: Some("html-syntax".to_string()),
            message: "first".to_string(),
        }
    );
    assert_eq!(
        cases[0].files[0].expectations[1].kind,
        ExpectationKind::Diagnostic {
            severity: Severity::Error,
            code: None,
            message: "second".to_string(),
        }
    );
}

#[test]
fn fails_on_severity_mismatch_warning_vs_error() {
    let md_expect_error_got_warning = "\
## Severity mismatch case

```mjs
const unused = 1; // error[unused-binding]: Unused binding
```
";
    let err = run_mdtest_str("unit.md", md_expect_error_got_warning)
        .expect_err("expected error vs warning severity mismatch");
    assert!(
        err.contains("missing expected error[unused-binding]"),
        "{err}"
    );
    assert!(err.contains("unexpected warning[unused-binding]"), "{err}");

    let md_expect_warning_got_error = "\
## Severity mismatch reverse

```mjs
const bad = missing; // warning[unresolved-reference]: Cannot find name
```
";
    let err = run_mdtest_str("unit.md", md_expect_warning_got_error)
        .expect_err("expected warning vs error severity mismatch");
    assert!(
        err.contains("missing expected warning[unresolved-reference]"),
        "{err}"
    );
    assert!(
        err.contains("unexpected error[unresolved-reference]"),
        "{err}"
    );
}

#[test]
fn default_filenames_and_path_overrides() {
    let md = "\
## Names

```js
```

```mjs
```

```cjs
```

```jsx
```

```html
```

```htm path=page.htm
```

```ts path=ambient.d.ts
```

```ts path=ignored.ts
```
";
    let cases = parse_mdtest("names.md", md).expect("parse should succeed");
    let paths: Vec<&str> = cases[0].files.iter().map(|f| f.path.as_str()).collect();
    assert_eq!(
        paths,
        vec![
            "main.js",
            "main.mjs",
            "main.cjs",
            "main.jsx",
            "index.html",
            "page.htm",
            "ambient.d.ts",
        ]
    );
}
