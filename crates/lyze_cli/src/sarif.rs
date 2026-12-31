use std::collections::BTreeMap;
use std::io::Write;
use std::path::Path;

use lyze_check::Severity;
use lyze_db::{PositionEncoding, RootDatabase, line_index};
use serde::Serialize;

use crate::FileCheckResult;

const KNOWN_RULES: &[(&str, &str)] = &[
    (
        "abstract-instantiation",
        "Cannot instantiate an abstract class",
    ),
    ("always-throws", "Call or operation unconditionally throws"),
    (
        "class-requires-new",
        "Class constructor must be invoked with new",
    ),
    ("const-reassign", "Cannot reassign a const binding"),
    (
        "floating-promise",
        "Promise return value is neither awaited nor handled",
    ),
    ("html-syntax", "HTML syntax error"),
    ("importmap-invalid", "Invalid HTML import map"),
    (
        "impossible-comparison",
        "Comparison is always true or always false",
    ),
    ("js-syntax", "JavaScript syntax error"),
    ("may-throw", "Call may throw an exception"),
    (
        "misused-promise",
        "Promise used in boolean condition is always truthy",
    ),
    (
        "missing-super",
        "Derived class constructor must call super()",
    ),
    ("nan-arithmetic", "Arithmetic operation produces NaN"),
    ("not-callable", "Value is not callable"),
    ("not-constructible", "Value is not constructible with new"),
    (
        "nullable-access",
        "Property access or call on possibly null or undefined value",
    ),
    ("private-access", "Illegal access to private class member"),
    ("property-not-found", "Property does not exist on type"),
    ("readonly-assign", "Cannot assign to readonly property"),
    (
        "redeclared-binding",
        "Identifier has already been declared in this scope",
    ),
    (
        "super-before-this",
        "Cannot access this before calling super()",
    ),
    (
        "tdz-violation",
        "Binding accessed before initialization in temporal dead zone",
    ),
    ("type-mismatch", "Value is not assignable to expected type"),
    (
        "unbound-method",
        "Method referenced without preserving receiver binding",
    ),
    ("unreachable-code", "Code is unreachable"),
    (
        "unresolved-export",
        "Requested export does not exist in target module",
    ),
    (
        "unresolved-import",
        "Import specifier could not be resolved",
    ),
    ("unresolved-reference", "Reference to undeclared identifier"),
    ("unused-binding", "Binding is declared but never used"),
    (
        "wrong-arity",
        "Incorrect number of arguments passed to call",
    ),
];

#[derive(Debug, Serialize)]
struct SarifLog {
    #[serde(rename = "$schema")]
    schema: &'static str,
    version: &'static str,
    runs: Vec<SarifRun>,
}

#[derive(Debug, Serialize)]
struct SarifRun {
    tool: SarifTool,
    results: Vec<SarifResult>,
}

#[derive(Debug, Serialize)]
struct SarifTool {
    driver: SarifDriver,
}

#[derive(Debug, Serialize)]
struct SarifDriver {
    name: &'static str,
    version: &'static str,
    rules: Vec<SarifRule>,
}

#[derive(Debug, Serialize)]
struct SarifRule {
    id: &'static str,
    #[serde(rename = "shortDescription")]
    short_description: SarifMessage,
}

#[derive(Debug, Serialize)]
struct SarifResult {
    #[serde(rename = "ruleId")]
    rule_id: &'static str,
    level: &'static str,
    message: SarifMessage,
    locations: Vec<SarifLocation>,
}

#[derive(Debug, Serialize)]
struct SarifMessage {
    text: String,
}

#[derive(Debug, Serialize)]
struct SarifLocation {
    #[serde(rename = "physicalLocation")]
    physical_location: SarifPhysicalLocation,
}

#[derive(Debug, Serialize)]
struct SarifPhysicalLocation {
    #[serde(rename = "artifactLocation")]
    artifact_location: SarifArtifactLocation,
    region: SarifRegion,
}

#[derive(Debug, Serialize)]
struct SarifArtifactLocation {
    uri: String,
}

#[derive(Debug, Serialize)]
struct SarifRegion {
    #[serde(rename = "startLine")]
    start_line: u32,
    #[serde(rename = "startColumn")]
    start_column: u32,
    #[serde(rename = "endLine")]
    end_line: u32,
    #[serde(rename = "endColumn")]
    end_column: u32,
}

fn to_sarif_uri(path: &Path) -> String {
    let raw = path.to_string_lossy().replace('\\', "/");
    raw.strip_prefix("./").unwrap_or(&raw).to_string()
}

fn build_sarif_rules(results: &[SarifResult]) -> Vec<SarifRule> {
    let mut map: BTreeMap<&'static str, &'static str> = BTreeMap::new();
    for &(id, desc) in KNOWN_RULES {
        map.insert(id, desc);
    }
    for res in results {
        map.entry(res.rule_id).or_insert(res.rule_id);
    }
    map.into_iter()
        .map(|(id, desc)| SarifRule {
            id,
            short_description: SarifMessage {
                text: desc.to_string(),
            },
        })
        .collect()
}

pub(crate) fn render_sarif(
    db: &RootDatabase,
    results: &[FileCheckResult],
    max_diagnostics: Option<usize>,
) -> std::io::Result<()> {
    let limit = max_diagnostics.unwrap_or(usize::MAX);
    let mut sarif_results = Vec::new();

    'outer: for res in results {
        if res.diagnostics.is_empty() {
            continue;
        }
        let idx = line_index(db, res.file);
        let uri = to_sarif_uri(&res.path);

        for diag in &res.diagnostics {
            if sarif_results.len() >= limit {
                break 'outer;
            }
            let start_pos = idx.line_col(diag.span.start, PositionEncoding::Utf16, &res.text);
            let end_pos = idx.line_col(diag.span.end, PositionEncoding::Utf16, &res.text);
            let level = match diag.severity {
                Severity::Error => "error",
                Severity::Warning => "warning",
            };
            sarif_results.push(SarifResult {
                rule_id: diag.code,
                level,
                message: SarifMessage {
                    text: diag.message.clone(),
                },
                locations: vec![SarifLocation {
                    physical_location: SarifPhysicalLocation {
                        artifact_location: SarifArtifactLocation { uri: uri.clone() },
                        region: SarifRegion {
                            start_line: start_pos.line + 1,
                            start_column: start_pos.col + 1,
                            end_line: end_pos.line + 1,
                            end_column: end_pos.col + 1,
                        },
                    },
                }],
            });
        }
    }

    let rules = build_sarif_rules(&sarif_results);
    let log = SarifLog {
        schema: "https://json.schemastore.org/sarif-2.1.0.json",
        version: "2.1.0",
        runs: vec![SarifRun {
            tool: SarifTool {
                driver: SarifDriver {
                    name: "lyze",
                    version: env!("CARGO_PKG_VERSION"),
                    rules,
                },
            },
            results: sarif_results,
        }],
    };

    let stdout = std::io::stdout();
    let mut handle = stdout.lock();
    serde_json::to_writer_pretty(&mut handle, &log).map_err(crate::render::json_write_err)?;
    writeln!(handle)
}
