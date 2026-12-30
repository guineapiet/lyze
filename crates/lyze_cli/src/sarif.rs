use std::io::Write;
use std::path::Path;

use lyze_check::Severity;
use lyze_db::{PositionEncoding, RootDatabase, line_index};
use serde::Serialize;

use crate::FileCheckResult;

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

    let log = SarifLog {
        schema: "https://json.schemastore.org/sarif-2.1.0.json",
        version: "2.1.0",
        runs: vec![SarifRun {
            tool: SarifTool {
                driver: SarifDriver {
                    name: "lyze",
                    version: env!("CARGO_PKG_VERSION"),
                },
            },
            results: sarif_results,
        }],
    };

    let stdout = std::io::stdout();
    let mut handle = stdout.lock();
    serde_json::to_writer_pretty(&mut handle, &log).map_err(std::io::Error::other)?;
    writeln!(handle)
}
