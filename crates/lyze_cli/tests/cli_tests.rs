use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "lyze_cli_test_{prefix}_{}_{nanos}_{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path).unwrap();
        Self { path }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&full, content).unwrap();
        full
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn lyze_cmd() -> Command {
    Command::new(env!("CARGO_BIN_EXE_lyze"))
}

fn run_lyze(args: &[&str]) -> Output {
    lyze_cmd().args(args).output().expect("failed to run lyze")
}

fn normalize_root(text: &str, root: &Path) -> String {
    text.replace(&root.display().to_string(), "<ROOT>")
}

#[test]
fn check_valid_js_and_html_exits_zero() {
    let dir = TempDir::new("valid");
    dir.write(
        "app.js",
        "export function greet(name) {\n  return `hello ${name}`;\n}\n",
    );
    dir.write(
        "index.html",
        "<!doctype html>\n<html>\n<body>\n<script type=\"module\">\ntry {\n  const x = await fetch('/api');\n  console.log(x);\n} catch (e) {\n  console.error(e);\n}\n</script>\n</body>\n</html>\n",
    );

    let output = run_lyze(&["check", dir.path().to_str().unwrap()]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("Checked 2 file(s): no errors."), "{stdout}");
}

#[test]
fn check_invalid_js_and_html_reports_accurate_spans_json_and_human() {
    let dir = TempDir::new("invalid");
    dir.write("bad.js", "const x = ;\n");
    dir.write(
        "bad.html",
        "<!doctype html>\n<div>hello</div>\n<script>\nconst y = ;\n</script>\n<script>const z = 1;",
    );

    let json_out = run_lyze(&["check", "--format=json", dir.path().to_str().unwrap()]);
    assert_eq!(
        json_out.status.code(),
        Some(1),
        "stderr: {}",
        String::from_utf8_lossy(&json_out.stderr)
    );
    let json_str = normalize_root(&String::from_utf8_lossy(&json_out.stdout), dir.path());
    let parsed: serde_json::Value =
        serde_json::from_str(&json_str).expect("stdout should be valid JSON");
    assert!(parsed.is_array(), "JSON output must be an array");

    insta::assert_snapshot!("invalid_js_and_html_json", json_str.trim());

    let human_out = run_lyze(&["check", "--format=human", dir.path().to_str().unwrap()]);
    assert_eq!(
        human_out.status.code(),
        Some(1),
        "stderr: {}",
        String::from_utf8_lossy(&human_out.stderr)
    );
    let human_str = normalize_root(&String::from_utf8_lossy(&human_out.stdout), dir.path());
    assert!(
        !human_str.contains('\x1b'),
        "non-TTY output must be ANSI-free"
    );
    insta::assert_snapshot!("invalid_js_and_html_human", human_str);
}

#[test]
fn check_respects_gitignore() {
    let dir = TempDir::new("gitignore");
    let git_init = Command::new("git")
        .args(["init", "-q"])
        .current_dir(dir.path())
        .status()
        .expect("git init failed");
    assert!(git_init.success());

    dir.write(".gitignore", "ignored.js\n");
    dir.write("ignored.js", "const broken = ;\n");
    dir.write("ok.js", "const ok = 1;\n");

    let output = run_lyze(&["check", dir.path().to_str().unwrap()]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("Checked 1 file(s): no errors."), "{stdout}");
}

#[test]
fn check_skips_node_modules_by_default() {
    let dir = TempDir::new("node_modules");
    dir.write("node_modules/pkg/bad.js", "const broken = ;\n");
    dir.write("ok.js", "const ok = 1;\n");

    let output = run_lyze(&["check", dir.path().to_str().unwrap()]);
    assert_eq!(
        output.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("Checked 1 file(s): no errors."), "{stdout}");
}

#[test]
fn check_milestone1_warnings_multispans_and_importmap() {
    let unused_dir = TempDir::new("unused_warning");
    unused_dir.write("warn.js", "export function f() { const unused = 1; }\n");

    let default_out = run_lyze(&["check", unused_dir.path().to_str().unwrap()]);
    assert_eq!(
        default_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&default_out.stdout),
        String::from_utf8_lossy(&default_out.stderr)
    );
    let default_stdout = String::from_utf8_lossy(&default_out.stdout);
    assert!(
        default_stdout.contains("unused-binding"),
        "{default_stdout}"
    );
    assert!(
        default_stdout.contains("Found 0 error(s) and 1 warning(s)"),
        "{default_stdout}"
    );

    let denied_out = run_lyze(&[
        "check",
        "--deny-warnings",
        unused_dir.path().to_str().unwrap(),
    ]);
    assert_eq!(
        denied_out.status.code(),
        Some(1),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&denied_out.stdout),
        String::from_utf8_lossy(&denied_out.stderr)
    );

    let redecl_dir = TempDir::new("redeclared");
    redecl_dir.write("dup.js", "let a = 1;\nlet a = 2;\nconsole.log(a);\n");

    let redecl_out = run_lyze(&[
        "check",
        "--format=human",
        redecl_dir.path().to_str().unwrap(),
    ]);
    assert_eq!(
        redecl_out.status.code(),
        Some(1),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&redecl_out.stdout),
        String::from_utf8_lossy(&redecl_out.stderr)
    );
    let redecl_stdout = String::from_utf8_lossy(&redecl_out.stdout);
    assert!(
        redecl_stdout.contains("redeclared-binding"),
        "{redecl_stdout}"
    );
    assert!(
        redecl_stdout.contains("previously declared here"),
        "{redecl_stdout}"
    );
    assert!(
        redecl_stdout.contains("let a = 1;") && redecl_stdout.contains("let a = 2;"),
        "{redecl_stdout}"
    );

    let importmap_dir = TempDir::new("importmap");
    let html_path = importmap_dir.write(
        "index.html",
        "<!doctype html>\n<script type=\"importmap\">\n{\n  \"imports\": { \"pkg\": }\n}\n</script>\n",
    );

    let imap_out = run_lyze(&["check", "--format=json", html_path.to_str().unwrap()]);
    assert_eq!(
        imap_out.status.code(),
        Some(1),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&imap_out.stdout),
        String::from_utf8_lossy(&imap_out.stderr)
    );
    let imap_json: serde_json::Value =
        serde_json::from_slice(&imap_out.stdout).expect("stdout should be valid JSON");
    let items = imap_json.as_array().expect("JSON output must be an array");
    let imap_diag = items
        .iter()
        .find(|d| d["code"] == "importmap-invalid")
        .unwrap_or_else(|| panic!("expected importmap-invalid in {imap_json}"));
    assert_eq!(imap_diag["line"], 4, "{imap_diag}");
    assert_eq!(imap_diag["col"], 23, "{imap_diag}");
}

#[test]
fn check_nonexistent_path_exits_two() {
    let output = run_lyze(&["check", "/tmp/lyze_definitely_missing_path_xyz_12345"]);
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("cannot access"), "{stderr}");
}

#[test]
fn check_unsupported_file_extension_exits_two() {
    let dir = TempDir::new("unsupported");
    let css = dir.write("styles.css", "body { color: red; }\n");

    let output = run_lyze(&["check", css.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("unsupported file extension"), "{stderr}");
}

#[test]
fn check_strict_flags_unannotated_param_member_access() {
    let dir = TempDir::new("strict");
    dir.write("fn.js", "export function f(x) { return x.foo; }\n");

    let default_out = run_lyze(&["check", dir.path().to_str().unwrap()]);
    assert_eq!(
        default_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&default_out.stdout),
        String::from_utf8_lossy(&default_out.stderr)
    );

    let strict_out = run_lyze(&["check", "--strict", dir.path().to_str().unwrap()]);
    assert_eq!(
        strict_out.status.code(),
        Some(1),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&strict_out.stdout),
        String::from_utf8_lossy(&strict_out.stderr)
    );
    let strict_stdout = String::from_utf8_lossy(&strict_out.stdout);
    assert!(
        strict_stdout.contains("property-not-found"),
        "{strict_stdout}"
    );
}

#[test]
fn lsp_stdio_smoke_initialize_shutdown_exit() {
    use std::io::{BufRead, BufReader, Write};
    use std::process::Stdio;

    fn send_msg(stdin: &mut impl Write, payload: &serde_json::Value) {
        let body = serde_json::to_string(payload).unwrap();
        write!(stdin, "Content-Length: {}\r\n\r\n{}", body.len(), body).unwrap();
        stdin.flush().unwrap();
    }

    fn read_msg(reader: &mut impl BufRead) -> serde_json::Value {
        let mut content_length: usize = 0;
        loop {
            let mut line = String::new();
            let n = reader.read_line(&mut line).unwrap();
            assert!(n > 0, "unexpected EOF from lyze lsp");
            let trimmed = line.trim();
            if trimmed.is_empty() {
                break;
            }
            if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
                content_length = rest.trim().parse().unwrap();
            }
        }
        let mut buf = vec![0u8; content_length];
        reader.read_exact(&mut buf).unwrap();
        serde_json::from_slice(&buf).unwrap()
    }

    let mut child = lyze_cmd()
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn lyze lsp");

    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());

    send_msg(
        &mut stdin,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "processId": null,
                "rootUri": null,
                "capabilities": {}
            }
        }),
    );

    let init_resp = read_msg(&mut stdout);
    assert_eq!(init_resp["id"], 1);
    let caps = &init_resp["result"]["capabilities"];
    assert_eq!(caps["positionEncoding"], "utf-16");
    assert_eq!(caps["hoverProvider"], true);
    assert_eq!(caps["definitionProvider"], true);
    assert_eq!(caps["inlayHintProvider"], true);
    assert!(caps.get("documentFormattingProvider").is_none());
    assert!(caps.get("documentRangeFormattingProvider").is_none());

    send_msg(
        &mut stdin,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "method": "initialized",
            "params": {}
        }),
    );

    send_msg(
        &mut stdin,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "shutdown",
            "params": null
        }),
    );

    let shutdown_resp = read_msg(&mut stdout);
    assert_eq!(shutdown_resp["id"], 2);
    assert!(shutdown_resp["error"].is_null());

    send_msg(
        &mut stdin,
        &serde_json::json!({
            "jsonrpc": "2.0",
            "method": "exit",
            "params": null
        }),
    );
    drop(stdin);

    let status = child.wait().expect("failed to wait on lyze lsp");
    assert_eq!(status.code(), Some(0));
}

#[test]
fn check_sarif_output_for_js_and_html() {
    let dir = TempDir::new("sarif");
    dir.write("bad.js", "const x = ;\n");
    dir.write(
        "bad.html",
        "<!doctype html>\n<div>hello</div>\n<script>\nconst y = ;\n</script>\n",
    );

    let output = run_lyze(&["check", "--format=sarif", dir.path().to_str().unwrap()]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let parsed: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("stdout should be valid SARIF JSON");
    assert_eq!(
        parsed["$schema"],
        "https://json.schemastore.org/sarif-2.1.0.json"
    );
    assert_eq!(parsed["version"], "2.1.0");
    assert_eq!(parsed["runs"][0]["tool"]["driver"]["name"], "lyze");
    assert_eq!(
        parsed["runs"][0]["tool"]["driver"]["version"],
        env!("CARGO_PKG_VERSION")
    );

    let results = parsed["runs"][0]["results"]
        .as_array()
        .expect("runs[0].results must be an array");
    assert!(results.len() >= 2, "expected at least 2 results: {parsed}");

    let js_res = results
        .iter()
        .find(|r| {
            r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
                .as_str()
                .is_some_and(|u| u.ends_with("/bad.js"))
        })
        .unwrap_or_else(|| panic!("expected bad.js result in {parsed}"));
    assert_eq!(js_res["ruleId"], "js-syntax");
    assert_eq!(js_res["level"], "error");
    assert_eq!(
        js_res["locations"][0]["physicalLocation"]["region"]["startLine"],
        1
    );
    assert_eq!(
        js_res["locations"][0]["physicalLocation"]["region"]["startColumn"],
        11
    );

    let html_res = results
        .iter()
        .find(|r| {
            r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
                .as_str()
                .is_some_and(|u| u.ends_with("/bad.html"))
        })
        .unwrap_or_else(|| panic!("expected bad.html result in {parsed}"));
    assert_eq!(html_res["ruleId"], "js-syntax");
    assert_eq!(html_res["level"], "error");
    assert_eq!(
        html_res["locations"][0]["physicalLocation"]["region"]["startLine"],
        4
    );
    assert_eq!(
        html_res["locations"][0]["physicalLocation"]["region"]["startColumn"],
        11
    );
}

#[test]
fn check_directory_skips_non_utf8_binary_js_and_continues() {
    let dir = TempDir::new("binary_js");
    fs::write(dir.path().join("bin.js"), [0xffu8, 0xfe, 0x00, 0x01]).unwrap();
    dir.write("bad.js", "const a = ;\n");

    let output = run_lyze(&["check", "--format=json", dir.path().to_str().unwrap()]);
    assert_eq!(
        output.status.code(),
        Some(1),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("skipping non-UTF-8 file"), "{stderr}");
    assert!(stderr.contains("bin.js"), "{stderr}");

    let parsed: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("stdout should be valid JSON");
    let items = parsed.as_array().expect("JSON output must be an array");
    assert!(
        items
            .iter()
            .any(|d| d["path"].as_str().is_some_and(|p| p.ends_with("bad.js"))),
        "expected bad.js diagnostic in {parsed}"
    );
}

#[test]
fn check_explicit_non_utf8_file_exits_two() {
    let dir = TempDir::new("explicit_binary_js");
    let bin = dir.path().join("bin.js");
    fs::write(&bin, [0xffu8, 0xfe, 0x00, 0x01]).unwrap();

    let output = run_lyze(&["check", bin.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(2));
}

#[test]
fn check_json_and_sarif_use_utf16_columns_for_emoji() {
    let dir = TempDir::new("utf16_cols");
    let src = "const a = \"😀😀😀\"; const b = ;\n";
    let file = dir.write("emoji.js", src);
    let utf16_col = src[..src.rfind(';').unwrap()].encode_utf16().count() as u64 + 1;
    let utf8_col = src.rfind(';').unwrap() as u64 + 1;
    assert_ne!(utf16_col, utf8_col);

    let json_out = run_lyze(&["check", "--format=json", file.to_str().unwrap()]);
    assert_eq!(json_out.status.code(), Some(1));
    let json_val: serde_json::Value = serde_json::from_slice(&json_out.stdout).unwrap();
    let json_diag = &json_val.as_array().unwrap()[0];
    assert_eq!(json_diag["line"], 1, "{json_diag}");
    assert_eq!(json_diag["col"], utf16_col, "{json_diag}");

    let sarif_out = run_lyze(&["check", "--format=sarif", file.to_str().unwrap()]);
    assert_eq!(sarif_out.status.code(), Some(1));
    let sarif_val: serde_json::Value = serde_json::from_slice(&sarif_out.stdout).unwrap();
    let region = &sarif_val["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"];
    assert_eq!(region["startLine"], 1, "{region}");
    assert_eq!(region["startColumn"], utf16_col, "{region}");
}

#[test]
fn check_verify_invariants_and_dump_types_json() {
    let dir = TempDir::new("dump_types");
    let file = dir.write(
        "types.js",
        "export function double(n) { return n * 2; }\nexport const x = 42;\n",
    );

    let out = run_lyze(&[
        "check",
        "--verify-invariants",
        "--format=json",
        "--dump-types",
        file.to_str().unwrap(),
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("stdout should be valid JSON");
    let files = parsed.as_array().expect("dump-types output must be array");
    assert_eq!(files.len(), 1);
    let entry = &files[0];
    assert!(
        entry["file"].as_str().unwrap().ends_with("types.js"),
        "{entry}"
    );
    let bindings = entry["bindings"].as_array().unwrap();
    let x_binding = bindings
        .iter()
        .find(|b| b["name"] == "x")
        .expect("missing binding x");
    assert_eq!(x_binding["init_ty"], "42");
    assert_eq!(x_binding["life_ty"], "42");
    assert!(x_binding["span"].is_array());
    let exprs = entry["exprs"].as_array().unwrap();
    assert!(!exprs.is_empty());
    assert!(exprs[0]["line"].as_u64().unwrap() >= 1);
    assert!(exprs[0]["col"].as_u64().unwrap() >= 1);
    assert!(exprs[0]["span"].is_array());
    assert!(exprs[0]["ty"].is_string());
    assert_eq!(entry["diagnostics"].as_array().unwrap().len(), 0);
}

#[test]
fn cli_relative_path_and_out_of_target_dep_loading() {
    let dir = std::env::temp_dir().join(format!(
        "lyze_p5_cli_rel_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock")
            .as_nanos()
    ));
    let lib_dir = dir.join("lib");
    let app_dir = dir.join("app");
    std::fs::create_dir_all(&lib_dir).expect("mkdir lib");
    std::fs::create_dir_all(&app_dir).expect("mkdir app");

    std::fs::write(
        lib_dir.join("helper.js"),
        "export function greet(name) { return 'hi ' + name; }\n\
         UNKNOWN_DEP_GLOBAL.boom();\n",
    )
    .expect("write helper");
    std::fs::write(
        app_dir.join("main.js"),
        "import { greet } from '../lib/helper.js';\nconsole.log(greet('world'));\n",
    )
    .expect("write main");

    let parent = dir.parent().expect("temp parent");
    let rel_target = format!(
        "{}/app",
        dir.file_name().expect("dir name").to_string_lossy()
    );
    let output = Command::new(env!("CARGO_BIN_EXE_lyze"))
        .current_dir(parent)
        .args(["check", "--format", "json", &rel_target])
        .output()
        .expect("run lyze");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "expected clean exit for app/, stdout:\n{stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn cli_explain_point_file_and_html_human_and_json() {
    let dir = TempDir::new("explain_cli");
    let js_file = dir.write(
        "app.js",
        "let x = null;\nfunction init() { x = 42; }\ninit();\nif (typeof x === 'number') { x; }\n",
    );
    let target = format!("{}:4:30", js_file.to_str().unwrap());

    let human = run_lyze(&["explain", &target]);
    assert_eq!(
        human.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&human.stderr)
    );
    let h_out = String::from_utf8_lossy(&human.stdout);
    assert!(h_out.contains("flow_type:"), "{h_out}");
    assert!(h_out.contains("flow_timeline:"), "{h_out}");
    assert!(h_out.contains("epistemic:"), "{h_out}");

    let json = run_lyze(&["explain", "--format=json", &target]);
    assert_eq!(json.status.code(), Some(0));
    let j_val: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    assert_eq!(j_val["mode"], "point");
    assert!(j_val["point"]["type_anatomy"]["kind"].is_string());
    assert!(
        !j_val["point"]["flow_timeline"]
            .as_array()
            .unwrap()
            .is_empty()
    );

    let file_mode = run_lyze(&["explain", "--json", js_file.to_str().unwrap()]);
    assert_eq!(file_mode.status.code(), Some(0));
    let f_val: serde_json::Value = serde_json::from_slice(&file_mode.stdout).unwrap();
    assert_eq!(f_val["mode"], "file");
    assert!(!f_val["file_bindings"].as_array().unwrap().is_empty());
    assert!(f_val["stats"]["concrete"].as_u64().unwrap() > 0);
}

#[test]
fn cli_check_stats_human_and_json() {
    let dir = TempDir::new("check_stats");
    let js_file = dir.write("stats.js", "export const n = 10;\nexport const s = 'hi';\n");

    let human = run_lyze(&["check", "--stats", js_file.to_str().unwrap()]);
    assert_eq!(human.status.code(), Some(0));
    let h_out = String::from_utf8_lossy(&human.stdout);
    assert!(h_out.contains("epistemic: exprs="), "{h_out}");
    assert!(h_out.contains("concrete="), "{h_out}");

    let json = run_lyze(&[
        "check",
        "--stats",
        "--format=json",
        js_file.to_str().unwrap(),
    ]);
    assert_eq!(json.status.code(), Some(0));
    let val: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    assert!(val["diagnostics"].is_array());
    assert!(val["epistemic_stats"]["total_exprs"].as_u64().unwrap() > 0);
    assert!(val["epistemic_stats"]["concrete"].as_u64().unwrap() > 0);
}

#[test]
fn cli_check_human_long_line_no_panic() {
    let dir = TempDir::new("long_line");
    let mut src = String::with_capacity(36_000);
    src.push_str("const a = null; a.foo(); const pad = '");
    src.push_str(&"x".repeat(35_000));
    src.push_str("';\n");
    let js_file = dir.write("minified.js", &src);

    let human = run_lyze(&["check", "--format=human", js_file.to_str().unwrap()]);
    assert_eq!(human.status.code(), Some(1));
    let out = String::from_utf8_lossy(&human.stdout);
    assert!(out.contains("minified.js:1:"), "{out}");
    assert!(out.contains("error[nullable-access]"), "{out}");
}

#[test]
fn cli_check_skips_dist_by_default_but_checks_explicit_dist() {
    let dir = TempDir::new("skip_dist");
    dir.write("src/ok.js", "export const ok = 1;\n");
    let dist_file = dir.write("dist/bad.js", "const n = null; n.boom();\n");

    let dir_check = run_lyze(&["check", dir.path.to_str().unwrap()]);
    assert_eq!(
        dir_check.status.code(),
        Some(0),
        "expected dist/ to be skipped, stdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&dir_check.stdout),
        String::from_utf8_lossy(&dir_check.stderr)
    );

    let dist_dir = dist_file.parent().unwrap();
    let explicit_check = run_lyze(&["check", dist_dir.to_str().unwrap()]);
    assert_eq!(
        explicit_check.status.code(),
        Some(1),
        "expected explicit dist/ check to report error"
    );
}

#[test]
fn cli_sarif_includes_driver_rules() {
    let dir = TempDir::new("sarif_rules");
    let js_file = dir.write("err.js", "const n = null; n.foo();\n");

    let out = run_lyze(&["check", "--format=sarif", js_file.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let val: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let rules = val["runs"][0]["tool"]["driver"]["rules"]
        .as_array()
        .expect("rules array");
    assert!(!rules.is_empty(), "expected non-empty SARIF rules array");
    assert!(
        rules
            .iter()
            .any(|r| r["id"] == "nullable-access" && r["shortDescription"]["text"].is_string()),
        "expected nullable-access rule descriptor in {rules:?}"
    );
}
