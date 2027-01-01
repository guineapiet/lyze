use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use lsp_server::{Connection, Message, Notification, Request, RequestId, Response};
use lyze_check::{Severity, check_file};
use lyze_db::{Durability, PositionEncoding, RootDatabase, line_index};
use serde_json::{Value, json};
use url::Url;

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
            "lyze_server_test_{prefix}_{}_{nanos}_{seq}",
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

fn uri(path: &Path) -> String {
    Url::from_file_path(path).unwrap().to_string()
}

struct LspHarness {
    client: Connection,
    server_thread: Option<thread::JoinHandle<()>>,
    next_id: i32,
}

impl LspHarness {
    fn start(root: &Path, capabilities: Value) -> (Self, Value) {
        let (server_conn, client_conn) = Connection::memory();
        let server_thread = thread::spawn(move || {
            let _ = lyze_server::run_connection(server_conn);
        });

        let mut harness = Self {
            client: client_conn,
            server_thread: Some(server_thread),
            next_id: 1,
        };

        let init_resp = harness.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": uri(root),
                "capabilities": capabilities
            }),
        );
        harness.notify("initialized", json!({}));
        (harness, init_resp)
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        let id = self.next_id;
        self.next_id += 1;
        let req = Request::new(RequestId::from(id), method.to_string(), params);
        self.client.sender.send(Message::Request(req)).unwrap();
        loop {
            let msg = self
                .client
                .receiver
                .recv_timeout(Duration::from_secs(10))
                .expect("timed out waiting for LSP response");
            if let Message::Response(resp) = msg
                && resp.id == RequestId::from(id)
            {
                return match resp.response_result {
                    Ok(val) => val,
                    Err(err) => panic!("LSP error for {method}: {} ({})", err.message, err.code),
                };
            }
        }
    }

    fn send_request_raw(&mut self, id: i32, method: &str, params: Value) {
        let req = Request::new(RequestId::from(id), method.to_string(), params);
        self.client.sender.send(Message::Request(req)).unwrap();
    }

    fn recv_response(&self, expected_id: i32) -> Response {
        loop {
            let msg = self
                .client
                .receiver
                .recv_timeout(Duration::from_secs(10))
                .expect("timed out waiting for LSP response");
            if let Message::Response(resp) = msg
                && resp.id == RequestId::from(expected_id)
            {
                return resp;
            }
        }
    }

    fn recv_notification(&self, expected_method: &str) -> Notification {
        loop {
            let msg = self
                .client
                .receiver
                .recv_timeout(Duration::from_secs(10))
                .expect("timed out waiting for LSP notification");
            if let Message::Notification(notif) = msg
                && notif.method == expected_method
            {
                return notif;
            }
        }
    }

    fn notify(&self, method: &str, params: Value) {
        let notif = Notification::new(method.to_string(), params);
        self.client
            .sender
            .send(Message::Notification(notif))
            .unwrap();
    }

    fn shutdown(mut self) {
        let _ = self.request("shutdown", Value::Null);
        self.notify("exit", Value::Null);
        if let Some(handle) = self.server_thread.take() {
            handle.join().expect("server thread panicked");
        }
    }
}

fn pull_caps() -> Value {
    json!({
        "general": {
            "positionEncodings": ["utf-16", "utf-8"]
        },
        "textDocument": {
            "diagnostic": {}
        }
    })
}

fn find_pos(text: &str, needle: &str, encoding: PositionEncoding) -> Value {
    let offset =
        text.find(needle)
            .unwrap_or_else(|| panic!("needle `{needle}` not found in:\n{text}")) as u32;
    let idx = lyze_db::SourceLineIndex::new(text);
    let lc = idx.line_col(offset, encoding, text);
    json!({ "line": lc.line, "character": lc.col })
}

#[test]
fn initialize_negotiates_encoding_and_omits_formatting() {
    let dir = TempDir::new("init");

    let (h1, init1) = LspHarness::start(dir.path(), json!({}));
    let caps1 = &init1["capabilities"];
    assert_eq!(caps1["positionEncoding"], "utf-16");
    assert!(caps1.get("documentFormattingProvider").is_none());
    assert!(caps1.get("documentRangeFormattingProvider").is_none());
    h1.shutdown();

    let (h2, init2) = LspHarness::start(
        dir.path(),
        json!({
            "general": { "positionEncodings": ["utf-8", "utf-16"] }
        }),
    );
    let caps2 = &init2["capabilities"];
    assert_eq!(caps2["positionEncoding"], "utf-8");
    assert!(caps2.get("documentFormattingProvider").is_none());
    assert!(caps2.get("documentRangeFormattingProvider").is_none());
    h2.shutdown();
}

#[test]
fn signature_help_capability_response_and_jsdoc_hover() {
    let dir = TempDir::new("sighelp_jsdoc");
    let js_text = concat!(
        "/",
        "**\n",
        " * Adds two numbers.\n",
        " * @param {number} a\n",
        " * @param {number} b\n",
        " * @returns {number}\n",
        " * @deprecated Use sum\n",
        " *",
        "/\n",
        "function add(a, b) { return a + b; }\n",
        "add(1, );\n",
    );
    let js_path = dir.write("sig.js", js_text);

    let (mut h, init) = LspHarness::start(dir.path(), pull_caps());
    let triggers = init["capabilities"]["signatureHelpProvider"]["triggerCharacters"]
        .as_array()
        .expect("missing signatureHelpProvider.triggerCharacters");
    assert!(triggers.iter().any(|v| v == "("), "{triggers:?}");
    assert!(triggers.iter().any(|v| v == ","), "{triggers:?}");

    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri(&js_path),
                "languageId": "javascript",
                "version": 1,
                "text": js_text
            }
        }),
    );

    let sig_pos = find_pos(js_text, ");", PositionEncoding::Utf16);
    let sig_help = h.request(
        "textDocument/signatureHelp",
        json!({
            "textDocument": { "uri": uri(&js_path) },
            "position": sig_pos
        }),
    );
    assert_eq!(sig_help["activeParameter"], 1, "{sig_help}");
    assert_eq!(
        sig_help["signatures"][0]["label"], "(a: number, b: number) => number",
        "{sig_help}"
    );
    assert!(
        sig_help["signatures"][0]["documentation"]["value"]
            .as_str()
            .is_some_and(|s| s.contains("Adds two numbers.")),
        "{sig_help}"
    );

    let hover_pos = find_pos(js_text, "add(a", PositionEncoding::Utf16);
    let hover = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri(&js_path) },
            "position": hover_pos
        }),
    );
    let hover_val = hover["contents"]["value"].as_str().unwrap_or("");
    assert!(hover_val.contains("Adds two numbers."), "{hover}");
    assert!(hover_val.contains("**Deprecated:** Use sum"), "{hover}");

    h.shutdown();
}

#[test]
fn e2e_js_and_html_features() {
    let dir = TempDir::new("e2e");
    let helper_js = "export function greet(name) {\n  return name.toUpperCase();\n}\n";
    let helper_path = dir.write("helper.js", helper_js);

    let app_js = "export const count = 42;\nexport function useCount() { return count; }\nconsole.log(missingName);\n";
    let app_path = dir.write("app.js", app_js);

    let html_text = concat!(
        "<!doctype html>\n",
        "<html>\n",
        "<body>\n",
        "<div>hello</div>\n",
        "<script type=\"importmap\">\n",
        "{ \"imports\": { \"helper\": \"./helper.js\" } }\n",
        "</script>\n",
        "<script src=\"./helper.js\"></script>\n",
        "<script type=\"module\">\n",
        "const answer = 123;\n",
        "console.log(answer);\n",
        "</script>\n",
        "</body>\n",
        "</html>\n",
    );
    let html_path = dir.write("index.html", html_text);

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());

    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri(&app_path),
                "languageId": "javascript",
                "version": 1,
                "text": app_js
            }
        }),
    );

    let diag1 = h.request(
        "textDocument/diagnostic",
        json!({
            "textDocument": { "uri": uri(&app_path) }
        }),
    );
    assert_eq!(diag1["kind"], "full");
    let result_id = diag1["resultId"]
        .as_str()
        .expect("missing resultId")
        .to_string();
    let items = diag1["items"].as_array().expect("items must be array");
    assert!(!items.is_empty(), "expected syntax diagnostic in app.js");
    assert_eq!(items[0]["source"], "lyze");

    let diag2 = h.request(
        "textDocument/diagnostic",
        json!({
            "textDocument": { "uri": uri(&app_path) },
            "previousResultId": result_id
        }),
    );
    assert_eq!(diag2["kind"], "unchanged");
    assert_eq!(diag2["resultId"], result_id);

    let hover_js = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri(&app_path) },
            "position": find_pos(app_js, "count", PositionEncoding::Utf16)
        }),
    );
    let hover_val = hover_js["contents"]["value"].as_str().unwrap_or("");
    assert!(hover_val.contains("count"), "{hover_js}");

    let hints_js = h.request(
        "textDocument/inlayHint",
        json!({
            "textDocument": { "uri": uri(&app_path) },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 3, "character": 0 }
            }
        }),
    );
    let hints_arr = hints_js.as_array().unwrap();
    assert!(
        hints_arr.iter().any(|x| x["label"]
            .as_str()
            .is_some_and(|l| l.contains("42") || l.contains("number"))),
        "{hints_js}"
    );

    let refs = h.request(
        "textDocument/references",
        json!({
            "textDocument": { "uri": uri(&app_path) },
            "position": find_pos(app_js, "count", PositionEncoding::Utf16),
            "context": { "includeDeclaration": true }
        }),
    );
    assert!(refs.as_array().unwrap().len() >= 2, "{refs}");

    let syms = h.request(
        "textDocument/documentSymbol",
        json!({
            "textDocument": { "uri": uri(&app_path) }
        }),
    );
    assert!(
        syms.as_array()
            .unwrap()
            .iter()
            .any(|s| s["name"] == "useCount"),
        "{syms}"
    );

    let hover_markup = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri(&html_path) },
            "position": find_pos(html_text, "hello", PositionEncoding::Utf16)
        }),
    );
    assert!(
        hover_markup.is_null(),
        "expected null hover on HTML markup: {hover_markup}"
    );

    let hover_script = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri(&html_path) },
            "position": find_pos(html_text, "answer", PositionEncoding::Utf16)
        }),
    );
    assert!(
        hover_script["contents"]["value"]
            .as_str()
            .is_some_and(|v| v.contains("answer")),
        "{hover_script}"
    );

    let src_needle = "<script src=\"./helper.js\">";
    let src_offset = html_text.find(src_needle).unwrap() + "<script src=\"".len() + 2;
    let html_idx = lyze_db::SourceLineIndex::new(html_text);
    let src_lc = html_idx.line_col(src_offset as u32, PositionEncoding::Utf16, html_text);
    let src_pos = json!({ "line": src_lc.line, "character": src_lc.col });

    let hover_src = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri(&html_path) },
            "position": src_pos
        }),
    );
    assert!(
        hover_src["contents"]["value"]
            .as_str()
            .is_some_and(|v| v.contains("helper.js")),
        "{hover_src}"
    );

    let def_src = h.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": uri(&html_path) },
            "position": src_pos
        }),
    );
    assert_eq!(def_src["uri"], uri(&helper_path), "{def_src}");

    let imap_needle = "\"helper\": \"./helper.js\"";
    let imap_offset = html_text.find(imap_needle).unwrap() + "\"helper\": \"".len() + 2;
    let imap_lc = html_idx.line_col(imap_offset as u32, PositionEncoding::Utf16, html_text);
    let def_imap = h.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": uri(&html_path) },
            "position": { "line": imap_lc.line, "character": imap_lc.col }
        }),
    );
    assert_eq!(def_imap["uri"], uri(&helper_path), "{def_imap}");

    let hints_html = h.request(
        "textDocument/inlayHint",
        json!({
            "textDocument": { "uri": uri(&html_path) },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 14, "character": 0 }
            }
        }),
    );
    assert!(
        hints_html.as_array().unwrap().iter().any(|x| x["label"]
            .as_str()
            .is_some_and(|l| l.contains("123") || l.contains("number"))),
        "{hints_html}"
    );

    let comp_text = "const el = { name: 'a', count: 1 };\nel.";
    let comp_path = dir.write("comp.js", comp_text);
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri(&comp_path),
                "languageId": "javascript",
                "version": 1,
                "text": comp_text
            }
        }),
    );
    let comp = h.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": uri(&comp_path) },
            "position": { "line": 1, "character": 3 }
        }),
    );
    let comp_items = comp.as_array().expect("completion items array");
    assert!(comp_items.iter().any(|i| i["label"] == "name"), "{comp}");
    assert!(comp_items.iter().any(|i| i["label"] == "count"), "{comp}");

    h.shutdown();
}

#[test]
fn incremental_did_change_utf16_emoji_and_crlf() {
    let dir = TempDir::new("utf16_crlf");
    let initial = "const a = \"😀\";\r\nconst b = 1;\r\n";
    let file_path = dir.write("emoji.js", initial);

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri(&file_path),
                "languageId": "javascript",
                "version": 1,
                "text": initial
            }
        }),
    );

    let start_col = "const a = \"😀".encode_utf16().count() as u32;
    let end_col = start_col + 1;
    h.notify(
        "textDocument/didChange",
        json!({
            "textDocument": {
                "uri": uri(&file_path),
                "version": 2
            },
            "contentChanges": [{
                "range": {
                    "start": { "line": 0, "character": start_col },
                    "end": { "line": 0, "character": end_col }
                },
                "text": "\";\r\nconst broken = ;//"
            }]
        }),
    );

    let diag = h.request(
        "textDocument/diagnostic",
        json!({
            "textDocument": { "uri": uri(&file_path) }
        }),
    );
    let items = diag["items"].as_array().unwrap();
    assert!(
        !items.is_empty(),
        "expected diagnostic after incremental edit: {diag}"
    );
    assert_eq!(items[0]["source"], "lyze");

    h.shutdown();
}

#[test]
fn push_diagnostics_fallback_when_client_lacks_pull() {
    let dir = TempDir::new("push_diags");
    let bad = "const x = ;\n";
    let file_path = dir.write("bad.js", bad);

    let (h, _) = LspHarness::start(dir.path(), json!({}));
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri(&file_path),
                "languageId": "javascript",
                "version": 1,
                "text": bad
            }
        }),
    );

    let notif = h.recv_notification("textDocument/publishDiagnostics");
    assert_eq!(notif.params["uri"], uri(&file_path));
    let diags = notif.params["diagnostics"].as_array().unwrap();
    assert!(!diags.is_empty());
    assert_eq!(diags[0]["source"], "lyze");

    h.shutdown();
}

#[test]
fn cancel_request_returns_cancelled_or_valid_response() {
    let dir = TempDir::new("cancel");
    let text = "export const value = 1;\n";
    let file_path = dir.write("file.js", text);

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri(&file_path),
                "languageId": "javascript",
                "version": 1,
                "text": text
            }
        }),
    );

    h.send_request_raw(
        99,
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": uri(&file_path) } }),
    );
    h.notify("$/cancelRequest", json!({ "id": 99 }));

    let resp = h.recv_response(99);
    match resp.response_result {
        Ok(_) => {}
        Err(err) => assert_eq!(err.code, -32800, "unexpected error: {err:?}"),
    }

    h.shutdown();
}

#[test]
fn cli_lsp_diagnostic_parity_js_and_html() {
    let dir = TempDir::new("parity");
    let js_text = "let x = 1;\nlet x = 2;\nexport function f() {\n  const unused = x;\n}\n";
    let html_text = "<!doctype html>\n<div>text</div>\n<script>\nconst a = 1;\n</script>\n<script>\nconst a = 2;\nconsole.log(missingVar);\n</script>\n<script type=\"importmap\">\n{ \"imports\": { \"pkg\": } }\n</script>\n";
    let js_path = dir.write("parity.js", js_text);
    let html_path = dir.write("parity.html", html_text);

    let mut db = RootDatabase::new();
    db.set_workspace_root(dir.path());
    let js_file = db
        .set_file_from_path(&js_path, js_text, Durability::LOW)
        .unwrap();
    let html_file = db
        .set_file_from_path(&html_path, html_text, Durability::LOW)
        .unwrap();

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());

    for (path, file, text) in [
        (&js_path, js_file, js_text),
        (&html_path, html_file, html_text),
    ] {
        let cli_diags = check_file(&db, file);
        let idx = line_index(&db, file);
        let cli_norm: Vec<(String, u32, String, u32, u32, u32, u32)> = cli_diags
            .iter()
            .map(|d| {
                let s = idx.line_col(d.span.start, PositionEncoding::Utf16, text);
                let e = idx.line_col(d.span.end, PositionEncoding::Utf16, text);
                let sev = match d.severity {
                    Severity::Error => 1,
                    Severity::Warning => 2,
                };
                (
                    d.code.to_string(),
                    sev,
                    d.message.clone(),
                    s.line,
                    s.col,
                    e.line,
                    e.col,
                )
            })
            .collect();

        let lsp_report = h.request(
            "textDocument/diagnostic",
            json!({ "textDocument": { "uri": uri(path) } }),
        );
        let lsp_items = lsp_report["items"].as_array().unwrap();
        let lsp_norm: Vec<(String, u32, String, u32, u32, u32, u32)> = lsp_items
            .iter()
            .map(|d| {
                (
                    d["code"].as_str().unwrap().to_string(),
                    d["severity"].as_u64().unwrap() as u32,
                    d["message"].as_str().unwrap().to_string(),
                    d["range"]["start"]["line"].as_u64().unwrap() as u32,
                    d["range"]["start"]["character"].as_u64().unwrap() as u32,
                    d["range"]["end"]["line"].as_u64().unwrap() as u32,
                    d["range"]["end"]["character"].as_u64().unwrap() as u32,
                )
            })
            .collect();

        assert_eq!(cli_norm, lsp_norm, "parity mismatch for {}", path.display());
    }

    h.shutdown();
}

#[test]
fn did_close_unsaved_file_removes_from_db_and_clears_diagnostics() {
    let dir = TempDir::new("close_unsaved");
    let unsaved_path = dir.path().join("unsaved.js");
    let unsaved_uri = uri(&unsaved_path);

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": unsaved_uri,
                "languageId": "javascript",
                "version": 1,
                "text": "const broken = ;\n"
            }
        }),
    );

    let diag_open = h.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": unsaved_uri } }),
    );
    assert!(
        !diag_open["items"].as_array().unwrap().is_empty(),
        "expected diagnostic while unsaved file is open: {diag_open}"
    );

    h.notify(
        "textDocument/didClose",
        json!({
            "textDocument": { "uri": unsaved_uri }
        }),
    );

    let cleared = h.recv_notification("textDocument/publishDiagnostics");
    assert_eq!(cleared.params["uri"], unsaved_uri);
    assert!(
        cleared.params["diagnostics"].as_array().unwrap().is_empty(),
        "expected empty diagnostics after closing unsaved file: {}",
        cleared.params
    );

    let diag_closed = h.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": unsaved_uri } }),
    );
    assert!(
        diag_closed["items"].as_array().unwrap().is_empty(),
        "expected no stale diagnostics after closing unsaved file: {diag_closed}"
    );

    h.shutdown();
}

#[test]
fn did_change_watched_files_deletion_removes_file() {
    let dir = TempDir::new("watched_delete");
    let file_path = dir.write("gone.js", "const broken = ;\n");
    let file_uri = uri(&file_path);

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());

    let diag_before = h.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": file_uri } }),
    );
    assert!(
        !diag_before["items"].as_array().unwrap().is_empty(),
        "expected diagnostic before deletion: {diag_before}"
    );

    fs::remove_file(&file_path).unwrap();
    h.notify(
        "workspace/didChangeWatchedFiles",
        json!({
            "changes": [{
                "uri": file_uri,
                "type": 3
            }]
        }),
    );

    let diag_after = h.request(
        "textDocument/diagnostic",
        json!({ "textDocument": { "uri": file_uri } }),
    );
    assert!(
        diag_after["items"].as_array().unwrap().is_empty(),
        "expected empty diagnostics after watched file deletion: {diag_after}"
    );

    h.shutdown();
}

#[test]
fn lsp_definition_and_hover_range_error_in_html() {
    let dir = TempDir::new("stdlib_range_error");
    let html_path = dir.write(
        "index.html",
        "<!doctype html><html><body><script type=\"module\">\nthrow new RangeError('bad');\n</script></body></html>\n",
    );
    let html_uri = uri(&html_path);

    let (mut h, _) = LspHarness::start(dir.path(), pull_caps());
    let text = fs::read_to_string(&html_path).unwrap();
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": html_uri,
                "languageId": "html",
                "version": 1,
                "text": text
            }
        }),
    );

    let def = h.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": html_uri },
            "position": { "line": 1, "character": 12 }
        }),
    );
    let def_uri = def["uri"]
        .as_str()
        .expect("expected file:// uri in definition");
    assert!(
        def_uri.starts_with("file://"),
        "expected file:// uri, got: {def_uri}"
    );
    let line = def["range"]["start"]["line"]
        .as_u64()
        .expect("expected line number in definition");
    assert!(
        line > 0,
        "expected non-zero exact line number inside cached .d.ts, got: {def}"
    );

    let hover = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": html_uri },
            "position": { "line": 1, "character": 12 }
        }),
    );
    let hover_val = hover["contents"]["value"]
        .as_str()
        .expect("expected hover contents value");
    assert!(
        hover_val.contains("RangeError"),
        "expected RangeError in hover, got: {hover_val}"
    );
    assert!(
        hover_val.contains("developer.mozilla.org"),
        "expected MDN link in hover, got: {hover_val}"
    );

    h.shutdown();
}

#[test]
fn wave_d7_lsp_code_action_class_hover_and_member_sighelp() {
    let dir = TempDir::new("wave_d7");
    let dungeon_src = r#"export class Dungeon {
    /** Find a path */
    findPath(startX, startY) {
        return startX + startY;
    }
}
"#;
    let main_src = r#"import { Dungeon } from "./dungeon.js";
const state = { dungeon: new Dungeon() };
state.dungeon.findPath(1, 2);
const obj = { start: 1 };
console.log(obj.strt);
"#;
    let html_src = "<html><body><script type=\"module\">\nconst obj = { start: 1 };\nconsole.log(obj.strt);\n</script></body></html>";

    let dungeon_path = dir.write("dungeon.js", dungeon_src);
    let main_path = dir.write("main.js", main_src);
    let html_path = dir.write("index.html", html_src);
    let dungeon_uri = uri(&dungeon_path);
    let main_uri = uri(&main_path);
    let html_uri = uri(&html_path);

    let (mut h, init_resp) = LspHarness::start(dir.path(), json!({}));
    assert!(
        init_resp["capabilities"]["codeActionProvider"].is_object(),
        "expected codeActionProvider in capabilities: {init_resp}"
    );
    assert!(
        init_resp["capabilities"]["documentFormattingProvider"].is_null(),
        "formatting must not be advertised: {init_resp}"
    );

    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": dungeon_uri,
                "languageId": "javascript",
                "version": 1,
                "text": dungeon_src
            }
        }),
    );
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": main_uri,
                "languageId": "javascript",
                "version": 1,
                "text": main_src
            }
        }),
    );
    h.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": html_uri,
                "languageId": "html",
                "version": 1,
                "text": html_src
            }
        }),
    );

    let hover = h.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": dungeon_uri },
            "position": { "line": 2, "character": 6 }
        }),
    );
    let hover_val = hover["contents"]["value"]
        .as_str()
        .expect("expected hover on class method");
    assert!(
        hover_val.contains("(method) Dungeon.findPath"),
        "got: {hover_val}"
    );

    let sig = h.request(
        "textDocument/signatureHelp",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": 2, "character": 23 }
        }),
    );
    let sig_label = sig["signatures"][0]["label"]
        .as_str()
        .expect("expected signatureHelp label");
    assert!(
        sig_label.contains("startX") && sig_label.contains("startY"),
        "got: {sig_label}"
    );

    let js_actions = h.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": main_uri },
            "range": {
                "start": { "line": 4, "character": 12 },
                "end": { "line": 4, "character": 20 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    let arr = js_actions
        .as_array()
        .expect("expected array of code actions");
    assert!(
        arr.iter().any(|a| a["title"] == "Replace with `start`"),
        "got: {js_actions}"
    );

    let html_actions = h.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": html_uri },
            "range": {
                "start": { "line": 2, "character": 12 },
                "end": { "line": 2, "character": 20 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    let html_arr = html_actions
        .as_array()
        .expect("expected array of html code actions");
    assert!(
        html_arr
            .iter()
            .any(|a| a["title"] == "Replace with `start`"),
        "got: {html_actions}"
    );

    let markup_actions = h.request(
        "textDocument/codeAction",
        json!({
            "textDocument": { "uri": html_uri },
            "range": {
                "start": { "line": 0, "character": 0 },
                "end": { "line": 0, "character": 5 }
            },
            "context": { "diagnostics": [] }
        }),
    );
    assert_eq!(markup_actions, json!([]));

    h.shutdown();
}

#[test]
fn lsp_push_diagnostics_alongside_pull_and_rename() {
    let (client, server) = Connection::memory();
    let handle = thread::spawn(move || lyze_server::run_connection(server).unwrap());

    let init_req = Request::new(
        RequestId::from(1),
        "initialize".to_string(),
        json!({
            "capabilities": {
                "textDocument": {
                    "diagnostic": {}
                }
            }
        }),
    );
    client.sender.send(Message::Request(init_req)).unwrap();
    let init_resp = match client.receiver.recv().unwrap() {
        Message::Response(r) => r,
        other => panic!("expected initialize response, got {other:?}"),
    };
    let init_val = match init_resp.response_result {
        Ok(v) => v,
        other => panic!("expected init result, got {other:?}"),
    };
    let caps: Value = init_val["capabilities"].clone();
    assert_eq!(caps["renameProvider"]["prepareProvider"], json!(true));
    assert!(caps["diagnosticProvider"].is_object());

    client
        .sender
        .send(Message::Notification(Notification::new(
            "initialized".to_string(),
            json!({}),
        )))
        .unwrap();

    let uri = "file:///proj/push_test.js";
    client
        .sender
        .send(Message::Notification(Notification::new(
            "textDocument/didOpen".to_string(),
            json!({
                "textDocument": {
                    "uri": uri,
                    "languageId": "javascript",
                    "version": 1,
                    "text": "const n = 42;\nn.toUpperCase();\n"
                }
            }),
        )))
        .unwrap();

    let pub1 = match client.receiver.recv().unwrap() {
        Message::Notification(n) if n.method == "textDocument/publishDiagnostics" => n,
        other => panic!("expected publishDiagnostics on didOpen, got {other:?}"),
    };
    assert_eq!(pub1.params["version"], json!(1));
    assert!(!pub1.params["diagnostics"].as_array().unwrap().is_empty());

    let rename_req = Request::new(
        RequestId::from(2),
        "textDocument/rename".to_string(),
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": 0, "character": 6 },
            "newName": "num"
        }),
    );
    client.sender.send(Message::Request(rename_req)).unwrap();
    let rename_resp = match client.receiver.recv().unwrap() {
        Message::Response(r) => r,
        other => panic!("expected rename response, got {other:?}"),
    };
    let rename_val = match rename_resp.response_result {
        Ok(v) => v,
        other => panic!("expected rename result, got {other:?}"),
    };
    let edits = rename_val["changes"][uri].as_array().unwrap().clone();
    assert_eq!(edits.len(), 2);

    let short_uri = "file:///proj/short.js";
    client
        .sender
        .send(Message::Notification(Notification::new(
            "textDocument/didOpen".to_string(),
            json!({
                "textDocument": {
                    "uri": short_uri,
                    "languageId": "javascript",
                    "version": 1,
                    "text": "export function make(foo) { const obj = { foo }; const { foo: bar } = obj; return { foo, bar }; }\n"
                }
            }),
        )))
        .unwrap();
    let _ = client.receiver.recv().unwrap();
    let short_rename_req = Request::new(
        RequestId::from(4),
        "textDocument/rename".to_string(),
        json!({
            "textDocument": { "uri": short_uri },
            "position": { "line": 0, "character": 21 },
            "newName": "value"
        }),
    );
    client
        .sender
        .send(Message::Request(short_rename_req))
        .unwrap();
    let short_rename_resp = match client.receiver.recv().unwrap() {
        Message::Response(r) => r,
        other => panic!("expected rename response, got {other:?}"),
    };
    let short_val = match short_rename_resp.response_result {
        Ok(v) => v,
        other => panic!("expected rename result, got {other:?}"),
    };
    let short_edits = short_val["changes"][short_uri].as_array().unwrap();
    assert!(
        short_edits
            .iter()
            .any(|e| e["newText"] == json!("foo: value")),
        "expected shorthand expansion edit, got {short_edits:?}"
    );

    client
        .sender
        .send(Message::Notification(Notification::new(
            "textDocument/didClose".to_string(),
            json!({
                "textDocument": { "uri": uri }
            }),
        )))
        .unwrap();

    let pub_close = match client.receiver.recv().unwrap() {
        Message::Notification(n) if n.method == "textDocument/publishDiagnostics" => n,
        other => panic!("expected publishDiagnostics clear on didClose, got {other:?}"),
    };
    assert_eq!(pub_close.params["diagnostics"], json!([]));

    let shutdown = Request::new(RequestId::from(3), "shutdown".to_string(), Value::Null);
    client.sender.send(Message::Request(shutdown)).unwrap();
    let _ = client.receiver.recv().unwrap();
    client
        .sender
        .send(Message::Notification(Notification::new(
            "exit".to_string(),
            Value::Null,
        )))
        .unwrap();
    handle.join().unwrap();
}
