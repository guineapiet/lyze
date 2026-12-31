#!/usr/bin/env python3
"""Stateful Incremental `lyze lsp` <-> Cold `lyze check` Equivalence Fuzzer.

Milestone D2: Spawns `lyze lsp` once per episode on a temporary 5-file workspace:
  - `base.js`    (exports typed/guarded `divide`, `add`, `class Session`)
  - `mid.js`     (imports from `./base.js`, re-exports/wraps, optional `./missing_mod.js`)
  - `cyc_a.js`   (mutually importing cycle with `cyc_b.js`)
  - `cyc_b.js`   (mutually importing cycle with `cyc_a.js`)
  - `index.html` (`<script type="importmap">`, classic `<script>`, `<script type="module">`)

Executes randomized edit sequences across 6 mutation operators:
  1. Body-only edit (full-doc & incremental UTF-16 range edits, incl. emoji 🚀)
  2. Signature-changing edit (return type, throw RangeError, param guard)
  3. Cycle mutation (add/remove cross-imports between cyc_a.js and cyc_b.js)
  4. Importmap / HTML <script> edit in index.html
  5. Creating previously missing module `missing_mod.js` on disk + watchedFiles + didOpen
  6. Closing a dirty buffer (`textDocument/didClose`) to verify revert-to-disk / removal

Every 3 steps and at episode end:
  - Queries `textDocument/diagnostic` (pull diagnostics) for every open file.
  - Mirrors exact effective state (open buffers over disk; closed files from disk).
  - Runs cold `lyze check --verify-invariants --format=json <mirror_dir>`.
  - Asserts exact per-file diagnostic set equality:
      (severity, code, start_line, start_col, end_line, end_col)
  - Runs `textDocument/hover` and `textDocument/completion` smoke checks on open .js/.html.
"""

from __future__ import annotations

import argparse
import collections
import dataclasses
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
import urllib.parse
from typing import Any, Dict, List, Optional, Set, Tuple


# ---------------------------------------------------------------------------
# URI & UTF-16 position helpers
# ---------------------------------------------------------------------------

def path_to_uri(path: str) -> str:
    norm = os.path.abspath(path).replace("\\", "/")
    return "file://" + urllib.parse.quote(norm, safe="/:@!$&'()*+,;=-._~")


def uri_to_path(uri: str) -> str:
    parsed = urllib.parse.urlparse(uri)
    if parsed.scheme != "file":
        return uri
    return os.path.abspath(urllib.parse.unquote(parsed.path))


def byte_offset_to_utf16_pos(text: str, byte_offset: int) -> Tuple[int, int]:
    """Convert a UTF-8 byte offset in `text` to 0-based (line, utf16_col)."""
    raw = text.encode("utf-8")
    clamped = max(0, min(byte_offset, len(raw)))
    prefix = raw[:clamped].decode("utf-8", errors="ignore")
    line = prefix.count("\n")
    last_nl = prefix.rfind("\n")
    line_text = prefix if last_nl == -1 else prefix[last_nl + 1:]
    utf16_col = len(line_text.encode("utf-16-le")) // 2
    return (line, utf16_col)


def char_range_to_lsp_range(text: str, start_idx: int, end_idx: int) -> Dict[str, Dict[str, int]]:
    s_bytes = len(text[:start_idx].encode("utf-8"))
    e_bytes = len(text[:end_idx].encode("utf-8"))
    sl, sc = byte_offset_to_utf16_pos(text, s_bytes)
    el, ec = byte_offset_to_utf16_pos(text, e_bytes)
    return {
        "start": {"line": sl, "character": sc},
        "end": {"line": el, "character": ec},
    }


def make_incremental_change(old_text: str, new_text: str) -> Dict[str, Any]:
    """Compute a minimal single-range UTF-16 incremental TextDocumentContentChangeEvent."""
    if old_text == new_text:
        return {"text": new_text}
    min_len = min(len(old_text), len(new_text))
    prefix = 0
    while prefix < min_len and old_text[prefix] == new_text[prefix]:
        prefix += 1
    old_suffix = len(old_text)
    new_suffix = len(new_text)
    while (
        old_suffix > prefix
        and new_suffix > prefix
        and old_text[old_suffix - 1] == new_text[new_suffix - 1]
    ):
        old_suffix -= 1
        new_suffix -= 1
    return {
        "range": char_range_to_lsp_range(old_text, prefix, old_suffix),
        "text": new_text[prefix:new_suffix],
    }


# ---------------------------------------------------------------------------
# Stdio JSON-RPC 2.0 LSP Client
# ---------------------------------------------------------------------------

class LspProtocolError(RuntimeError):
    pass


class LspClient:
    def __init__(self, lyze_bin: str, root_dir: str) -> None:
        self.lyze_bin = lyze_bin
        self.root_dir = os.path.abspath(root_dir)
        self.proc = subprocess.Popen(
            [lyze_bin, "lsp"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )
        self._buf = bytearray()
        self._next_id = 1
        self.versions: Dict[str, int] = {}
        self.published: Dict[str, List[Dict[str, Any]]] = {}

    def _send(self, msg: Dict[str, Any]) -> None:
        if self.proc.poll() is not None:
            stderr = self._read_stderr()
            raise LspProtocolError(
                f"lyze lsp exited prematurely with code {self.proc.returncode}: {stderr}"
            )
        body = json.dumps(msg, separators=(",", ":")).encode("utf-8")
        header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        assert self.proc.stdin is not None
        try:
            self.proc.stdin.write(header + body)
            self.proc.stdin.flush()
        except BrokenPipeError as exc:
            stderr = self._read_stderr()
            raise LspProtocolError(
                f"broken pipe sending {msg.get('method')}: {stderr}"
            ) from exc

    def _read_exact(self, n: int) -> bytes:
        assert self.proc.stdout is not None
        while len(self._buf) < n:
            chunk = self.proc.stdout.read(max(4096, n - len(self._buf)))
            if not chunk:
                stderr = self._read_stderr()
                raise LspProtocolError(
                    f"unexpected EOF from lyze lsp (rc={self.proc.poll()}): {stderr}"
                )
            self._buf.extend(chunk)
        out = bytes(self._buf[:n])
        del self._buf[:n]
        return out

    def _recv_message(self) -> Dict[str, Any]:
        assert self.proc.stdout is not None
        header_end = -1
        while header_end == -1:
            header_end = self._buf.find(b"\r\n\r\n")
            if header_end == -1:
                chunk = self.proc.stdout.read(4096)
                if not chunk:
                    stderr = self._read_stderr()
                    raise LspProtocolError(
                        f"unexpected EOF reading LSP header (rc={self.proc.poll()}): {stderr}"
                    )
                self._buf.extend(chunk)
        header_bytes = bytes(self._buf[:header_end])
        del self._buf[:header_end + 4]

        content_length: Optional[int] = None
        for line in header_bytes.decode("ascii", errors="replace").split("\r\n"):
            if line.lower().startswith("content-length:"):
                content_length = int(line.split(":", 1)[1].strip())
        if content_length is None:
            raise LspProtocolError(f"missing Content-Length in header: {header_bytes!r}")

        body = self._read_exact(content_length)
        return json.loads(body.decode("utf-8"))

    def _read_stderr(self) -> str:
        if self.proc.stderr is None:
            return ""
        try:
            if self.proc.poll() is not None:
                return self.proc.stderr.read().decode("utf-8", errors="replace")[:2000]
        except Exception:
            pass
        return ""

    def request(self, method: str, params: Any) -> Any:
        req_id = self._next_id
        self._next_id += 1
        self._send({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": method,
            "params": params,
        })
        while True:
            msg = self._recv_message()
            if msg.get("id") == req_id:
                if "error" in msg:
                    raise LspProtocolError(
                        f"LSP error for {method}: {msg['error']}"
                    )
                return msg.get("result")
            if msg.get("method") == "textDocument/publishDiagnostics":
                p = msg.get("params", {})
                uri = p.get("uri")
                if uri:
                    self.published[uri_to_path(uri)] = p.get("diagnostics", [])

    def notify(self, method: str, params: Any = None) -> None:
        msg: Dict[str, Any] = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            msg["params"] = params
        self._send(msg)

    def initialize(self) -> Any:
        root_uri = path_to_uri(self.root_dir)
        result = self.request("initialize", {
            "processId": os.getpid(),
            "rootUri": root_uri,
            "workspaceFolders": [{"uri": root_uri, "name": "fuzz"}],
            "capabilities": {
                "general": {
                    "positionEncodings": ["utf-16"],
                },
                "textDocument": {
                    "diagnostic": {
                        "dynamicRegistration": False,
                        "relatedDocumentSupport": False,
                    },
                    "hover": {"contentFormat": ["markdown", "plaintext"]},
                    "completion": {"completionItem": {"snippetSupport": False}},
                },
                "workspace": {
                    "didChangeWatchedFiles": {"dynamicRegistration": False},
                },
            },
        })
        self.notify("initialized", {})
        return result

    def did_open(self, path: str, text: str) -> None:
        abs_path = os.path.abspath(path)
        lang = "html" if abs_path.endswith((".html", ".htm")) else "javascript"
        self.versions[abs_path] = 1
        self.notify("textDocument/didOpen", {
            "textDocument": {
                "uri": path_to_uri(abs_path),
                "languageId": lang,
                "version": 1,
                "text": text,
            }
        })

    def did_change(
        self,
        path: str,
        old_text: str,
        new_text: str,
        incremental: bool,
    ) -> None:
        abs_path = os.path.abspath(path)
        ver = self.versions.get(abs_path, 1) + 1
        self.versions[abs_path] = ver
        change = (
            make_incremental_change(old_text, new_text)
            if incremental
            else {"text": new_text}
        )
        self.notify("textDocument/didChange", {
            "textDocument": {
                "uri": path_to_uri(abs_path),
                "version": ver,
            },
            "contentChanges": [change],
        })

    def did_close(self, path: str) -> None:
        abs_path = os.path.abspath(path)
        self.versions.pop(abs_path, None)
        self.notify("textDocument/didClose", {
            "textDocument": {
                "uri": path_to_uri(abs_path),
            }
        })

    def did_change_watched_files(self, changes: List[Tuple[str, int]]) -> None:
        """changes: list of (path, FileChangeType) where 1=Created, 2=Changed, 3=Deleted."""
        self.notify("workspace/didChangeWatchedFiles", {
            "changes": [
                {"uri": path_to_uri(p), "type": kind}
                for p, kind in changes
            ]
        })

    def pull_diagnostics(self, path: str) -> List[Dict[str, Any]]:
        abs_path = os.path.abspath(path)
        res = self.request("textDocument/diagnostic", {
            "textDocument": {"uri": path_to_uri(abs_path)},
        })
        if not isinstance(res, dict):
            raise LspProtocolError(f"unexpected diagnostic report for {path}: {res!r}")
        if res.get("kind") == "full":
            return res.get("items", [])
        raise LspProtocolError(f"expected full diagnostic report without previousResultId, got: {res!r}")

    def hover(self, path: str, line: int, character: int) -> Any:
        return self.request("textDocument/hover", {
            "textDocument": {"uri": path_to_uri(path)},
            "position": {"line": line, "character": character},
        })

    def completion(self, path: str, line: int, character: int) -> Any:
        return self.request("textDocument/completion", {
            "textDocument": {"uri": path_to_uri(path)},
            "position": {"line": line, "character": character},
        })

    def signature_help(self, path: str, line: int, character: int) -> Any:
        return self.request("textDocument/signatureHelp", {
            "textDocument": {"uri": path_to_uri(path)},
            "position": {"line": line, "character": character},
        })

    def definition(self, path: str, line: int, character: int) -> Any:
        return self.request("textDocument/definition", {
            "textDocument": {"uri": path_to_uri(path)},
            "position": {"line": line, "character": character},
        })

    def references(self, path: str, line: int, character: int) -> Any:
        return self.request("textDocument/references", {
            "textDocument": {"uri": path_to_uri(path)},
            "position": {"line": line, "character": character},
            "context": {"includeDeclaration": True},
        })

    def document_symbol(self, path: str) -> Any:
        return self.request("textDocument/documentSymbol", {
            "textDocument": {"uri": path_to_uri(path)},
        })

    def inlay_hint(self, path: str, line_count: int) -> Any:
        return self.request("textDocument/inlayHint", {
            "textDocument": {"uri": path_to_uri(path)},
            "range": {
                "start": {"line": 0, "character": 0},
                "end": {"line": max(0, line_count), "character": 0},
            },
        })

    def code_action(self, path: str, line_count: int) -> Any:
        return self.request("textDocument/codeAction", {
            "textDocument": {"uri": path_to_uri(path)},
            "range": {
                "start": {"line": 0, "character": 0},
                "end": {"line": max(0, line_count), "character": 0},
            },
            "context": {"diagnostics": []},
        })

    def shutdown(self) -> None:
        try:
            if self.proc.poll() is None:
                self.request("shutdown", None)
                self.notify("exit", None)
                self.proc.wait(timeout=5)
        except Exception:
            self.proc.kill()
            self.proc.wait(timeout=5)


# ---------------------------------------------------------------------------
# Diagnostic normalization
# ---------------------------------------------------------------------------

DiagTuple = Tuple[str, str, int, int, int, int]
# (severity, code, start_line, start_col, end_line, end_col) — 1-based UTF-16

LSP_SEVERITY_MAP = {
    1: "error",
    2: "warning",
    3: "information",
    4: "hint",
}


def normalize_lsp_diag(d: Dict[str, Any]) -> DiagTuple:
    sev = LSP_SEVERITY_MAP.get(d.get("severity", 1), str(d.get("severity")))
    code = str(d.get("code", ""))
    rng = d["range"]
    s = rng["start"]
    e = rng["end"]
    return (
        sev,
        code,
        int(s["line"]) + 1,
        int(s["character"]) + 1,
        int(e["line"]) + 1,
        int(e["character"]) + 1,
    )


def normalize_cli_diag(d: Dict[str, Any]) -> DiagTuple:
    return (
        str(d["severity"]),
        str(d["code"]),
        int(d["line"]),
        int(d["col"]),
        int(d["end_line"]),
        int(d["end_col"]),
    )


# ---------------------------------------------------------------------------
# Workspace templates & mutation model
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class FileModel:
    base_return_null: bool = False
    base_throw_range: bool = False
    base_guard_string: bool = False
    base_body_tag: int = 0
    base_emoji: bool = False

    mid_import_missing: bool = False
    mid_call_unsafe: bool = False
    mid_body_tag: int = 0
    mid_emoji: bool = False

    cyc_a_imports_b: bool = True
    cyc_b_imports_a: bool = True
    cyc_a_returns_null: bool = False
    cyc_b_returns_null: bool = False
    cyc_a_tag: int = 0
    cyc_b_tag: int = 0

    html_importmap_target: str = "./base.js"
    html_prose_tag: int = 0
    html_classic_tag: int = 0
    html_module_calls_null: bool = False
    html_emoji: bool = False

    missing_mod_exists_on_disk: bool = False
    missing_mod_returns_null: bool = False
    missing_mod_tag: int = 0

    def render_base(self) -> str:
        prefix = "// 🚀 unicode header\n" if self.base_emoji else "// base module\n"
        guard = (
            "if (typeof a !== 'string') { return 0; }"
            if self.base_guard_string
            else "if (typeof a !== 'number') { return 0; }"
        )
        throw_stmt = (
            "  if (b === 0) { throw new RangeError('division by zero'); }\n"
            if self.base_throw_range
            else ""
        )
        div_ret = "return null;" if self.base_return_null else "return a / b;"
        dbg = f"  console.debug('base tag {self.base_body_tag}');\n" if self.base_body_tag else ""
        emoji_str = " // 🚀" if self.base_emoji else ""
        return (
            f"{prefix}"
            f"/**\n"
            f" * @param {{number}} a\n"
            f" * @param {{number}} b\n"
            f" */\n"
            f"export function divide(a, b) {{\n"
            f"  {guard}{emoji_str}\n"
            f"{dbg}"
            f"{throw_stmt}"
            f"  {div_ret}\n"
            f"}}\n\n"
            f"export function add(a, b) {{\n"
            f"  console.debug('add {self.base_body_tag}');\n"
            f"  return a + b;\n"
            f"}}\n\n"
            f"export class Session {{\n"
            f"  constructor(user) {{\n"
            f"    this.user = user;\n"
            f"  }}\n"
            f"  label() {{\n"
            f"    return this.user ? this.user.name : 'anon';\n"
            f"  }}\n"
            f"}}\n"
        )

    def render_mid(self) -> str:
        header = "// 🚀 mid wrapper\n" if self.mid_emoji else "// mid wrapper\n"
        miss_imp = "import { helper } from './missing_mod.js';\n" if self.mid_import_missing else ""
        miss_use = "  const h = helper();\n" if self.mid_import_missing else "  const h = 1;\n"
        unsafe = (
            "  const q = divide(x, y);\n  return q.toFixed(2) + h;\n"
            if self.mid_call_unsafe
            else "  const q = divide(x, y);\n  return q === null ? 'none' : q.toFixed(2) + h;\n"
        )
        dbg = f"  console.debug('mid {self.mid_body_tag}');\n" if self.mid_body_tag else ""
        return (
            f"{header}"
            f"import {{ divide, add, Session }} from './base.js';\n"
            f"{miss_imp}\n"
            f"export {{ divide, add, Session }};\n\n"
            f"export function compute(x, y) {{\n"
            f"{dbg}"
            f"{miss_use}"
            f"{unsafe}"
            f"}}\n\n"
            f"export function makeSession(name) {{\n"
            f"  return new Session({{ name }});\n"
            f"}}\n"
        )

    def render_cyc_a(self) -> str:
        imp = "import { fromB } from './cyc_b.js';\n" if self.cyc_a_imports_b else ""
        use = "  const bVal = fromB(n - 1);\n" if self.cyc_a_imports_b else "  const bVal = n;\n"
        ret = "  return n <= 0 ? null : bVal;\n" if self.cyc_a_returns_null else "  return n <= 0 ? 0 : bVal;\n"
        return (
            f"// cyc_a {self.cyc_a_tag}\n"
            f"{imp}"
            f"export function fromA(n) {{\n"
            f"{use}"
            f"{ret}"
            f"}}\n"
        )

    def render_cyc_b(self) -> str:
        imp = "import { fromA } from './cyc_a.js';\n" if self.cyc_b_imports_a else ""
        use = "  const aVal = fromA(n - 1);\n" if self.cyc_b_imports_a else "  const aVal = n;\n"
        ret = "  return n <= 0 ? null : aVal;\n" if self.cyc_b_returns_null else "  return n <= 0 ? 0 : aVal;\n"
        return (
            f"// cyc_b {self.cyc_b_tag}\n"
            f"{imp}"
            f"export function fromB(n) {{\n"
            f"{use}"
            f"{ret}"
            f"}}\n"
        )

    def render_missing_mod(self) -> str:
        ret = "return null;" if self.missing_mod_returns_null else "return 42;"
        return (
            f"// missing_mod {self.missing_mod_tag}\n"
            f"export function helper() {{\n"
            f"  {ret}\n"
            f"}}\n"
        )

    def render_html(self) -> str:
        emoji = " 🚀" if self.html_emoji else ""
        mod_body = (
            "const val = divide(10, 2);\n    console.log(val.toFixed(1));"
            if self.html_module_calls_null
            else "const res = compute(10, 2);\n    console.log(res);"
        )
        return (
            f"<!doctype html>\n"
            f"<html>\n"
            f"<head>\n"
            f"  <meta charset=\"utf-8\">\n"
            f"  <script type=\"importmap\">\n"
            f"  {{\n"
            f"    \"imports\": {{\n"
            f"      \"#base\": \"{self.html_importmap_target}\"\n"
            f"    }}\n"
            f"  }}\n"
            f"  </script>\n"
            f"</head>\n"
            f"<body>\n"
            f"  <p>Status {self.html_prose_tag}{emoji}</p>\n"
            f"  <script>\n"
            f"    window.__lyzeTag = {self.html_classic_tag};\n"
            f"  </script>\n"
            f"  <script type=\"module\">\n"
            f"    import {{ compute }} from './mid.js';\n"
            f"    import {{ divide }} from '#base';\n"
            f"    {mod_body}\n"
            f"  </script>\n"
            f"</body>\n"
            f"</html>\n"
        )

    def render_file(self, rel: str) -> str:
        if rel == "base.js":
            return self.render_base()
        if rel == "mid.js":
            return self.render_mid()
        if rel == "cyc_a.js":
            return self.render_cyc_a()
        if rel == "cyc_b.js":
            return self.render_cyc_b()
        if rel == "index.html":
            return self.render_html()
        if rel == "missing_mod.js":
            return self.render_missing_mod()
        raise KeyError(rel)


# ---------------------------------------------------------------------------
# Episode Runner
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class Finding:
    episode: int
    step: int
    kind: str  # "divergence" | "protocol_error" | "oracle_error" | "smoke_error"
    file: str
    summary: str
    details: str
    history: List[str]


def run_cold_oracle(
    lyze_bin: str,
    disk_files: Dict[str, str],
    open_buffers: Dict[str, str],
    mirror_dir: str,
) -> Tuple[Dict[str, List[DiagTuple]], Optional[str]]:
    """Mirror effective state into mirror_dir and run cold `lyze check`."""
    if os.path.exists(mirror_dir):
        shutil.rmtree(mirror_dir)
    os.makedirs(mirror_dir, exist_ok=True)

    effective: Dict[str, str] = dict(disk_files)
    effective.update(open_buffers)

    for rel, text in effective.items():
        full = os.path.join(mirror_dir, rel)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, "w", encoding="utf-8") as f:
            f.write(text)

    proc = subprocess.run(
        [lyze_bin, "check", "--verify-invariants", "--format=json", mirror_dir],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if proc.returncode not in (0, 1):
        return {}, (
            f"cold lyze check failed with rc={proc.returncode}\n"
            f"stderr: {proc.stderr[:2000]}\nstdout: {proc.stdout[:1000]}"
        )
    if "invariant" in proc.stderr.lower() or "panic" in proc.stderr.lower():
        return {}, (
            f"cold lyze check reported invariant/panic on stderr:\n{proc.stderr[:2000]}"
        )

    try:
        raw_diags = json.loads(proc.stdout) if proc.stdout.strip() else []
    except json.JSONDecodeError as exc:
        return {}, f"invalid JSON from cold lyze check: {exc}\nstdout: {proc.stdout[:1000]}"

    by_rel: Dict[str, List[DiagTuple]] = collections.defaultdict(list)
    abs_mirror = os.path.abspath(mirror_dir)
    for item in raw_diags:
        p = item["path"]
        abs_p = os.path.abspath(p if os.path.isabs(p) else os.path.join(abs_mirror, p))
        rel = os.path.relpath(abs_p, abs_mirror).replace("\\", "/")
        by_rel[rel].append(normalize_cli_diag(item))

    return by_rel, None


def verify_state(
    episode: int,
    step: int,
    lyze_bin: str,
    ws_dir: str,
    mirror_dir: str,
    client: LspClient,
    disk_files: Dict[str, str],
    open_buffers: Dict[str, str],
    history: List[str],
    findings: List[Finding],
) -> bool:
    """Compare pull diagnostics for every open file against cold oracle + hover/completion smoke."""
    cold_by_rel, oracle_err = run_cold_oracle(lyze_bin, disk_files, open_buffers, mirror_dir)
    if oracle_err is not None:
        findings.append(Finding(
            episode=episode,
            step=step,
            kind="oracle_error",
            file="<workspace>",
            summary="cold lyze check error / invariant failure",
            details=oracle_err,
            history=list(history),
        ))
        return False

    ok = True
    for rel, text in sorted(open_buffers.items()):
        abs_path = os.path.join(ws_dir, rel)
        try:
            lsp_raw = client.pull_diagnostics(abs_path)
        except Exception as exc:
            findings.append(Finding(
                episode=episode,
                step=step,
                kind="protocol_error",
                file=rel,
                summary=f"textDocument/diagnostic failed: {exc}",
                details=repr(exc),
                history=list(history),
            ))
            return False

        lsp_set = collections.Counter(normalize_lsp_diag(d) for d in lsp_raw)
        cold_set = collections.Counter(cold_by_rel.get(rel, []))
        if lsp_set != cold_set:
            ok = False
            only_lsp = list((lsp_set - cold_set).elements())
            only_cold = list((cold_set - lsp_set).elements())
            details = (
                f"LSP ({sum(lsp_set.values())}) vs Cold ({sum(cold_set.values())})\n"
                f"  only_in_lsp:  {only_lsp}\n"
                f"  only_in_cold: {only_cold}\n"
                f"  open_files:   {sorted(open_buffers.keys())}\n"
                f"  disk_files:   {sorted(disk_files.keys())}\n"
            )
            findings.append(Finding(
                episode=episode,
                step=step,
                kind="divergence",
                file=rel,
                summary=f"diagnostic mismatch in {rel} (only_lsp={len(only_lsp)}, only_cold={len(only_cold)})",
                details=details,
                history=list(history),
            ))

    js_open = next((r for r in sorted(open_buffers) if r.endswith(".js")), None)
    html_open = next((r for r in sorted(open_buffers) if r.endswith(".html")), None)
    for rel in (js_open, html_open):
        if rel is None:
            continue
        abs_path = os.path.join(ws_dir, rel)
        text = open_buffers[rel]
        lines = text.splitlines()
        line_idx = min(3, max(0, len(lines) - 1))
        char_idx = min(4, len(lines[line_idx]) if lines else 0)
        try:
            client.hover(abs_path, line_idx, char_idx)
            client.completion(abs_path, line_idx, char_idx)
            client.signature_help(abs_path, line_idx, char_idx)
            client.definition(abs_path, line_idx, char_idx)
            client.references(abs_path, line_idx, char_idx)
            client.document_symbol(abs_path)
            client.inlay_hint(abs_path, len(lines))
            actions = client.code_action(abs_path, len(lines)) or []
            for act in actions:
                edit_obj = (act.get("edit") or {}).get("changes") or {}
                for uri, edits in edit_obj.items():
                    if not edits:
                        continue
                    target_path = uri_to_path(uri)
                    if os.path.abspath(target_path) != os.path.abspath(abs_path):
                        continue
                    edited = _apply_lsp_edits(text, edits)
                    with tempfile.TemporaryDirectory(prefix="lyze_ca_") as ca_dir:
                        ca_file = os.path.join(ca_dir, rel)
                        os.makedirs(os.path.dirname(ca_file), exist_ok=True)
                        with open(ca_file, "w", encoding="utf-8") as f:
                            f.write(edited)
                        proc = subprocess.run(
                            [client.lyze_bin, "check", "--format=json", ca_file],
                            capture_output=True,
                            text=True,
                            timeout=10,
                        )
                        try:
                            parsed = json.loads(proc.stdout) if proc.stdout.strip() else {}
                        except Exception:
                            parsed = {}
                        diag_list = []
                        if isinstance(parsed, dict):
                            diag_list = parsed.get("diagnostics") or []
                            for fentry in (parsed.get("files") or []):
                                if isinstance(fentry, dict):
                                    diag_list.extend(fentry.get("diagnostics") or [])
                        elif isinstance(parsed, list):
                            for fentry in parsed:
                                if isinstance(fentry, dict):
                                    diag_list.extend(fentry.get("diagnostics") or [])
                        syntax_errs = [
                            d for d in diag_list
                            if isinstance(d, dict) and d.get("code") == "js-syntax"
                        ]
                        if syntax_errs:
                            ok = False
                            findings.append(Finding(
                                episode=episode,
                                step=step,
                                kind="code_action_syntax",
                                file=rel,
                                summary=f"codeAction `{act.get('title')}` introduced js-syntax error",
                                details=json.dumps(syntax_errs, indent=2),
                                history=list(history),
                            ))
        except Exception as exc:
            ok = False
            findings.append(Finding(
                episode=episode,
                step=step,
                kind="smoke_error",
                file=rel,
                summary=f"lsp surface smoke error: {exc}",
                details=repr(exc),
                history=list(history),
            ))

    return ok


def _lsp_pos_to_index(text: str, line: int, character: int) -> int:
    lines = text.splitlines(keepends=True)
    if line >= len(lines):
        return len(text)
    offset = sum(len(lines[i]) for i in range(line))
    line_str = lines[line]
    utf16_units = 0
    idx = 0
    while idx < len(line_str) and utf16_units < character:
        ch = line_str[idx]
        if ch in ("\n", "\r"):
            break
        utf16_units += 2 if ord(ch) > 0xFFFF else 1
        idx += 1
    return offset + idx


def _apply_lsp_edits(text: str, edits: List[Dict[str, Any]]) -> str:
    resolved = []
    for e in edits:
        r = e["range"]
        s = _lsp_pos_to_index(text, r["start"]["line"], r["start"]["character"])
        en = _lsp_pos_to_index(text, r["end"]["line"], r["end"]["character"])
        resolved.append((s, en, e.get("newText", "")))
    resolved.sort(key=lambda item: (item[0], item[1]), reverse=True)
    out = text
    for s, en, rep in resolved:
        out = out[:s] + rep + out[en:]
    return out


def run_episode(
    episode: int,
    steps: int,
    rng: random.Random,
    lyze_bin: str,
    verbose: bool,
) -> Tuple[int, int, List[Finding]]:
    """Returns (steps_executed, checks_executed, findings)."""
    ws_dir = tempfile.mkdtemp(prefix=f"lyze_fuzz_ep{episode}_ws_")
    mirror_dir = tempfile.mkdtemp(prefix=f"lyze_fuzz_ep{episode}_mir_")
    findings: List[Finding] = []
    history: List[str] = []
    checks_done = 0
    steps_done = 0

    model = FileModel(
        base_return_null=rng.choice([False, True]),
        base_throw_range=rng.choice([False, True]),
        mid_call_unsafe=rng.choice([False, True]),
        cyc_a_imports_b=True,
        cyc_b_imports_a=rng.choice([True, False]),
    )

    initial_files = ["base.js", "mid.js", "cyc_a.js", "cyc_b.js", "index.html"]
    disk_files: Dict[str, str] = {}
    for rel in initial_files:
        text = model.render_file(rel)
        disk_files[rel] = text
        with open(os.path.join(ws_dir, rel), "w", encoding="utf-8") as f:
            f.write(text)

    open_buffers: Dict[str, str] = {}
    client = LspClient(lyze_bin, ws_dir)
    try:
        client.initialize()
        for rel in initial_files:
            client.did_open(os.path.join(ws_dir, rel), disk_files[rel])
            open_buffers[rel] = disk_files[rel]
        history.append("init+didOpen all initial files")

        # Initial baseline check
        verify_state(
            episode, 0, lyze_bin, ws_dir, mirror_dir, client,
            disk_files, open_buffers, history, findings,
        )
        checks_done += 1

        for step in range(1, steps + 1):
            steps_done += 1
            op = rng.choice([
                "body_edit",
                "signature_edit",
                "cycle_edit",
                "html_edit",
                "missing_mod_op",
                "close_dirty",
            ])
            incremental = rng.choice([True, False])

            if op == "body_edit":
                rel = rng.choice(["base.js", "mid.js", "index.html"])
                if rel not in open_buffers:
                    text = disk_files.get(rel, model.render_file(rel))
                    client.did_open(os.path.join(ws_dir, rel), text)
                    open_buffers[rel] = text
                old_text = open_buffers[rel]
                if rel == "base.js":
                    model.base_body_tag += 1
                    model.base_emoji = rng.choice([True, False])
                elif rel == "mid.js":
                    model.mid_body_tag += 1
                    model.mid_emoji = rng.choice([True, False])
                else:
                    model.html_prose_tag += 1
                    model.html_emoji = rng.choice([True, False])
                new_text = model.render_file(rel)
                client.did_change(os.path.join(ws_dir, rel), old_text, new_text, incremental)
                open_buffers[rel] = new_text
                mode = "inc" if incremental else "full"
                history.append(f"step {step}: body_edit {rel} ({mode})")

            elif op == "signature_edit":
                rel = rng.choice(["base.js", "mid.js"])
                if rel not in open_buffers:
                    text = disk_files.get(rel, model.render_file(rel))
                    client.did_open(os.path.join(ws_dir, rel), text)
                    open_buffers[rel] = text
                old_text = open_buffers[rel]
                if rel == "base.js":
                    choice = rng.choice(["ret", "throw", "guard"])
                    if choice == "ret":
                        model.base_return_null = not model.base_return_null
                    elif choice == "throw":
                        model.base_throw_range = not model.base_throw_range
                    else:
                        model.base_guard_string = not model.base_guard_string
                else:
                    model.mid_call_unsafe = not model.mid_call_unsafe
                new_text = model.render_file(rel)
                client.did_change(os.path.join(ws_dir, rel), old_text, new_text, incremental)
                open_buffers[rel] = new_text
                mode = "inc" if incremental else "full"
                history.append(f"step {step}: signature_edit {rel} ({mode})")

            elif op == "cycle_edit":
                rel = rng.choice(["cyc_a.js", "cyc_b.js"])
                if rel not in open_buffers:
                    text = disk_files.get(rel, model.render_file(rel))
                    client.did_open(os.path.join(ws_dir, rel), text)
                    open_buffers[rel] = text
                old_text = open_buffers[rel]
                if rel == "cyc_a.js":
                    if rng.random() < 0.6:
                        model.cyc_a_imports_b = not model.cyc_a_imports_b
                    else:
                        model.cyc_a_returns_null = not model.cyc_a_returns_null
                    model.cyc_a_tag += 1
                else:
                    if rng.random() < 0.6:
                        model.cyc_b_imports_a = not model.cyc_b_imports_a
                    else:
                        model.cyc_b_returns_null = not model.cyc_b_returns_null
                    model.cyc_b_tag += 1
                new_text = model.render_file(rel)
                client.did_change(os.path.join(ws_dir, rel), old_text, new_text, incremental)
                open_buffers[rel] = new_text
                mode = "inc" if incremental else "full"
                history.append(f"step {step}: cycle_edit {rel} ({mode})")

            elif op == "html_edit":
                rel = "index.html"
                if rel not in open_buffers:
                    text = disk_files.get(rel, model.render_file(rel))
                    client.did_open(os.path.join(ws_dir, rel), text)
                    open_buffers[rel] = text
                old_text = open_buffers[rel]
                sub = rng.choice(["importmap", "classic", "module"])
                if sub == "importmap":
                    model.html_importmap_target = rng.choice(
                        ["./base.js", "./missing_mod.js", "./mid.js"]
                    )
                elif sub == "classic":
                    model.html_classic_tag += 1
                else:
                    model.html_module_calls_null = not model.html_module_calls_null
                new_text = model.render_file(rel)
                client.did_change(os.path.join(ws_dir, rel), old_text, new_text, incremental)
                open_buffers[rel] = new_text
                mode = "inc" if incremental else "full"
                history.append(f"step {step}: html_edit {sub} ({mode})")

            elif op == "missing_mod_op":
                rel = "missing_mod.js"
                full = os.path.join(ws_dir, rel)
                if not model.missing_mod_exists_on_disk:
                    # First make mid.js import missing_mod.js if not already, then create it on disk
                    if not model.mid_import_missing:
                        if "mid.js" not in open_buffers:
                            t = disk_files["mid.js"]
                            client.did_open(os.path.join(ws_dir, "mid.js"), t)
                            open_buffers["mid.js"] = t
                        old_mid = open_buffers["mid.js"]
                        model.mid_import_missing = True
                        new_mid = model.render_file("mid.js")
                        client.did_change(os.path.join(ws_dir, "mid.js"), old_mid, new_mid, incremental)
                        open_buffers["mid.js"] = new_mid
                        history.append(f"step {step}: mid.js imports ./missing_mod.js")
                    else:
                        model.missing_mod_exists_on_disk = True
                        model.missing_mod_tag += 1
                        text = model.render_file(rel)
                        with open(full, "w", encoding="utf-8") as f:
                            f.write(text)
                        disk_files[rel] = text
                        client.did_change_watched_files([(full, 1)])  # Created
                        client.did_open(full, text)
                        open_buffers[rel] = text
                        history.append(f"step {step}: create missing_mod.js + watchedFiles + didOpen")
                else:
                    # Toggle missing_mod return type or delete it from disk
                    if rng.random() < 0.7:
                        if rel not in open_buffers:
                            client.did_open(full, disk_files[rel])
                            open_buffers[rel] = disk_files[rel]
                        old_text = open_buffers[rel]
                        model.missing_mod_returns_null = not model.missing_mod_returns_null
                        model.missing_mod_tag += 1
                        new_text = model.render_file(rel)
                        client.did_change(full, old_text, new_text, incremental)
                        open_buffers[rel] = new_text
                        history.append(f"step {step}: mutate missing_mod.js")
                    else:
                        # Close if open, delete from disk, notify Deleted
                        if rel in open_buffers:
                            client.did_close(full)
                            open_buffers.pop(rel, None)
                        if os.path.exists(full):
                            os.remove(full)
                        disk_files.pop(rel, None)
                        model.missing_mod_exists_on_disk = False
                        client.did_change_watched_files([(full, 3)])  # Deleted
                        history.append(f"step {step}: delete missing_mod.js + watchedFiles(Deleted)")

            elif op == "close_dirty":
                candidates = [r for r in open_buffers if open_buffers[r] != disk_files.get(r)]
                if not candidates:
                    candidates = list(open_buffers.keys())
                if candidates:
                    rel = rng.choice(candidates)
                    full = os.path.join(ws_dir, rel)
                    client.did_close(full)
                    open_buffers.pop(rel, None)
                    history.append(f"step {step}: didClose {rel} (revert to disk={rel in disk_files})")
                    # Ensure at least one file stays open
                    if not open_buffers:
                        reopen = "base.js"
                        text = disk_files[reopen]
                        client.did_open(os.path.join(ws_dir, reopen), text)
                        open_buffers[reopen] = text
                        history.append(f"step {step}: didOpen {reopen}")

            if step % 3 == 0 or step == steps:
                if verbose:
                    print(f"  [ep {episode} step {step}] verifying {len(open_buffers)} open files")
                verify_state(
                    episode, step, lyze_bin, ws_dir, mirror_dir, client,
                    disk_files, open_buffers, history, findings,
                )
                checks_done += 1
                # Stop episode early on protocol crash
                if any(f.kind == "protocol_error" for f in findings):
                    break

    except Exception as exc:
        findings.append(Finding(
            episode=episode,
            step=steps_done,
            kind="protocol_error",
            file="<session>",
            summary=f"unhandled exception: {exc}",
            details=repr(exc),
            history=list(history),
        ))
    finally:
        client.shutdown()
        shutil.rmtree(ws_dir, ignore_errors=True)
        shutil.rmtree(mirror_dir, ignore_errors=True)

    return steps_done, checks_done, findings


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Stateful incremental `lyze lsp` <-> cold `lyze check` equivalence fuzzer"
    )
    parser.add_argument("--episodes", type=int, default=25, help="Number of episodes (default: 25)")
    parser.add_argument("--steps", type=int, default=15, help="Edit steps per episode (default: 15)")
    parser.add_argument("--seed", type=int, default=42, help="PRNG seed (default: 42)")
    parser.add_argument(
        "--lyze-bin",
        default="./target/release/lyze",
        help="Path to lyze binary (default: ./target/release/lyze)",
    )
    parser.add_argument("--verbose", action="store_true", help="Print per-check progress")
    args = parser.parse_args()

    lyze_bin = os.path.abspath(args.lyze_bin)
    if not os.path.isfile(lyze_bin):
        print(f"ERROR: lyze binary not found at {lyze_bin}", file=sys.stderr)
        return 2

    rng = random.Random(args.seed)
    total_steps = 0
    total_checks = 0
    all_findings: List[Finding] = []

    print(
        f"Running fuzz_lsp_incremental: episodes={args.episodes} steps={args.steps} "
        f"seed={args.seed} bin={lyze_bin}"
    )

    for ep in range(1, args.episodes + 1):
        steps_done, checks_done, findings = run_episode(
            ep, args.steps, rng, lyze_bin, args.verbose
        )
        total_steps += steps_done
        total_checks += checks_done
        all_findings.extend(findings)
        status = "OK" if not findings else f"FAIL ({len(findings)})"
        print(f"Episode {ep:02d}/{args.episodes}: {steps_done} steps, {checks_done} checks -> {status}")

    print("\n=== SUMMARY ===")
    print(f"Episodes:   {args.episodes}")
    print(f"Edit steps: {total_steps}")
    print(f"Checks:     {total_checks}")
    print(f"Findings:   {len(all_findings)}")

    if all_findings:
        print("\n=== FINDINGS ===")
        for idx, f in enumerate(all_findings, 1):
            print(f"\n[{idx}] episode={f.episode} step={f.step} kind={f.kind} file={f.file}")
            print(f"  summary: {f.summary}")
            for line in f.details.splitlines():
                print(f"  {line}")
            print("  recent history:")
            for h in f.history[-8:]:
                print(f"    - {h}")
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
