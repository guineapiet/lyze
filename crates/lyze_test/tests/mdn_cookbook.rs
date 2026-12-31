use std::collections::HashSet;
use std::path::PathBuf;

use lyze_check::{CheckOptions, Severity, check_file_with_options, infer_file_units};
use lyze_db::{Durability, RootDatabase, SourceFile};
use lyze_hir::{BindingKind, Expr};
use lyze_ide::{goto_definition, hover};
use lyze_types::{Ty, TypeId, TypeStore};

struct Snippet {
    name: &'static str,
    path: &'static str,
    source: &'static str,
}

fn mdn_snippets() -> Vec<Snippet> {
    vec![
        Snippet {
            name: "fetch_abort_signal_timeout",
            path: "/cookbook/01_fetch_timeout.js",
            source: r#"export async function loadJson(url) {
  try {
    const res = await fetch(url, { signal: AbortSignal.timeout(5000) });
    if (!res.ok) {
      throw new Error("HTTP " + res.status);
    }
    return await res.json();
  } catch (e) {
    if (e instanceof Error && e.name === "TimeoutError") {
      return null;
    }
    throw e;
  }
}
"#,
        },
        Snippet {
            name: "fetch_abort_controller_any",
            path: "/cookbook/02_fetch_abort_any.html",
            source: r#"<!doctype html>
<html>
<body>
<script type="module">
const ctrl = new AbortController();
const signal = AbortSignal.any([ctrl.signal, AbortSignal.timeout(5000)]);
try {
  const res = await fetch("https://example.com/api", { signal });
  const text = await res.text();
  console.log(text.length);
} catch (err) {
  console.error(err);
}
ctrl.abort();
</script>
</body>
</html>
"#,
        },
        Snippet {
            name: "headers_request_response",
            path: "/cookbook/03_headers_request_response.js",
            source: r#"export async function inspectExchange(url) {
  const headers = new Headers();
  headers.set("Accept", "application/json");
  headers.append("X-Trace", "abc");
  const hasAccept = headers.has("Accept");
  const accept = headers.get("Accept");
  const req = new Request(url, { method: "GET", headers });
  try {
    const res = await fetch(req);
    const cloned = res.clone();
    const blob = await cloned.blob();
    const buf = await res.arrayBuffer();
    return { hasAccept, accept, blobSize: blob.size, byteLength: buf.byteLength };
  } catch {
    return { hasAccept, accept, blobSize: 0, byteLength: 0 };
  }
}
"#,
        },
        Snippet {
            name: "url_can_parse_search_params",
            path: "/cookbook/04_url_params.js",
            source: r#"export function buildUrl(raw) {
  if (!URL.canParse(raw)) {
    return "";
  }
  const url = new URL(raw);
  const params = new URLSearchParams(url.search);
  params.set("page", "2");
  params.append("sort", "asc");
  const page = params.get("page");
  url.search = params.toString();
  return page ? url.href : "";
}
"#,
        },
        Snippet {
            name: "form_data_basic",
            path: "/cookbook/05_form_data.js",
            source: r#"export function makePayload(name, role) {
  const fd = new FormData();
  fd.append("name", name);
  fd.append("role", role);
  const present = fd.has("name");
  const value = fd.get("name");
  return { present, value };
}
"#,
        },
        Snippet {
            name: "canvas_2d_drawing",
            path: "/cookbook/06_canvas_2d.html",
            source: r#"<!doctype html>
<html>
<body>
<script type="module">
const canvas = document.createElement("canvas");
canvas.width = 320;
canvas.height = 240;
const ctx = canvas.getContext("2d");
if (ctx) {
  ctx.fillStyle = "rebeccapurple";
  ctx.fillRect(10, 10, 100, 80);
  ctx.beginPath();
  ctx.arc(80, 80, 30, 0, Math.PI * 2);
  ctx.stroke();
}
document.body?.appendChild(canvas);
</script>
</body>
</html>
"#,
        },
        Snippet {
            name: "dom_creation_events",
            path: "/cookbook/07_dom_events.html",
            source: r#"<!doctype html>
<html>
<body>
<script type="module">
const button = document.createElement("button");
const input = document.querySelector("input");
const frag = document.createDocumentFragment();
button.classList.add("primary");
button.classList.toggle("active");
button.dataset.action = "save";
button.style.color = "white";
button.addEventListener("click", (e) => {
  e.preventDefault();
});
const ev = new CustomEvent("notify", { detail: { ok: true } });
button.dispatchEvent(ev);
frag.appendChild(button);
if (input) {
  frag.appendChild(input);
}
document.body?.appendChild(frag);
</script>
</body>
</html>
"#,
        },
        Snippet {
            name: "mutation_intersection_resize_observers",
            path: "/cookbook/08_observers.js",
            source: r#"export function attachObservers(target) {
  const mo = new MutationObserver((records) => {
    console.log(records.length);
  });
  mo.observe(target, { childList: true });
  mo.disconnect();

  const io = new IntersectionObserver((entries) => {
    console.log(entries.length);
  });
  io.observe(target);
  io.disconnect();

  const ro = new ResizeObserver((entries) => {
    console.log(entries.length);
  });
  ro.observe(target);
  ro.disconnect();
}
"#,
        },
        Snippet {
            name: "websocket_client",
            path: "/cookbook/09_websocket.js",
            source: r#"export function openSocket() {
  try {
    const ws = new WebSocket("wss://example.com");
    const state = ws.readyState;
    ws.send("ping");
    ws.close();
    return state;
  } catch {
    return -1;
  }
}
"#,
        },
        Snippet {
            name: "broadcast_channel",
            path: "/cookbook/10_broadcast_channel.js",
            source: r#"export function broadcast(msg) {
  const ch = new BroadcastChannel("app");
  ch.postMessage(msg);
  ch.close();
}
"#,
        },
        Snippet {
            name: "web_storage",
            path: "/cookbook/11_storage.js",
            source: r#"export function syncStorage(key, value) {
  try {
    localStorage.setItem(key, value);
    const local = localStorage.getItem(key);
    localStorage.removeItem(key);
    localStorage.clear();

    sessionStorage.setItem(key, value);
    const session = sessionStorage.getItem(key);
    sessionStorage.removeItem(key);
    sessionStorage.clear();
    return { local, session };
  } catch {
    return { local: null, session: null };
  }
}
"#,
        },
        Snippet {
            name: "web_crypto_api",
            path: "/cookbook/12_crypto.js",
            source: r#"export async function hashText(text) {
  const id = crypto.randomUUID();
  const nonce = crypto.getRandomValues(new Uint8Array(16));
  try {
    const encoder = new TextEncoder();
    const data = encoder.encode(text);
    const digest = await crypto.subtle.digest("SHA-256", data);
    return { id, nonceLen: nonce.byteLength, digestLen: digest.byteLength };
  } catch {
    return { id, nonceLen: nonce.byteLength, digestLen: 0 };
  }
}
"#,
        },
        Snippet {
            name: "text_encoder_decoder",
            path: "/cookbook/13_text_codec.js",
            source: r#"export function roundTripUtf8(input) {
  const encoder = new TextEncoder();
  const bytes = encoder.encode(input);
  try {
    const decoder = new TextDecoder("utf-8");
    return decoder.decode(bytes);
  } catch {
    return "";
  }
}
"#,
        },
        Snippet {
            name: "readable_stream_and_blob",
            path: "/cookbook/14_stream_blob.js",
            source: r#"export function makeStreamAndBlob() {
  const stream = new ReadableStream({
    start(controller) {
      controller.enqueue("chunk");
      controller.close();
    },
  });
  const blob = new Blob(["hi"], { type: "text/plain" });
  return { stream, size: blob.size, type: blob.type };
}
"#,
        },
        Snippet {
            name: "intl_formatters",
            path: "/cookbook/15_intl.js",
            source: r#"export function formatValues(value, date) {
  try {
    const num = new Intl.NumberFormat("en-US").format(value);
    const dt = new Intl.DateTimeFormat("en-US").format(date);
    return { num, dt };
  } catch {
    return { num: "", dt: "" };
  }
}
"#,
        },
        Snippet {
            name: "collections_map_set_weak",
            path: "/cookbook/16_collections.js",
            source: r#"export function useCollections(obj) {
  const m = new Map();
  m.set("k", 1);
  const v = m.get("k");
  const hasK = m.has("k");
  m.delete("k");

  const s = new Set();
  s.add("x");
  const hasX = s.has("x");
  s.delete("x");

  const wm = new WeakMap();
  wm.set(obj, "meta");
  const wv = wm.get(obj);
  const wh = wm.has(obj);
  wm.delete(obj);

  const ws = new WeakSet();
  ws.add(obj);
  const wsh = ws.has(obj);
  ws.delete(obj);

  return { v, hasK, mSize: m.size, hasX, sSize: s.size, wv, wh, wsh };
}
"#,
        },
        Snippet {
            name: "promise_combinators",
            path: "/cookbook/17_promises.js",
            source: r#"export async function coordinatePromises() {
  const p1 = Promise.resolve(1);
  const p2 = Promise.resolve(2);
  const all = await Promise.all([p1, p2]);
  const settled = await Promise.allSettled([p1, p2]);
  const raced = await Promise.race([p1, p2]);
  const wr = Promise.withResolvers();
  wr.resolve(3);
  const val = await wr.promise;
  return { all, settled, raced, val };
}
"#,
        },
        Snippet {
            name: "object_static_helpers",
            path: "/cookbook/18_object_helpers.js",
            source: r#"export function transformObject(input, items) {
  const keys = Object.keys(input);
  const values = Object.values(input);
  const entries = Object.entries(input);
  const rebuilt = Object.fromEntries(entries);
  const merged = Object.assign({}, rebuilt, { ok: true });
  const hasOk = Object.hasOwn(merged, "ok");
  const frozen = Object.freeze(merged);
  const grouped = Object.groupBy(items, (x) => (x > 0 ? "pos" : "nonpos"));
  return { keys, values, entries, hasOk, frozen, grouped };
}
"#,
        },
        Snippet {
            name: "array_methods",
            path: "/cookbook/19_arrays.js",
            source: r#"export function processNumbers(raw) {
  const list = Array.isArray(raw) ? raw : Array.from(raw);
  const mapped = list.map((n) => n * 2);
  const filtered = mapped.filter((n) => n > 0);
  const sum = filtered.reduce((acc, n) => acc + n, 0);
  const flattened = [[1, 2], [3]].flat();
  const flatMapped = filtered.flatMap((n) => [n, n + 1]);
  const found = filtered.find((n) => n > 4);
  const anyBig = filtered.some((n) => n > 10);
  const allPos = filtered.every((n) => n >= 0);
  const last = filtered.at(-1);
  const sorted = filtered.toSorted();
  const hasTwo = filtered.includes(2);
  return { sum, flattened, flatMapped, found, anyBig, allPos, last, sorted, hasTwo };
}
"#,
        },
        Snippet {
            name: "typed_arrays_and_dataview",
            path: "/cookbook/20_typed_arrays.js",
            source: r#"export function readBinary() {
  const buffer = new ArrayBuffer(16);
  const u8 = new Uint8Array(buffer);
  const f32 = new Float32Array(buffer);
  const i32 = new Int32Array(buffer);
  const view = new DataView(buffer);
  view.setUint16(0, 513);
  const first = view.getUint8(0);
  return {
    first,
    u8Len: u8.byteLength,
    f32Len: f32.byteLength,
    i32Len: i32.byteLength,
    viewLen: view.byteLength,
  };
}
"#,
        },
        Snippet {
            name: "regexp_and_strings",
            path: "/cookbook/21_regexp_string.js",
            source: r#"export function normalizeText(input) {
  const alphaRe = /^[a-z]+$/;
  const digitRe = new RegExp("^\\d+$");
  const isAlpha = alphaRe.test(input);
  const match = digitRe.exec(input);
  const trimmed = input.trim();
  const parts = trimmed.split(",");
  const replaced = trimmed.replace("a", "b").replaceAll(" ", "-");
  const starts = replaced.startsWith("b");
  const ends = replaced.endsWith("z");
  const includes = replaced.includes("x");
  const padded = replaced.padStart(10, "0");
  const sliced = padded.slice(0, 5);
  const upper = sliced.toUpperCase();
  return { isAlpha, match, parts, starts, ends, includes, upper };
}
"#,
        },
        Snippet {
            name: "date_operations",
            path: "/cookbook/22_date.js",
            source: r#"export function timestampInfo() {
  const now = new Date();
  const ms = Date.now();
  const iso = now.toISOString();
  const year = now.getUTCFullYear();
  return { ms, iso, year };
}
"#,
        },
        Snippet {
            name: "json_parse_stringify",
            path: "/cookbook/23_json.js",
            source: r#"export function roundTripJson(raw) {
  try {
    const parsed = JSON.parse(raw);
    return JSON.stringify(parsed);
  } catch {
    return "{}";
  }
}
"#,
        },
        Snippet {
            name: "math_operations",
            path: "/cookbook/24_math.js",
            source: r#"export function computeStats(a, b) {
  const r = Math.random();
  const f = Math.floor(r * 10);
  const c = Math.ceil(r * 10);
  const rd = Math.round(r * 10);
  const abs = Math.abs(a - b);
  const lo = Math.min(a, b);
  const hi = Math.max(a, b);
  const root = Math.sqrt(hi);
  const area = Math.PI * root * root;
  const hyp = Math.hypot(a, b);
  return f + c + rd + abs + lo + hi + area + hyp;
}
"#,
        },
        Snippet {
            name: "number_and_bigint",
            path: "/cookbook/25_number_bigint.js",
            source: r#"export function checkNumbers(raw) {
  const finite = Number.isFinite(raw);
  const integer = Number.isInteger(raw);
  const nan = Number.isNaN(raw);
  const parsed = Number.parseInt("42", 10);
  const fixed = (1.5).toFixed(2);
  const big = BigInt(42);
  return { finite, integer, nan, parsed, fixed, big };
}
"#,
        },
        Snippet {
            name: "error_constructors",
            path: "/cookbook/26_errors.js",
            source: r#"export function makeErrors() {
  const e1 = new Error("base");
  const e2 = new TypeError("type");
  const e3 = new RangeError("range");
  const e4 = new SyntaxError("syntax");
  const e5 = new ReferenceError("ref");
  const e6 = new URIError("uri");
  const e7 = new DOMException("aborted", "AbortError");
  const e8 = new AggregateError([e1, e2], "multi");
  return [e1, e2, e3, e4, e5, e6, e7, e8];
}
"#,
        },
        Snippet {
            name: "platform_globals_and_timers",
            path: "/cookbook/27_platform_globals.js",
            source: r#"export function runPlatformTasks(payload) {
  const copy = structuredClone(payload);
  const encoded = btoa("hello");
  const decoded = atob(encoded);
  const uri = encodeURIComponent(decoded);
  const plain = decodeURIComponent(uri);
  const timer = setTimeout(() => {
    console.log(plain);
  }, 10);
  clearTimeout(timer);
  queueMicrotask(() => {
    console.log(copy);
  });
  requestAnimationFrame((ts) => {
    console.log(ts);
  });
  const now = performance.now();
  const ua = navigator.userAgent;
  const href = location.href;
  history.pushState({}, "", "/next");
  return { now, ua, href };
}
"#,
        },
        Snippet {
            name: "dom_parser_and_audio_context",
            path: "/cookbook/28_dom_parser_audio.html",
            source: r#"<!doctype html>
<html>
<body>
<script type="module">
const parser = new DOMParser();
const doc = parser.parseFromString("<p>hi</p>", "text/html");
const audio = new AudioContext();
console.log(doc.title, audio.state);
</script>
</body>
</html>
"#,
        },
        Snippet {
            name: "console_logging_methods",
            path: "/cookbook/29_console.js",
            source: r#"export function logDiagnostics(item) {
  console.log("item", item);
  console.warn("warn", item);
  console.error("error", item);
  console.info("info", item);
  console.debug("debug", item);
}
"#,
        },
        Snippet {
            name: "string_search_and_padding",
            path: "/cookbook/30_string_extras.js",
            source: r#"export function formatCode(code) {
  const lower = code.trim().toLowerCase();
  const padded = lower.padEnd(8, "_");
  const pos = padded.indexOf("a");
  const repeated = "x".repeat(3);
  return padded.substring(0, 4) + repeated + String(pos);
}
"#,
        },
        Snippet {
            name: "array_join_splice_slice",
            path: "/cookbook/31_array_extras.js",
            source: r#"export function editList(items) {
  const copy = items.slice(0, 3);
  copy.push("end");
  const popped = copy.pop();
  const idx = copy.indexOf("end");
  const joined = copy.join(",");
  return { popped, idx, joined };
}
"#,
        },
        Snippet {
            name: "object_keys_freeze_define",
            path: "/cookbook/32_object_descriptors.js",
            source: r#"export function lockConfig(cfg) {
  const target = {};
  Object.defineProperty(target, "version", { value: 1, writable: false });
  const merged = Object.assign(target, cfg);
  return Object.isFrozen(merged) ? merged : Object.freeze(merged);
}
"#,
        },
        Snippet {
            name: "html_form_interaction",
            path: "/cookbook/33_html_form.html",
            source: r#"<!doctype html>
<html>
<body>
<script type="module">
const form = document.createElement("form");
const label = document.createElement("label");
label.textContent = "Email";
const input = document.createElement("input");
input.type = "email";
input.value = "user@example.com";
form.appendChild(label);
form.appendChild(input);
form.addEventListener("submit", (e) => {
  e.preventDefault();
  const fd = new FormData(form);
  console.log(fd.get("email"));
});
document.body?.appendChild(form);
</script>
</body>
</html>
"#,
        },
        Snippet {
            name: "response_constructors",
            path: "/cookbook/34_response_ctor.js",
            source: r#"export function makeJsonResponse(data) {
  const res = Response.json(data, { status: 201 });
  return { status: res.status, ok: res.ok };
}
"#,
        },
        Snippet {
            name: "timers_interval",
            path: "/cookbook/35_interval.js",
            source: r#"export function startTicker(fn) {
  const id = setInterval(fn, 1000);
  clearInterval(id);
  return id;
}
"#,
        },
        Snippet {
            name: "window_and_document_globals",
            path: "/cookbook/36_window_doc.html",
            source: r#"<!doctype html>
<html>
<body>
<script type="module">
const title = document.title;
const ready = document.readyState;
const innerW = window.innerWidth;
const innerH = window.innerHeight;
console.log(title, ready, innerW, innerH);
</script>
</body>
</html>
"#,
        },
    ]
}

fn code_block_of_hover(markdown: &str) -> &str {
    let mut parts = markdown.split("```");
    let _before = parts.next();
    let code = parts.next().unwrap_or("");
    let code = code.strip_prefix("js").unwrap_or(code);
    code.trim()
}

fn hover_is_unknown(markdown: &str) -> bool {
    let code = code_block_of_hover(markdown);
    if code == "unknown" {
        return true;
    }
    code.lines().any(|line| {
        let trimmed = line.trim();
        !trimmed.starts_with("//") && trimmed.ends_with(": unknown")
    })
}

fn doc_after_fence(markdown: &str) -> &str {
    let mut parts = markdown.split("```");
    let _before = parts.next();
    let _code = parts.next();
    parts.next().unwrap_or("").trim()
}

fn is_stdlib_like_ty(store: &TypeStore, ty: TypeId, local_classes: &HashSet<&str>) -> bool {
    match store.get(ty) {
        Ty::String
        | Ty::StringLiteral(_)
        | Ty::RefinedString(_)
        | Ty::Number
        | Ty::NumberLiteral(_)
        | Ty::RefinedNumber(_)
        | Ty::Boolean
        | Ty::BoolLiteral(_)
        | Ty::Array(_)
        | Ty::Map(_, _)
        | Ty::Set(_)
        | Ty::Promise(_)
        | Ty::BigInt
        | Ty::RefinedBigInt(_)
        | Ty::Symbol
        | Ty::RefinedSymbol(_) => true,
        Ty::Object(obj) => obj
            .nominal
            .map(|nom| !local_classes.contains(store.nominal_name(nom)))
            .unwrap_or(false),
        Ty::Union(members) => {
            let mut found = None;
            for &m in members {
                if matches!(store.get(m), Ty::Null | Ty::Undefined) {
                    continue;
                }
                if found.is_some() {
                    return false;
                }
                found = Some(m);
            }
            found
                .map(|m| is_stdlib_like_ty(store, m, local_classes))
                .unwrap_or(false)
        }
        _ => false,
    }
}

fn member_prop_offset(source: &str, expr_start: usize, expr_end: usize, prop: &str) -> u32 {
    let slice = &source[expr_start..expr_end];
    if let Some(pos) = slice.rfind(prop) {
        (expr_start + pos) as u32
    } else {
        expr_start as u32
    }
}

#[test]
fn mdn_cookbook_hover_gd_and_diagnostics_gate() {
    let snippets = mdn_snippets();
    assert!(snippets.len() >= 35, "expected at least 35 MDN snippets");

    let mut total_tokens = 0usize;
    let mut total_errors = 0usize;
    let mut failures: Vec<String> = Vec::new();

    for snippet in &snippets {
        let mut db = RootDatabase::new();
        db.set_workspace_root(PathBuf::from("/"));
        let sf = db
            .set_file_from_path(PathBuf::from(snippet.path), snippet.source, Durability::LOW)
            .unwrap_or_else(|| panic!("failed to register {}", snippet.path));

        let diags = check_file_with_options(
            &db,
            sf,
            CheckOptions {
                strict: false,
                verify_invariants: true,
                ..Default::default()
            },
        );
        for d in diags.iter().filter(|d| d.severity == Severity::Error) {
            total_errors += 1;
            failures.push(format!(
                "[{}] ERROR {} at {:?}: {}",
                snippet.name, d.code, d.span, d.message
            ));
        }

        let units = infer_file_units(&db, sf, CheckOptions::default());
        for unit in &units {
            let local_classes: HashSet<&str> = unit
                .hir
                .bindings
                .iter()
                .filter(|b| b.kind == BindingKind::Class)
                .map(|b| b.name.as_ref())
                .collect();

            for (idx, ref_data) in unit.hir.references.iter().enumerate() {
                if ref_data.in_typeof || ref_data.resolved.is_some() {
                    continue;
                }
                let span = unit.source_map.reference_spans[idx];
                let offset = unit.base_offset + span.start;
                total_tokens += 1;
                audit_token(
                    &db,
                    sf,
                    offset,
                    snippet.name,
                    &format!("global `{}`", ref_data.name),
                    &mut failures,
                );
            }

            for (idx, expr) in unit.hir.exprs.iter().enumerate() {
                let Expr::Member { object, prop, .. } = expr else {
                    continue;
                };
                let is_global_receiver = match &unit.hir.exprs[object.0 as usize] {
                    Expr::Ident { ref_id } => {
                        let r = &unit.hir.references[ref_id.0 as usize];
                        !r.in_typeof && r.resolved.is_none()
                    }
                    _ => false,
                };
                let obj_ty = unit.inference.expr_types[object.0 as usize];
                let is_stdlib_receiver =
                    is_stdlib_like_ty(&unit.inference.store, obj_ty, &local_classes);
                if !is_global_receiver && !is_stdlib_receiver {
                    continue;
                }
                let span = unit.source_map.expr_spans[idx];
                let abs_start = (unit.base_offset + span.start) as usize;
                let abs_end = (unit.base_offset + span.end) as usize;
                let offset = member_prop_offset(snippet.source, abs_start, abs_end, prop);
                total_tokens += 1;
                let recv_desc = if is_global_receiver {
                    "global-member"
                } else {
                    "stdlib-member"
                };
                audit_token(
                    &db,
                    sf,
                    offset,
                    snippet.name,
                    &format!("{recv_desc} `.{prop}`"),
                    &mut failures,
                );
            }
        }
    }

    println!(
        "MDN cookbook audited {} snippets, {} builtin tokens, {} error diagnostics, {} total failures",
        snippets.len(),
        total_tokens,
        total_errors,
        failures.len()
    );
    for f in &failures {
        println!("{f}");
    }
    assert!(
        failures.is_empty(),
        "MDN cookbook audit failed with {} issues",
        failures.len()
    );
}

fn audit_token(
    db: &RootDatabase,
    sf: SourceFile,
    offset: u32,
    snippet_name: &str,
    label: &str,
    failures: &mut Vec<String>,
) {
    match hover(db, sf, offset) {
        None => {
            failures.push(format!("[{snippet_name}] HOVER NONE for {label}"));
        }
        Some(h) => {
            let text = h.contents.as_str();
            if hover_is_unknown(text) {
                failures.push(format!(
                    "[{snippet_name}] HOVER UNKNOWN for {label}: {text:?}"
                ));
            }
            if doc_after_fence(text).is_empty() {
                failures.push(format!(
                    "[{snippet_name}] HOVER MISSING DOC for {label}: {text:?}"
                ));
            }
        }
    }

    match goto_definition(db, sf, offset) {
        None => {
            failures.push(format!("[{snippet_name}] GD NONE for {label}"));
        }
        Some(loc) => {
            if !loc.path.exists() {
                failures.push(format!(
                    "[{snippet_name}] GD MISSING FILE for {label}: {}",
                    loc.path.display()
                ));
            }
        }
    }
}
