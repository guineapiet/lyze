# `lyze` — Technical Research & Architecture Blueprint

> **Goal:** Design and build `lyze` (`lyze-rs`), a fast, ergonomic JavaScript & HTML-embedded-JavaScript analyzer, type checker/inferencer, and Language Server Protocol (LSP) server in Rust supporting both batch CLI checking (`lyze check <path>`) and interactive editor integration (`lyze lsp`, including Neovim). **`.html`/`.htm` files (`<script>`, `<script type="module">`, `<script type="importmap">`, `<script src>`) are first-class citizens alongside `.js` files, not an afterthought.**

---

## 1. Executive Summary & Architectural Decisions

This research synthesizes current (2025–2026) Rust compiler/LSP tooling, WHATWG HTML/ECMAScript specs, academic type-inference foundations, and hard-won architectural lessons from Ezno, STC, TypeScript/`typescript-go` (TS 7.0), Flow, Biome v2, Oxc (`tsgolint`/`tsrs`), Astral `ty`, and Meta `pyrefly`.

| Subsystem | Recommended Choice | Core Rationale |
| :--- | :--- | :--- |
| **JS / `.d.ts` Parser** | `oxc_parser` + `oxc_ast` + `oxc_span` + `oxc_allocator` + `oxc_jsdoc` | Fastest Rust JS/TS/JSX/`.d.ts` parser, modular crates.io releases, native `.d.ts` & JSDoc support, shares ecosystem with `oxc_resolver` and `oxc_diagnostics`. Isolated in `lyze_syntax` to absorb `0.x` churn. |
| **HTML Parser & Extractor** | `html5gum` (`0.9.2`) with custom `Emitter` in `lyze_syntax` | Zero required deps, `#![forbid(unsafe_code)]`, full WHATWG `ScriptData`/double-escape state machine, exact byte spans (`Span<usize>`), graceful EOF recovery, zero-copy `&html[start..end]` slicing into `oxc_parser`. |
| **AST → IR Boundary** | First-class `FileKind::{Js, Jsx, Dts, Html}` + uniform `JsUnit` (`Standalone` \| `Embedded`) + offset-free HIR/`HtmlStructure` + side `SourceMap`/`HtmlSourceMap` | Eliminates `'ast` lifetime contagion and synthetic virtual-file URI hacks (VS Code/Volar pitfalls); drops bump arenas immediately after lowering; enables Salsa early cutoff on whitespace, comment, and non-script HTML markup edits. |
| **Incremental Engine** | Modern **Salsa** (`salsa` `0.29.x`) + `ModuleSummary` / `HtmlGlobalSummary` firewalls + interned `HostContextId` | Demand-driven sub-module memoization for `<10ms` LSP queries, durability tiers (`HIGH`/`MEDIUM`/`LOW`), built-in `cycle_initial`/`cycle_fn` fixed-point recovery, and shared DB snapshots across `lyze check` and `lyze lsp`. |
| **Type System & Inference** | **Bidirectional Typing + Local Type Inference (LTI)** + per-function CFG/use-def narrowing + two-phase classic `<script>` DOM ordering | Predictable error locality, scales across `.js` and `.html` without Flow's legacy "action-at-a-distance" trap, catches real classic-script `let`/`const` collisions & `defer` ordering bugs, aligns with JSDoc & `.d.ts`. |
| **Type Representation (`Ty`)** | Interned, immutable `TypeId` arena/Salsa values (no cyclic mutable pointers) | Avoids the `Rc<RefCell<T>>`/borrow-checker friction that stalled STC and drove `typescript-go` to Go. Supports `Ty::Overloaded`, eager/symbolic `keyof`/`T[K]`, and tagged `Ty::Dynamic(UnsupportedDts \| UnannotatedParam \| ExternalUrl)`. |
| **Module & Import Map Resolution** | Dedicated WHATWG Import Map layer (`url` `2.5` + `json-spanned-value` `0.2.2`) in front of `oxc_resolver` (`11.25.1`) over an overlay VFS | Full WHATWG Import Maps (including Baseline Dec 2026 multiple import maps, `imports`/`scopes`/`integrity`, `<base href>`), Node ESM/CJS, `package.json` `exports`/`imports`, `jsconfig.json`/`tsconfig.json` paths, and offline `ExternalUrl` handling. |
| **Built-ins, `.d.ts` & JSDoc** | **Staged Hybrid:** curated compiled-in ES + Browser/DOM stubs (Phase 1) → 80/20 `.d.ts` subset (Phase 2) → binary-serialized `.d.ts` snapshots (Phase 3) | Instant `<100ms` cold starts (no Day-1 `lib.dom.d.ts` ~24k-line text parse), immediate `.html` Browser/DOM accuracy (`window`, `document`, `fetch`, minimal `HTMLElementTagNameMap`), and rich JSDoc via `oxc_jsdoc`. |
| **LSP Stack** | `lsp-server` + `gen-lsp-types` + `crossbeam-channel` worker pool + `line-index` | Sync main loop owns VFS/Salsa mutations with zero lock contention; worker pool runs read-only Salsa snapshots with cooperative cancellation (`RequestCancelled`); co-attaches cleanly in Neovim on `html` buffers without formatting conflicts. |
| **CLI & Diagnostics** | `clap` + `ignore` + `rayon` + `oxc_diagnostics` (or `ariadne`) + `serde-sarif` + `notify-debouncer-full` | Fast `.gitignore`-aware parallel traversal of `.js`/`.jsx`/`.mjs`/`.cjs`/`.html`/`.htm`, rich multi-span diagnostics, `human`/`json`/`sarif` outputs, and incremental `--watch` sharing the exact same DB as `lyze lsp`. |
| **Testing & Benchmarks** | `mdtest`-style inline Markdown tests (JS + HTML fenced blocks) + `$0` IDE cursor fixtures + `insta` + in-process `lsp-server` E2E + `divan` | Proven by Astral `ty` and `rust-analyzer`: readable multi-file JS & HTML tests, zero-panic fuzzing (`cargo-fuzz`), Test262/real-world corpus checks, and allocation-aware benchmarks. |

---

## 2. End-to-End Architecture & Cargo Workspace Layout

### Demand-Driven Compilation Pipeline

Both `lyze check` and `lyze lsp` instantiate the **exact same Salsa `RootDatabase`**, guaranteeing zero drift between CI checks and editor diagnostics:

```text
VFS / SourceFile (FileKind::{Js, Jsx, Dts, Html}, Durability tier + LineIndex UTF-8 <-> UTF-16)
  │
  ├── [Html] ──► html5gum custom Emitter (NO Salsa)
  │                ├──► HtmlStructure (offset-free: ScriptId descriptors, base_href + ordinal, in_template)
  │                ├──► script_text(file, ScriptId) (zero-copy raw slices for scripts & importmaps)
  │                └──► HtmlSourceMap (host byte offsets for tags, src/href attrs, script bodies)
  │
  ▼  [uniform JsUnit::{Standalone(SourceFile), Embedded { host, script }} + ephemeral oxc_allocator]
Parse (oxc_parser + oxc_jsdoc; authoritative SourceType::script()/module() for HTML scripts)
  │
  ▼  [single Salsa tracked query drops bump arena immediately]
Lower to HIR / Semantic Index (owned, arena-free, stable positional IDs + unit-local SourceMap)
  │
  ▼  [early-cutoff invalidation firewalls]
ModuleSummary / ClassicScriptSummary / HtmlGlobalSummary + NormalizedImportMap (HostContextId)
  │
  ▼  [WHATWG ImportMap layer in front of oxc_resolver over overlay FileSystem VFS]
Module & Name Resolution (importmaps, browser URLs, ESM/CJS dual-mode, package.json, jsconfig/tsconfig)
  │
  ▼  [lazy per-body, cycle-safe fixed-point iteration, LRU-bounded]
Per-Function CFG, Use-Def Narrowing & Bidirectional Type Inference
  │
  ├──► Diagnostics (#[salsa::accumulator], remapped via HtmlSourceMap + LineIndex) ──► `lyze check`
  └──► IDE Queries (hover, def, inlay hints, completions across .js & .html) ──► `lyze lsp`
```

### Why This Pipeline Stops Invalidation Cascades
1. **Whitespace, comment, and non-script HTML markup edits** shift byte offsets. Storing HIR nodes and `HtmlStructure` with **stable positional IDs** (`ScriptId`, `ItemId`, `ExprId`, `BindingId`) and keeping byte offsets in separate `SourceMap` / `HtmlSourceMap` tables ensures that editing `<div>` markup or formatting whitespace yields identical `HtmlStructure` / `HirFile` / `ModuleSummary` values, triggering **Salsa early cutoff**.
2. **Function body edits** that do not change a module's exported types (or a classic script's top-level `ClassicScriptSummary`) recompute only that body's CFG/type query; `ModuleSummary` and `HtmlGlobalSummary` compare equal to the prior revision, leaving downstream importers and subsequent `<script>` tags cached.

### Proposed Cargo Workspace Layout

Modeled on `rust-analyzer` and Astral's `ty` (inside `astral-sh/ruff`), splitting Salsa DB supertraits across crates to avoid a monolithic "god object" and keep incremental Rust rebuilds fast:

```text
crates/
  lyze_db/         # Core Salsa Db traits, VFS, SourceFile, FileKind, FileId, JsUnit, Durability, LineIndex (UTF-8 <-> UTF-16)
  lyze_syntax/     # Pure oxc_parser / oxc_jsdoc + html5gum custom Emitter (NO Salsa dep); isolates parser churn
  lyze_hir/        # Owned arena-free HIR / Semantic Index, HtmlStructure, HtmlSourceMap, ModuleSummary, ClassicScriptSummary, SourceMap
  lyze_resolve/    # WHATWG ImportMap layer (url + json-spanned-value) + oxc_resolver over overlay VFS, ESM/CJS dual-mode
  lyze_types/      # Interned Ty arena/IDs, subtyping, CFG narrowing, inference, ES+DOM builtin stubs, HtmlGlobalSummary & .d.ts loader
  lyze_check/      # Checker orchestration, non-type static analyses, importmap/script validation, diagnostic accumulators
  lyze_ide/        # LSP-agnostic IDE queries across .js & .html (hover, completions, goto-def, references, inlay hints)
  lyze_server/     # lsp-server + gen-lsp-types + crossbeam-channel main loop, worker pool & cancellation
  lyze_cli/        # Binary entrypoint (`lyze check`, `lyze lsp`), clap, ignore/rayon (.js & .html), terminal/JSON/SARIF
```

---

## 3. Prior Art & Post-Mortems

Learning from existing JS and dynamic-language checkers prevents the most expensive architectural dead ends:

### 3.1 Case Studies

- **Ezno (`kaleidawave/ezno`, Rust JS/TS checker):**
  - *Architecture:* Evaluator-based ("abstract interpreter") checker that symbolically executes JS with types, tracking non-deterministic control-flow branches and imperative side effects. Intentionally rejects `tsc`'s unsound `any` escape hatches.
  - *Wins:* High precision on narrowing, `Proxy`, `RegExp`, and side-effect-aware tree-shaking. Demonstrated **binary serialized definition files** (~14× faster cold context initialization than parsing text `.d.ts`).
  - *Pitfalls:* Text `.d.ts` parsing is a cold-start bottleneck; npm `@types/*` packages heavily rely on complex TS type-level metaprogramming that clashes with an imperative soundness-first evaluator.

- **STC (`dudykr/stc`, SWC TypeScript Checker in Rust):**
  - *Architecture:* Clean-room Rust rewrite aiming for 100% drop-in `tsc` parity.
  - *Why it stalled:*
    1. **No formal spec:** `tsc` *is* the spec; reverse-engineering years of undocumented quirks and heuristics against a moving target proved unsustainable.
    2. **Borrow checker vs. cyclic type graphs:** Recursive, mutually-referential, shared-mutable TS type graphs fought Rust ownership (`Rc<RefCell<T>>` and lifetime friction).
    3. **Scope & burnout:** Full `tsc` parity requires institutional scale.

- **TypeScript & `typescript-go` (Project Corsa / TypeScript 7.0):**
  - *Architecture:* Direct idiomatic port of `tsc` from TypeScript to **Go** (not a clean-room rewrite), retaining flag-packed AST/type structs and 20,000+ conformance tests for ~10× faster execution and shared-memory parallelism.
  - *Why Go over Rust:* Porting cyclic parent-pointer ASTs and high-churn recursive checker graphs maps naturally to Go's concurrent GC without re-architecting for Rust's borrow checker.
  - *Lesson for `lyze`:* Because `lyze` is green-field in Rust (not porting `tsc`), design **flat indexed arenas + interned `TypeId` handles** from day one—never cyclic pointer graphs.

- **Flow (Meta, OCaml):**
  - *Evolution:* Started with global whole-program type inference to minimize annotations → suffered severe **"action-at-a-distance"** errors and poor multi-file scaling.
  - *Fix:* Pivoted in two stages: **Types-First (2020)** (module-boundary signatures for parallel file checking) and **Local Type Inference / LTI (2021–2023)** (predictable, localized inference inside scopes).

- **Biome v2 ("Biotype", June 2025) & Oxc (`tsgolint` / `tsrs`):**
  - **Biome v2** (with Vercel) built a pragmatic, localized Rust type synthesizer specifically for high-value type-aware lint rules (`noFloatingPromises`, `useAwaitThenable`) without trying to reimplement all of `tsc`.
  - **Oxc** initially avoided writing a clean-room Rust TS checker, shipping `oxlint --type-aware` via **`tsgolint`** (wrapping `typescript-go` / TS 7.0; stable v7 July 2026). In November 2026, Oxc incubated **`tsrs`** (a collaborative Rust *port* of TypeScript with Cloudflare, VoidZero, and MS TS coordination) showing 5–8× faster checking and 60–70% lower peak memory.

- **Modern Rust Dynamic-Language Checkers: Astral `ty` (`ty 1.0`, Dec 2026) & Meta `pyrefly`:**
  - Both solve the closest real-world analogue to `lyze` (gradual/dynamic language, Rust core, unified CLI + LSP):
  - **`ty` (formerly Red Knot):** Uses **Salsa** with fine-grained sub-module memoization, cycle recovery/fixed-point iteration for circular imports & recursive types, a **per-file semantic index** (local use-def chains & CFG built without cross-file queries), and **`mdtest`** (inline Markdown integration tests with isolated in-memory VFS).
  - **`pyrefly`:** Uses a **custom module-level incremental engine** (exports → bindings → solve) with early cutoffs and explicit non-DAG cycle handling, hitting 1.8M+ LOC/s batch throughput and `<10ms` IDE updates.

### 3.2 Synthesized Do's & Don'ts for `lyze`

- **DO** build one unified Rust engine shared by `lyze check` and `lyze lsp`.
- **DO** use **interned `TypeId`s and flat indexed arenas** (no cyclic `Rc<RefCell<T>>` graphs).
- **DO** build a **per-file semantic index** (bindings, use-def chains, local CFG) *before* cross-file queries.
- **DO** enforce a **module export signature boundary** (`ModuleSummary`) with early cutoff.
- **DO** design for **cycles from day one** (circular JS imports and recursive types/functions).
- **DO** pre-bake/serialize built-in stdlib definitions for fast cold start.
- **DON'T** chase bug-for-bug `tsc` parity or Turing-complete conditional/mapped types early (STC/Ezno trap).
- **DON'T** build unconstrained global whole-program inference (Flow action-at-a-distance trap).

---

## 4. Parsing, AST/CST & Error Recovery

### 4.1 Parser Comparison Matrix

| Criterion | `oxc_parser` (+ `oxc_ast`, `oxc_jsdoc`) | `biome_js_parser` (`biome_rowan`) | `swc_ecma_parser` | `tree-sitter-javascript` | Custom Parser |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Tree Model** | Typed AST (distinct `BindingIdentifier`, `IdentifierReference`, `AssignmentTarget`) | Lossless Green/Red CST (`rowan`) | Owned ESTree-aligned AST | Untyped C-runtime GLR CST | Custom |
| **Allocation** | Bump arena (`oxc_allocator` / `bumpalo`) with `'ast` lifetime | Ref-counted immutable Green trees (`Arc`) | Heap-allocated owned structs | C heap tree + Rust wrapper | Owned / Arena |
| **Parse Speed** | **Fastest** (~3× SWC, ~5× Biome) | ~5× slower than Oxc (lossless CST overhead) | Fast (~1/3 Oxc) | Fast incremental; slower cold + FFI | High effort |
| **Spec & `.d.ts`** | ES2025+, Stage 3+, TS/JSX/`.d.ts` (Test262-driven) | ES + TS + JSX/TSX | Very high (battle-tested) | JS/JSX only (separate grammar for TS/`.d.ts`) | Huge edge-case tail |
| **Error Recovery** | Good (statement/block resync, `miette`-ready errors; not lossless) | **Best-in-class** (typed `JsBogus*` nodes, built for IDE editing) | Basic/moderate | **Strong** (GLR `ERROR`/`MISSING` nodes) | Full control |
| **Comments / JSDoc** | `Program::comments` + lazy `oxc_jsdoc` crate | First-class token trivia | Out-of-band `Comments` trait | Comment CST nodes | Custom |
| **Crates.io Health** | **Excellent** (modular, actively published `0.x`) | **Caveat:** crates.io publishes lag monorepo (git deps common) | Good, heavier compile footprint | C compiler (`cc`) build dep | Zero deps, huge maintenance |

### 4.2 Recommendation & Key Mitigations

**Adopt `oxc_parser` + `oxc_ast` + `oxc_span` + `oxc_allocator` + `oxc_jsdoc`**, strictly isolated inside `lyze_syntax`:

1. **Arena-to-HIR Ownership Boundary (Zero `unsafe`):**
   - `oxc_ast::ast::Program<'a>` carries an invariant `'a` lifetime tied to `oxc_allocator::Allocator` and **cannot** be stored in Salsa (`Send + Sync + 'static`).
   - **Rule:** Never `transmute` to `'static`. Inside a single Salsa parse-and-lower query, create a local `Allocator::default()`, parse the file, lower immediately into owned ID-based `HirFile` + `ModuleSummary` + `SourceMap`, and drop the arena.
2. **Isolate Oxc `0.x` Churn:**
   - Oxc releases breaking `0.x` AST updates frequently. Keeping all `oxc_ast`/`oxc_parser` imports inside `lyze_syntax` (and lowering in `lyze_hir`) shields the type checker and LSP from upstream AST refactors.
3. **Mid-Keystroke LSP Error Recovery:**
   - Because `oxc_parser` is an AST parser rather than a lossless CST like `biome_js_parser`, incomplete expressions such as `foo.`, `arr.map(x => x.`, or unclosed calls may produce partial/dropped AST nodes.
   - **Mitigation:** In `lyze_ide` completion handlers, pair AST lookup with a lightweight **backward token/text scan** at the cursor offset (detecting trailing `.`, `?.`, or partial member identifiers) and ephemeral single-file re-parsing (sub-millisecond in `oxc_parser`).
4. **Spans, Line Indexing & Incremental Buffers:**
   - `oxc_span::Span` uses compact `u32` UTF-8 byte offsets (8 bytes total, up to 4 GiB files).
   - Share a single **`line-index`** utility (from `rust-analyzer`, in `lyze_db`) for bidirectional `(byte_offset <-> LineCol)` conversion in both UTF-8 and UTF-16.
   - Optionally use **`ropey`** in the LSP document buffer layer for $O(\log N)$ `textDocument/didChange` mutations before snapshotting to `Arc<str>`.
5. **Evaluating `oxc_semantic`:**
   - Useful as a reference or fast initial scope check, but building `lyze`'s own per-file semantic index/CFG directly during HIR lowering avoids fighting mismatched invariants for JS hoisting, TDZ, and flow-sensitive narrowing.

### 4.3 First-Class HTML Parsing & Script Extraction (`html5gum`)

Empirically compared Rust HTML parsers against crates.io metadata and source code (2026-12-29):

| Crate | Verified Version | Normal Deps | Byte Spans | Verdict for `lyze_syntax` |
| :--- | :--- | :--- | :--- | :--- |
| **`html5gum`** | `0.9.2` (Nov 2026, 3M+ dl, MIT) | **0** (`#![forbid(unsafe_code)]`) | Native `Span<usize>` exact byte offsets | **Recommended** (with custom `Emitter`) |
| `html5ever` | `0.40.1` (Sep 2026) | 3 (`markup5ever`, `memchr`, `log`) | Drops raw source byte offsets on `TreeSink` | Reject (breaks LSP/diagnostic spans) |
| `lol_html` | `3.0.3` (Oct 2026) | 11 (`cssparser`, `selectors`, etc.) | Streaming rewriter model | Reject (heavy deps & rewriter overhead) |
| `biome_html_parser` | `0.7.3` (Nov 2026, 878 dl) | 11 `biome_*` + `biome_rowan` | Full lossless CST | Reject (duplicates `rowan` alongside `oxc`, heavy churn) |
| `tree-sitter-html` | `0.23.2` (Nov 2024) | `tree-sitter-language` + `cc` build dep | Byte spans | Reject (C build dep, no WHATWG entity decoding) |
| `tl` / `html5tokenizer` | `0.7.8` / `0.5.2` | 0 | Byte spans | Reject (2–3+ years stale, weak recovery) |

**Key WHATWG & Architecture Rules (isolated in `lyze_syntax`):**
1. **Custom `Emitter` over `DefaultEmitter`:** `html5gum`'s `DefaultEmitter` allocates a `BTreeMap` per start tag and merges attribute name+value spans. A minimal custom `Emitter` skips non-`<script>`/`<base>`/`<template>` tags with zero map allocations and records exact `AttributeValue` spans separately (needed for `<script src>` / `<base href>` diagnostics & go-to-definition).
2. **Full WHATWG Script Rawtext & Entity Compliance:** `html5gum`'s `src/machine.rs` implements the full `ScriptData` + single/double-escaped (`<!--`, `<script>`, `</script>`) state machine. Entities are **not** decoded inside `<script>` rawtext, but **are** decoded in attributes (`src`, `href`, `type`).
3. **Zero-Copy Raw Slicing (Avoiding NUL Drift):** WHATWG replaces literal NUL (`\0`) with `U+FFFD` (1→3 bytes), which shifts byte offsets if reading the tokenizer's decoded buffer. Slice `&html[body_start..body_end]` directly into `oxc_parser`; mapping back to host `.html` byte offsets is then exact $O(1)$ addition (`host_span = Span::new(base + local.start, base + local.end)`), converted to UTF-8/UTF-16 via the single `LineIndex` on the real `.html` `SourceFile`.
4. **Script Classification (`type` attribute):** Match WHATWG MIME Sniffing's 16 ASCII case-insensitive JavaScript MIME types (plus omitted/`""`) → `ScriptKind::Classic`; `"module"` → `Module`; `"importmap"` → `ImportMap`; `"speculationrules"` → `SpeculationRules`; anything else (`"application/ld+json"`, `"text/template"`) → `Data` (ignored by JS checker).
5. **`<template>`, Comments & `<base href>`:** Track `<template>` nesting depth (`in_template: true` scripts are excluded from `HtmlGlobalSummary` and `ImportMap`). HTML comments never emit scripts. Only the **first** valid `<base href>` outside `<template>`/comments wins; store `base_href` plus its offset-free DOM ordinal relative to scripts (`base_href_before_script: Option<u32>`) in `HtmlStructure` so out-of-order `<base>` after `<script type="importmap">` is detected without breaking early cutoff.
6. **Mid-Keystroke EOF Recovery:** Unclosed `<script>const x = 1; x.` finalizes at EOF (`body_span = body_start..html.len()`), allowing `oxc_parser` + backward token-context completion to work seamlessly inside unclosed tags. Unclosed attribute quotes emit a recovery diagnostic without panicking.

---

## 5. Incremental Computation Engine

### 5.1 Salsa vs. Custom Incremental Engine

| Dimension | Modern Salsa (`salsa` `0.29.x`) | Custom Module-Level Engine (`pyrefly`) | Flow `types-first` |
| :--- | :--- | :--- | :--- |
| **Precedents** | `rust-analyzer`, Astral `ty` | Meta `pyrefly` | Meta `Flow` |
| **Granularity** | Fine-grained (query / function / expression) | Module / file level | Module boundary |
| **Plain-JS Fit** | **Strongest fit.** Plain JS lacks mandatory export annotations, so `lyze` must infer exports from bodies; Salsa's early cutoff + durability prevents cascades automatically. | Strong batch speed, coarser per-edit recompute; still needs manual export-cutoff engineering. | Not viable as a requirement for unannotated JS (requires explicit export annotations). |
| **Memory** | Higher memoization overhead; bounded via `#[salsa::tracked(lru = N)]` + compact interned IDs. | Tighter manual memory control. | Low memory, high user annotation burden. |

**Verdict:** Use **modern Salsa (`salsa` `0.29.x`)** with **`ModuleSummary` and `HtmlGlobalSummary` early-cutoff firewalls** and a **first-class `FileKind` + `JsUnit` model** (modeled on `rust-analyzer`'s `HirFileId` + `SpanMap`, rejecting VS Code/Volar-style fake virtual `.js` VFS files):
- `#[salsa::input]` for `SourceFile` (`FileKind::{Js, Jsx, Dts, Html}`) and workspace config.
- `JsUnit::{Standalone(SourceFile), Embedded { host: SourceFile, script: ScriptId }}` unifies standalone `.js` files (1 unit) and `.html` files ($N$ script units) through the exact same lowering, checking, and IDE query pipeline with **zero synthetic VFS URIs**.
- `#[salsa::interned]` for symbols, strings, `Ty` values, and **`HostContextId`** (`Standalone` vs. `HtmlHost(SourceFile)` carrying both `HtmlGlobalSummary` and `Option<ImportMapId>`).
- `#[salsa::tracked]` for derived queries (`parse_html`, `lower_unit`, `module_summary`, `html_global_summary`, `document_import_map`, `infer_body`) with `lru = N` on heavy body-level CFG/inference caches.
- `#[salsa::accumulator]` for side-effect-free diagnostics collected across queries.

### 5.2 Durability Tiers

Assign explicit durability to inputs so editing user JS/HTML files never re-validates stdlib or `node_modules`:
- **`Durability::HIGH` (or `NEVER_CHANGE`):** Bundled ES + Browser/DOM stdlib stubs / pre-serialized `.d.ts`, `node_modules`, `@types/*`.
- **`Durability::MEDIUM`:** `package.json`, `jsconfig.json`, `tsconfig.json`, resolver settings.
- **`Durability::LOW`:** Active workspace `.js` / `.mjs` / `.cjs` / `.jsx` / `.html` / `.htm` source files.

### 5.3 Cycle Handling (Circular Imports & Recursive JS Types)

JavaScript permits circular ESM/CJS imports and mutually recursive functions/types—**never assume a DAG**.
- Salsa panics on dependency cycles by default, but supports **fixed-point iteration** on `#[salsa::tracked]` queries via `cycle_initial` and `cycle_fn`:
  - `cycle_initial` supplies the starting provisional value (e.g., bottom `Never` or prior provisional guess).
  - `cycle_fn` combines/widens successive results monotonically over a bounded-height lattice until reaching a fixed point.
  - Pair Salsa's built-in safety cap (~200 iterations) with a pragmatic widening fallback (e.g., widen to `Unknown` / `Dynamic` on runaway type recursion) so checking never panics.
- Salsa tracks a thread-blocking DAG across parallel workers to detect cross-thread cycles safely without deadlocking.

### 5.4 Parallel CLI Execution & Interactive LSP Cancellation

- **Batch CLI (`lyze check`):** Populate workspace inputs → take a single frozen read-only `let snapshot = db.snapshot();` **before** entering `rayon` → check files via `files.par_iter()`. Never call `db.snapshot()` inside a running query, and drop all snapshots before mutating inputs.
- **Interactive LSP (`lyze lsp`):** The single-threaded main loop owns mutable DB/VFS state; worker threads execute read-only queries on `db.snapshot()`. When `didChange` bumps a `LOW` input, stale worker queries hit Salsa cancellation checkpoints (`unwind_if_revision_cancelled()`), unwind safely with a cancellation payload, and return LSP `RequestCancelled` (`-32800`).

---

## 6. Type System, Inference & Control-Flow Analysis

### 6.1 Inference Paradigm Comparison

| Paradigm | Examples | Strengths for Plain JS | Weaknesses / Risks | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| **Bidirectional Typing + Local Type Inference (LTI)** | TypeScript, Flow LTI, `ty` | Predictable, fast, easy to incrementalize, strong error locality, native contextual callback typing (`.map(x => x + 1)`), aligns with JSDoc/`.d.ts`. | Doesn't infer unannotated function params from distant cross-file call sites automatically. | **Core engine.** |
| **Hindley-Milner (HM)** | Hegel | Clean principal inference on pure functional code. | Breaks down on structural subtyping, overloads, mutable objects, coercions; Hegel was archived. | **Reject as core.** |
| **Algebraic Subtyping / Biunification** | `MLsub`, `Simple-sub`, legacy Flow | Principal inference with structural subtyping & recursive types. | Global constraint graphs cause action-at-a-distance errors, unreadable giant unions/intersections, poor incremental caching. | **Borrow selectively** (local bound simplification only, not global graphs). |
| **Abstract Interpretation / Dataflow** | `TAJS`, Ezno | High precision on dynamic JS, heap aliasing, prototype mutation. | State-space explosion on large codebases; hard to produce concise hover types or consume `.d.ts`. | **Reject as core.** Borrow lightweight intra-procedural mutation tracking only. |

### 6.2 Shared Interned `Ty` IR Design

Plain-JS inference, JSDoc annotations, and `.d.ts` declarations all lower into **one immutable, interned `Ty` / `TypeId` IR** (never keeping separate `.d.ts` AST types alive):

- **Core Variants:** Primitives (`Number`, `String`, `Boolean`, `BigInt`, `Symbol`), literal types, `Null`, `Undefined`, `Void`, `Never`, `Unknown`, `Any`, `Error`, `Union`, `Intersection`, `Object` (sorted structural property map + optional/readonly + optional index signature), `Function(SignatureId)`, `Overloaded(SmallVec<[SignatureId; 2]>)`, `Array(TypeId)`, `Tuple`, `Promise(TypeId)`, `ClassInstance(ClassId)`, `TypeParam`, `KeyOf(TypeId)`, `IndexedAccess { object: TypeId, index: TypeId }`.
- **Overloads:** Represented explicitly as ordered `SignatureId` lists (`Ty::Overloaded`), **not** as `Union` or `Intersection` of functions. Resolution tries signatures in declaration order (first match wins), keeping callback contextual typing and `signatureHelp` clean.
- **`keyof T` & Indexed Access `T[K]`:** Reduced **eagerly** at lowering/resolution time whenever `T` and `K` are concrete (`keyof { a: number, b: string }` → `"a" | "b"`). Kept symbolic (`Ty::KeyOf`/`Ty::IndexedAccess`) only when involving an uninstantiated `TypeParam` or cyclic alias, then reduced upon instantiation with a depth/cycle cap.
- **Gradual Typing & Graceful Degradation Distinction:**
  - `Ty::Any` — explicit user `any`.
  - `Ty::Dynamic(DynamicReason::UnsupportedDts | UnannotatedParam | ExternalUrl)` — behaves like `Any` at assignability/call boundaries so unmodeled `@types/*` internals, loose-mode unannotated JS params, or remote HTTP/HTTPS CDN imports (`https://esm.sh/...`) **never spam false positives or trigger network I/O**, while remaining distinguishable in hover (`any /* unmodeled mapped type */`, `any /* external URL */`) and telemetry/tests.
  - `Ty::Unknown` — safe top type requiring narrowing before use (strict-mode unannotated params, explicit `unknown`).
  - `Ty::Error` — reserved strictly for parse/resolution failures to suppress cascading errors.

### 6.3 Inferring Unannotated JavaScript Cleanly

- **Functions:** Synthesize return types from `return` statements (normalizing/simplifying unions and widening mutable literals). Keep unannotated functions monomorphic by default; use explicit JSDoc `@template` / `.d.ts` generics for polymorphism.
- **Higher-Order Callbacks (`.map`, `.filter`, `.reduce`, `Promise.then`):** Two-pass contextual inference:
  1. Infer type params from receiver and non-callback arguments (`Array<number>`).
  2. Push expected parameter types top-down into callback lambdas (`x: number`).
  3. Synthesize callback return type (`U`) to instantiate remaining type params.
- **Readable Display Types:** Deduplicate and absorb union subtypes (`string | "a"` → `string`), widen literals on mutable bindings (`let`, mutable object fields, array elements) while keeping literals on `const`, discriminants, and contextual positions, and cap giant display expansions cleanly.

### 6.4 Control-Flow-Based Type Narrowing (CFA)

Build a **compact per-function CFG + use-def semantic index** (closer to Astral `ty` than TypeScript's raw backward pointer-chasing) inside each body query—owned, arena-free, and Salsa-cacheable:

1. **Narrowing Predicates (in implementation order):**
   - `typeof x === / !== "string" | "number" | "boolean" | "undefined" | "object" | "function" | "bigint" | "symbol"`
   - Strict & loose equality: `x === null`, `x !== undefined`, `x == null` (narrows `null | undefined`), literal equality `x === "ok"`
   - Truthiness / falsiness: `if (x)`, `!x`, `&&`, `||`, `??`, ternary `c ? a : b`
   - Discriminated unions: `x.kind === "foo"`, `switch (x.tag)` (correlated property places where reassigning `x` invalidates `x.kind`)
   - `x instanceof Ctor` and `"prop" in x`
   - `Array.isArray(x)`, JSDoc/TS type predicates (`x is T`), assertion functions (`asserts x`)
2. **Assignments & Loops:** Reassignment replaces the reaching definition and invalidates dependent member narrowings (`obj.prop`). Loops use **bounded fixed-point iteration** (2–3 passes, then widen to base/union type) to guarantee termination.
3. **Closures Capturing Mutable Variables:** Preserve narrowing for `const` bindings inside closures defined after a guard; pessimistically reset narrowing to the base declared type for mutable `let`/`var` bindings inside closures.

### 6.5 Pragmatic Handling of JavaScript Edge Cases

| JS Feature / Edge Case | Pragmatic Strategy for `lyze` |
| :--- | :--- |
| **Object mutation & expando properties** | Track sequential local initialization mutations (`const o = {}; o.a = 1;`) within the same block until first escape/closure; afterward require an index signature or explicit type rather than unbounded silent widening. |
| **Spread `{...a, ...b}` & `Object.assign`** | Model spread directly as merged structural objects (later keys override earlier; optional spreads yield optional/union properties); handle `Object.assign` via builtin intrinsic rule. |
| **Arrays & tuples** | Homogeneous arrays widen to `T[]`; infer tuples in const/contextual/destructuring positions; track empty `[]` element evolution locally until first `.push()` or escape. |
| **Classes, prototypes & `this`** | Nominal brand for `instanceof` & private `#fields`, structural compatibility for public shape; synthesize instance fields from constructor `this.x = ...` assignments; lexically bind `this` in arrows and receiver-bind in methods. |
| **Hoisting & TDZ** | Pre-resolve `function` declarations and `var` bindings across enclosing scopes (`var` starts `undefined`); flag `let`/`const`/`class` reads strictly before declaration in CFG as TDZ errors. |
| **`async` / `await` / `Promise`** | Wrap `async` return `T` into `Promise<Awaited<T>>`; `await expr` unwraps `PromiseLike<T>` → `T`. |
| **Destructuring & optional chaining** | Desugar `{ a = 1, b: c }` / `[x, y]` stripping `undefined` when defaults exist; `a?.b?.()` branches via CFG yielding `T | undefined`. |
| **Excess property checking** | Apply only to **fresh inline object literals** checked against a known contextual type (bypassed when target has an index signature); drop freshness once assigned to a variable. |
| **Tiered strictness** | Support `default` (pragmatic plain JS: high-confidence errors, low false positives) and `--strict` (strict nullability, `unknown` for unannotated params). |

### 6.6 HTML Script Execution Model, Scopes & Browser/DOM Semantics

To treat `.html` as a true first-class host without violating Principle 3 (Locality Over Global Cleverness):
- **Authoritative Parse Mode:** `<script>` attributes select `oxc_span::SourceType::script()` (classic: non-strict unless `"use strict"`, top-level `this === window`, top-level `await` is a `SyntaxError`) vs. `SourceType::module()` (`type="module"`: strict mode, top-level `this === undefined`, isolated lexical scope, top-level `await`, ESM imports via document import map).
- **Classic Global & Lexical Environment (ECMAScript 16.1.7 `GlobalDeclarationInstantiation`):** Extract a lightweight `ClassicScriptSummary` (top-level `var`/`function` and lexical `let`/`const`/`class` names + types — *not* body CFGs) for each classic inline and `<script src>` unit and fold them into **`HtmlGlobalSummary`** in deterministic two-phase browser execution order:
  1. Synchronous (blocking) classic scripts in DOM order.
  2. `defer` classic scripts in DOM order (catches real runtime bugs where an inline blocking script runs *before* a preceding `<script defer src="a.js">`!).
  3. `<script type="module">` scripts (isolated module scopes that can read `HtmlGlobalSummary` and Browser/DOM globals).
  - **Real Runtime Bugs Caught:** Duplicate top-level `let`/`const`/`class` across classic `<script>` tags, `let` + `var` collisions, and `HasRestrictedGlobalProperty` shadowing (`let window`).
  - **`async` & `nomodule`:** Do not assume `async` classic scripts execute before later scripts (emit an ordering warning if later scripts depend on globals only declared in an `async` script). Check `nomodule` scripts in their own legacy classic group so they don't collide with modern scripts.
- **Multi-HTML / Standalone `.js` Context:** Keep `parse` and `lower_unit` independent of host HTML; parameterize cross-file checking via interned `HostContextId` (`Standalone` vs. `HtmlHost(SourceFile)`). In `lyze check`, check standalone `.js` once under `Standalone` and validate each HTML host's contracts via `ClassicScriptSummary`/`ModuleSummary` (avoiding $O(H \times F)$ full re-checks). In `lyze lsp`, pick a deterministic host (active open `.html` tab if any, else sorted first referencing `.html`, else `Standalone`).
- **Phased HTML-Aware DOM Ergonomics:** Phase 1 ships a compact compiled-in Browser/DOM stub (including a minimal `HTMLElementTagNameMap` so `document.querySelector("input")` infers `HTMLInputElement | null`). Inline `onclick="..."` handlers (without legacy `with`-style `form`/`document` scope chain magic) and `document.getElementById("known-id")` narrowing are deferred to Phase 2 opt-in; legacy `window.<id>` DOM-clobbering globals remain disabled by default.

### 6.7 Staged Type System Rollout
- **Stage 1 (MVP):** Interned `Ty` primitives/literals/unions/objects/functions/arrays/tuples/classes, Phase 1 ES + curated Browser/DOM stubs, bidirectional + contextual typing, per-function CFG narrowing (`typeof`, equality, truthiness, discriminated unions, `instanceof`, `in`), `ClassicScriptSummary` / `HtmlGlobalSummary` two-phase classic scope modeling, local `const o = {}` / `const a = []` / constructor `this.x = ...` tracking.
- **Stage 2 (Real-World JS & HTML):** Generic instantiation + two-pass callback inference, exhaustiveness (`never`), excess property freshness, TDZ checks, closure de-narrowing, bounded loop fixed-points, JSDoc + 80/20 `.d.ts` lowering, opt-in inline `on*` / `getElementById` narrowing.
- **Stage 3 (Advanced Precision):** Type predicates (`x is T`), assertion functions, `Awaited<T>`, targeted mapped/conditional type evaluation for stdlib/`@types/*`, optional intra-module call-site hint propagation.

---

## 7. Module Resolution, Import Maps, Built-ins, `.d.ts` & JSDoc

### 7.1 Module Resolution (`oxc_resolver`) & WHATWG Import Maps

Layer a **dedicated WHATWG Import Map resolver** (`url` `2.5` + `json-spanned-value` `0.2.2`) in front of **`oxc_resolver`** (`11.25.1`, `ResolverGeneric<Fs: FileSystem>`) inside `lyze_resolve`:

**Node / Bundler Resolution (`oxc_resolver`):**
- Implements full Node ESM/CJS resolution, `package.json` `exports` (conditional exports & `*` subpath patterns), `imports` (`#` subpaths), `type`, `node_modules` traversal, and `jsconfig.json`/`tsconfig.json` auto-discovery (`extends`, `paths`, `baseUrl`, `references`, `${configDir}`).
- **Dual-mode ESM/CJS:** Share one internal `Cache` across configured `ResolverGeneric` instances via `clone_with_options`:
  - ESM (`import`/`export`): `condition_names: ["node", "import"]`
  - CJS (`require`): `condition_names: ["node", "require"]`
  - Declaration lookup (`.d.ts` / `@import`): prepend `"types"` (`["types", "import"|"require", "node", "default"]`).
- **`@types/*` fallback:** When runtime resolution lands on `.js`/`.mjs`/`.cjs` with no sibling `.d.ts`, check `package.json` `"types"`/`"typings"`, `exports` `"types"`, and `node_modules/@types/<pkg>` (mangling `@scope/pkg` → `scope__pkg`).
- **Overlay VFS & Cache Lifecycle (Verified `oxc_resolver 11.25.1` API):** Implement `oxc_resolver::FileSystem` backed by `lyze_db`'s VFS so unsaved/dirty LSP buffers overlay `std::fs`. Note that unlike the JS binding, **the Rust `ResolverGeneric` API has no public `clear_cache()` method** — cache lifecycle is tied to the resolver instance. Keep normal `didChange` text edits completely isolated from resolver recreation; recreate/swap the resolver instance only on file create/delete/rename (`didChangeWatchedFiles`) or `package.json`/`jsconfig.json`/`tsconfig.json` edits.

**WHATWG HTML Import Maps & Browser URLs (in front of `oxc_resolver`):**
- Parse `<script type="importmap">` raw slices with `json-spanned-value` (`0.2.2`) and normalize URLs with `url` (`2.5`) into a Salsa-tracked `NormalizedImportMap` (`ImportMapId`), completely independent of `oxc_resolver`'s cache.
- **Full Spec Coverage (incl. Multiple Import Maps — Baseline Dec 2026: Chromium 133, Safari 18.4, Firefox 162):**
  - Support `imports`, `scopes`, and `integrity`, sorting specifier keys in descending code-unit order (longest prefix first) with strict trailing-slash matching (`"pkg/": "./vendor/pkg/"`).
  - Implement WHATWG **`merge existing and new import maps`** (**first-wins** for already-defined or already-resolved specifiers; warn on shadowed keys in later importmaps).
  - Respect active `<base href>` at evaluation time (warn if `<base href>` appears *after* an import map).
  - Emit spanned diagnostics for invalid JSON, non-trailing-slash prefix mismatches, non-URL-like `scopes`/`integrity` keys, and unresolvable local targets.
- **Browser URL → Local VFS Mapping:**
  - `./` and `../` resolve relative to the document directory (or active `<base href>`), stripping `?query#hash` fragments when looking up VFS paths.
  - Root-relative `/assets/app.js` resolves against a configurable `webRoot` (default: nearest workspace root with `jsconfig.json`/`package.json`/`.git`, falling back to the HTML file's directory).
  - Mapped targets resolve strictly against the overlay VFS (no silent Node `exports`/extensionless fallback unless opted in via config).
  - Remote `http://`/`https://` URLs (e.g., `https://esm.sh/...`) degrade cleanly to `Ty::Dynamic(DynamicReason::ExternalUrl)` with **zero network I/O** (Phase 2 opt-in local `.d.ts` URL mapping in `jsconfig.json`).
- **Propagating Import Maps to External Modules:** Key module resolution on `resolve_specifier(db, from_file, specifier, import_map: Option<ImportMapId>)` (carried inside `HostContextId::HtmlHost`) so `<script type="module" src="./main.js">` and its transitive ESM imports honor the host HTML's import map with zero cross-talk between multiple HTML pages.

### 7.2 Staged Hybrid Strategy for Built-ins, `.d.ts` & JSDoc

Do **not** attempt full `lib.es*.d.ts` + `lib.dom.d.ts` (~20k–24k+ lines, ~1–1.5 MB) + `@types/*` text parsing on Day 1.

| Phase | Built-ins & Stdlib | `.d.ts` Support | JSDoc Support |
| :--- | :--- | :--- | :--- |
| **Phase 1 (MVP)** | Compiled-in curated **ES + Browser/DOM stubs** (~200–500 lines): ES core (`Object`, `Array<T>`, `String`, `Number`, `Boolean`, `Function`, `Promise<T>`, `Map`, `Set`, `RegExp`, `Date`, `Error`, `Math`, `JSON`, `Symbol`, `console`, iterators) + Browser/DOM for `.html` (`window`, `self`, `globalThis`, `document`, `Node`, `Element`, `HTMLElement`, `Document`, `EventTarget`, `Event`/`MouseEvent`/`KeyboardEvent`/`InputEvent`, `fetch`/`Request`/`Response`/`Headers`, `URL`/`URLSearchParams`, `localStorage`/`sessionStorage`, `setTimeout`/`requestAnimationFrame`, `customElements`, compact `HTMLElementTagNameMap`). Instant `<100ms` cold start. | None (optional hand-curated Node stubs like `fs`, `path`). | `@type`, `@param` (incl. `[opt=default]`), `@returns`/`@return`, `@deprecated`. |
| **Phase 2 (Practical JS & HTML)** | Expanded ES2015–ESNext + deeper DOM/Web & opt-in Node presets (`jsconfig.json` `"lib"`). | **80/20 `.d.ts` subset loader** for `lib.es*.d.ts`, npm packages shipping `.d.ts`, and popular `@types/*`. | `@typedef` (+ `@property`), `@callback`, `@template` (w/ bounds), `@import` (TS 5.5+), `@satisfies`, `@augments`/`@extends`, `@overload`, `@this`. |
| **Phase 3 (Long Tail)** | Versioned ES + `lib.dom.d.ts` stdlib **pre-serialized to a binary snapshot** (eliminating `lib.dom.d.ts` cold-parse latency, per Ezno). | Deeper type-level evaluation (distributive conditionals, `infer`, mapped `as` remapping, template literals, full declaration merging). | Full `.d.ts` type syntax inside JSDoc `{...}` expressions & inline casts. |

**The 80/20 `.d.ts` Subset (Phase 2):**
- *Include:* Primitives, literals, unions/intersections, arrays/tuples, object/index signatures, optional/`readonly`, interfaces, type aliases, classes, ambient `declare` items, `export`/`import type`/`export =`, generics with bounds & defaults (`<T extends U = D>`), function/method **overloads**, `this` params, `typeof`, `keyof`, `T[K]`, basic `interface` declaration merging.
- *Defer (degrade to `Ty::Dynamic(UnsupportedDts)`):* Recursive/distributive conditional types + `infer`, mapped type modifier/key remapping (`-?`, `as`), template literal types & string intrinsics, full namespace+class+function merging, `declare global`.

### 7.3 JSDoc Parsing Details
- Use **`oxc_jsdoc`** (lazy `OnceCell` parsing, strips `*` margins, preserves spans) during HIR lowering to attach leading `/** ... */` blocks to declarations and inline `/** @type {...} */ (expr)` casts.
- `oxc_jsdoc` extracts tag structure and raw `{type}` slices, not typed ASTs: feed `{type}` slices into a lightweight type-expression parser (either `oxc_parser` on a synthetic `type _ = <expr>` or a small dedicated parser supporting Closure/JSDoc shorthands like `?T`, `!T`, `...T`, `Array.<T>`), carefully remapping spans back to the original file offsets (handling CRLF and stripped `* ` prefixes).
- Resolve `@import { Foo } from './types.js'` through `oxc_resolver` with `"types"` condition enabled; register `@typedef`/`@callback` in module-local type scope.

---

## 8. LSP Implementation, Neovim Integration & CLI UX

### 8.1 Rust LSP Ecosystem (2025–2026)

| Crate | Paradigm | Status (2025–2026) | Notes |
| :--- | :--- | :--- | :--- |
| **`lsp-server`** | Sync JSON-RPC over `crossbeam-channel` | **Active & stable** (`rust-analyzer`, Astral `ty`) | Full control over main loop, worker pool, cancellation, and Salsa snapshots; no Tokio needed. |
| **`gen-lsp-types`** | LSP types generated from official metamodel | **Active** (`ribru17/gen-lsp-types`) | Adopted by `rust-analyzer` and `tower-lsp-server` (2026); distinguishes `null` vs omitted, derives `Copy`/`Eq`/`Hash`/`Default`, clean unions. |
| **`tower-lsp-server`** | Async trait-based (`LanguageServer`) | **Active** (`tower-lsp-community` fork; v0.22–v0.24+) | Good choice if using Tokio; migrated from `ls-types` toward `gen-lsp-types`. |
| **`async-lsp`** | Async Tower middleware (`oxalica/async-lsp`) | **Active** | Strict notification ordering and composable layers. |
| **`tower-lsp`** / **`lsp-types`** | Legacy async / hand-written types | **Stalled / unmaintained** | **Avoid for green-field servers.** |

**Recommendation:** Pair **`lsp-server`** + **`gen-lsp-types`** + **`crossbeam-channel`** worker pool:
- Type checking is CPU-bound, not I/O-bound; avoiding Tokio eliminates `Arc<Mutex<...>>` / `spawn_blocking` friction.
- Single-threaded main loop processes `didChange` / `$/cancelRequest` immediately with zero lock contention; worker pool executes read-only IDE queries on immutable `db.snapshot()` instances.

### 8.2 Core LSP Protocol Mechanics & Feature Priority

1. **Incremental Sync:** Advertise `TextDocumentSyncKind::INCREMENTAL`; apply range edits on the main loop before committing the new Salsa revision.
2. **Position Encoding (`utf-8` vs `utf-16`):**
   - Negotiate via LSP 3.17 `general.positionEncodings` / `capabilities.positionEncoding`.
   - **Neovim Multi-Client Gotcha:** If `lyze` selects `utf-8` while another attached JS server (e.g., `eslint`, `vtsls`) uses `utf-16`, Neovim warns: `Found buffers attached to multiple clients with different position encodings.`
   - **Solution:** Honor the client's preference order and support both `utf-8` and `utf-16` cleanly via `line-index` (with `utf-16` fallback).
3. **Diagnostics:** Support **pull diagnostics** (`textDocument/diagnostic` with `resultId`/`Unchanged` caching, LSP 3.17) plus fallback **push diagnostics** (`textDocument/publishDiagnostics`) for older clients and workspace checks.
4. **File Watching:** Register `workspace/didChangeWatchedFiles` dynamically for workspace edits, `package.json`, `jsconfig.json`/`tsconfig.json`, and external VCS switches (`git checkout`), ignoring noisy `node_modules` bursts.
5. **Capability Rollout Order & Embedded `.html` UX:**
   - *MVP:* Incremental sync, diagnostics (pull + push, `diagnostic.source = "lyze"`), `hover` (inferred types + JSDoc, resolved `<script src>` / importmap paths), `definition` (JS symbols, `<script src>` → `.js`, importmap targets → `.js`).
   - *Signature JS/HTML Inferencer UX:* **`inlayHint`** (surfaces inferred types inside `.js` and inline `<script>` tags!), `completion` (member `.`, identifiers, import specifiers, `<script src>` paths, importmap paths).
   - *Next Tier:* `signatureHelp` (`(`, `,`), `references` (across `.js` and `.html`), `documentSymbol` / `workspace/symbol`, `codeAction`.
   - **`.html` Multi-LSP Rules:** Return `null` gracefully for `hover`/`definition`/`completion` when the cursor is in HTML markup outside `<script>` tags, and **never advertise `documentFormattingProvider` / `documentRangeFormattingProvider`** for `.html` (leave formatting to `html`/Prettier/Biome).

### 8.3 Neovim 0.11+ Integration

Neovim 0.11+ natively supports declarative server configs via `vim.lsp.config()` and `vim.lsp.enable()` (no `nvim-lspconfig` boilerplate required):

```lua
-- ~/.config/nvim/lsp/lyze.lua
return {
  cmd = { "lyze", "lsp" },
  filetypes = { "javascript", "javascriptreact", "html" },
  root_markers = { "jsconfig.json", "tsconfig.json", "package.json", ".git" },
  capabilities = {
    general = {
      positionEncodings = { "utf-16", "utf-8" }, -- matches co-attached html/eslint/emmet/vtsls servers
    },
  },
}
```

Enable in `init.lua`:
```lua
vim.lsp.enable({ "lyze" })
```

Built-in Neovim 0.11+ ergonomics & debugging:
- Default mappings work immediately (`gra` code action, `grn` rename, `grr` references, `grt` type def, `gO` symbols, `<C-s>` signature help).
- Enable inlay hints on `LspAttach`: `vim.lsp.inlay_hint.enable(true, { bufnr = 0 })` (and note virtual-text diagnostics are opt-in in Neovim 0.11 via `vim.diagnostic.config({ virtual_text = true })`).
- Coexists cleanly on `html` buffers alongside `vscode-html-language-server`, `emmet_language_server`, and `tailwindcss` (`diagnostic.source = "lyze"`, negotiated `utf-16`, no HTML formatting hijack).
- Debug with `:checkhealth vim.lsp`, `:lsp info`, `vim.lsp.set_log_level("debug")`, and `:edit $HOME/.local/state/nvim/lsp.log`.

### 8.4 CLI UX (`lyze check`) & Diagnostic Reporting

- **CLI Parsing:** `clap` (derive) with subcommands `lyze check [paths...]` and `lyze lsp`, flags `--strict`, `--format=human|json|sarif`, `--watch`, `--quiet`, `--max-diagnostics`.
- **File Discovery:** `ignore` (BurntSushi/ripgrep — respects `.gitignore`, `.ignore`, globs, parallel walking) discovering `.js`, `.jsx`, `.mjs`, `.cjs`, **`.html`, and `.htm`** by default and feeding them into `lyze_db` + `rayon`.
- **Diagnostic Rendering:** `oxc_diagnostics` (`miette`-based with multi-threaded `DiagnosticService`) or `ariadne` (excellent multi-line/overlapping type-mismatch spans). Add `serde-sarif` for GitHub Code Scanning / CI integration.
- **Watch Mode (`--watch`):** `notify` + `notify-debouncer-full` feeding changed paths into the same incremental Salsa DB used by `lyze lsp`.
- **Exit Codes:** `0` = clean (warnings allowed unless `--deny-warnings`), `1` = analysis/type errors found, `2` = fatal CLI/config/I/O error.

---

## 9. Static Analysis & Testing / Verification Strategy

### 9.1 High-Value Non-Type Static Analyses (Free with Scope + CFG + Types)

Without reimplementing all of ESLint, `lyze` can catch high-signal bugs directly from its CFG and inferred types:
1. **Unreachable code** (post-`return`/`throw`/`break`/`continue`, dead narrowed branches).
2. **Unused variables, parameters, and imports** (honoring `_` prefix, with quick-fix code actions).
3. **Temporal Dead Zone (TDZ)** violations (`let`/`const`/`class` read before initialization).
4. **Possible `null`/`undefined` dereference** (member access or call on nullable narrowed union).
5. **Missing `await` / floating `Promise`** (unawaited promise in `if (promise)`, discarded async calls, `await` on non-promise).
6. **Wrong arity** (too few or too many arguments to statically known functions/constructors).
7. **Impossible comparisons & conditions** (`===` between disjoint types, `typeof x === "strng"` typos, always-truthy `{}`/`[]` conditions).

### 9.2 Multi-Layered Testing & Benchmarking Pyramid

1. **Inline Expectation Tests (`mdtest`-style, primary type-checker suite):**
   - Modeled on Astral `ty`: Markdown files containing prose, optional TOML config, and multi-file JS **and HTML** (````html`) code blocks with inline expectations (`// revealed: number`, `// error: ...` inside `<script>` tags, plus HTML-comment markers for attribute/importmap diagnostics) executed against an isolated in-memory VFS + fresh Salsa DB per test. Support an auto-update env flag (`LYZE_UPDATE_TESTS=1`).
2. **IDE / LSP Cursor Fixtures (`$0` Convention):**
   - Modeled on `rust-analyzer` / TS Fourslash: multi-file in-memory specs (`//- /index.html`, `//- /main.js`, `//- /util.js`) with `$0` marking cursor position inside `.js`, inline `<script>`, `<script src="$0">`, `<script type="importmap">`, and HTML markup (asserting graceful `null`) for `hover`, `definition`, `completion`, `inlayHint`, `signatureHelp`, and `references`.
3. **Snapshot Testing (`insta`):**
   - Lock down CLI diagnostic rendering (`human`, `json`, `sarif`), HIR dumps, inferred `ModuleSummary` signatures, and type display formatting.
4. **In-Process LSP Protocol End-to-End Tests:**
   - Use `lsp-server`'s `Connection::memory()` pair in-process (plus stdio smoke tests) to verify `initialize` → `didOpen` → incremental `didChange` → `diagnostic`/`hover`/`inlayHint` → `$/cancelRequest` → `shutdown`.
5. **Conformance, Real-World Corpus & Fuzzing:**
   - Validate parser/lowering sanity against **Test262** fixtures.
   - Run `lyze check` against a curated corpus of real-world plain-JS open-source repos to measure **crash/panic rate (target: 0)**, **false-positive rate**, and cold/incremental latency.
   - Fuzz parser lowering and incremental LSP UTF-16 offset math with **`cargo-fuzz`**.
6. **Benchmarking (`divan`):**
   - Prefer **`divan`** (`#[divan::bench]`) for built-in heap allocation tracking (bytes & counts), thread-contention visibility, and CI regression tracking (reserve `criterion` only for deep statistical micro-benchmarks).

---

## 10. Suggested Implementation Milestones

1. **Milestone 0 — Workspace Skeleton & Test Harness:** Cargo workspace crates, `lyze_db` (Salsa + VFS + `FileKind::{Js, Jsx, Dts, Html}` + `JsUnit` + `line-index`), `lyze_syntax` (`oxc_parser` + `html5gum` custom `Emitter` extractor), `mdtest`-style runner (supporting `.js` and `.html`), `clap` CLI stub (`lyze check` / `lyze lsp`).
2. **Milestone 1 — HIR, HTML Extraction, Scopes, Diagnostics & `lyze check` MVP:** AST→HIR lowering + `SourceMap`, `HtmlStructure`/`HtmlSourceMap` early cutoff, per-unit bindings/scopes, basic static checks (syntax errors, unresolved refs, unused bindings, TDZ, unreachable code, malformed `<script>`/`<script type="importmap">` JSON), `ignore` + `rayon` CLI walker discovering `.js`/`.html` with `oxc_diagnostics`/`ariadne` output.
3. **Milestone 2 — Single-File Type Inference, Narrowing & HTML Script Scopes:** Interned `Ty` IR, Phase 1 compiled-in ES + curated Browser/DOM stubs (with compact `HTMLElementTagNameMap`), bidirectional inference, per-function CFG & core narrowing (`typeof`, equality, truthiness, discriminated unions, `instanceof`, `in`), two-phase `ClassicScriptSummary` / `HtmlGlobalSummary` (catching cross-`<script>` `let`/`const` collisions and `defer` ordering bugs), local `const o = {}` / `[]` / class constructor `this` tracking.
4. **Milestone 3 — Multi-File Resolution, WHATWG Import Maps & `ModuleSummary` Firewall:** WHATWG Import Map layer (`url` + `json-spanned-value`, incl. multiple import maps & `<base href>`) in front of `oxc_resolver` over overlay VFS, `HostContextId` propagation to `<script src>` / `<script type="module" src>`, `DynamicReason::ExternalUrl`, ESM/CJS export signature extraction, Salsa early cutoff, fixed-point cycle handling for circular imports/types.
5. **Milestone 4 — `lyze lsp` & Neovim Integration (JS + HTML):** `lsp-server` + `gen-lsp-types` main loop + worker pool + Salsa snapshot cancellation, incremental sync, UTF-8/UTF-16 negotiation, pull/push diagnostics (`source = "lyze"`), `hover`, `definition` (including `<script src>` & importmap jumps), and **`inlayHint`** across `.js` and `.html` buffers (with clean Neovim 0.11+ multi-LSP coexistence).
6. **Milestone 5 — JSDoc, `.d.ts` 80/20 Subset & Rich IDE UX:** `oxc_jsdoc` + type-expression parser, `@param`/`@returns`/`@type`/`@typedef`/`@template`/`@import`, 80/20 `.d.ts` loader with `Ty::Dynamic(UnsupportedDts)` fallback, member `.` & importmap completions (with broken-syntax fallback), `signatureHelp`, cross-`.js`/`.html` `references`, and `--watch`/JSON/SARIF outputs.

---

## 11. Consolidated References

### Prior Art & Post-Mortems
- **Ezno:** https://github.com/kaleidawave/ezno | https://kaleidawave.blog/ezno-in-23/
- **STC & SWC:** https://github.com/dudykr/stc | https://github.com/dudykr/public-stc | https://github.com/swc-project/swc | https://kdy1.dev
- **TypeScript / `typescript-go` (Corsa / TS 7.0):**
  - https://github.com/microsoft/typescript-go
  - https://devblogs.microsoft.com/typescript/a-10x-faster-typescript/
  - https://devblogs.microsoft.com/typescript/announcing-typescript-native-previews/
  - https://devblogs.microsoft.com/typescript/announcing-typescript-7-0/
- **Flow (Types-First & LTI):** https://medium.com/flow-type | https://flow.org/blog/ | https://flow.org/en/docs/libdefs/
- **Biome v2 ("Biotype"):**
  - https://biomejs.dev/blog/vercel-partners-biome-type-inference/
  - https://biomejs.dev/blog/biome-v2/
  - https://arendjr.nl/blog/2025/05/biome-type-inference/
  - https://biomejs.dev/internals/architecture/
- **Oxc (`tsgolint` & `tsrs`):**
  - https://oxc.rs/blog/2026-07-22-type-aware-linting-stable
  - https://oxc.rs/blog/2026-11-17-faster-type-aware-linting-with-tsrs
- **Astral `ty` (formerly Red Knot):**
  - https://github.com/astral-sh/ty | https://github.com/astral-sh/ruff
  - https://astral.sh/blog/ty | https://astral.sh/blog/ty-1.0
- **Meta `pyrefly`:** https://github.com/facebook/pyrefly | https://pyrefly.org/ | https://pyrefly.org/blog

### Parsing, CST/AST & Offset Utilities
- **Oxc Crates & Docs:**
  - https://oxc.rs/docs/guide/usage/parser.html | https://oxc.rs/docs/contribute/parser.html
  - https://github.com/oxc-project/oxc/tree/main/crates/oxc_parser
  - https://github.com/oxc-project/oxc/tree/main/crates/oxc_jsdoc
  - https://crates.io/crates/oxc_parser | https://crates.io/crates/oxc_ast | https://crates.io/crates/oxc_semantic | https://crates.io/crates/oxc_jsdoc
  - https://docs.rs/oxc_span | https://docs.rs/oxc/latest/oxc/ast_visit/utf8_to_utf16/index.html
- **Biome / Rowan / SWC / Tree-sitter:**
  - https://crates.io/crates/biome_js_parser | https://crates.io/crates/biome_js_syntax | https://crates.io/crates/rowan
  - https://crates.io/crates/swc_ecma_parser | https://docs.rs/swc_ecma_parser
  - https://tree-sitter.github.io/tree-sitter/ | https://crates.io/crates/tree-sitter-javascript
- **Resilient Parsing & Buffers:**
  - https://matklad.github.io/2023/05/21/resilient-ll-parsing-tutorial.html
  - https://crates.io/crates/line-index | https://github.com/rust-lang/rust-analyzer/tree/master/lib/line-index
  - https://crates.io/crates/ropey | https://crates.io/crates/bumpalo

### Incremental Computation & Compiler Architecture
- **Salsa:** https://github.com/salsa-rs/salsa | https://crates.io/crates/salsa | https://docs.rs/salsa | https://salsa-rs.github.io/salsa/
- **`rust-analyzer` Architecture & Testing:**
  - https://github.com/rust-lang/rust-analyzer
  - https://rust-analyzer.github.io/book/contributing/architecture.html
  - https://rust-analyzer.github.io/book/contributing/testing.html
  - https://github.com/rust-lang/rust-analyzer/blob/master/crates/rust-analyzer/src/main_loop.rs

### Type Inference & Control-Flow Analysis Papers
- Pierce & Turner (2000), *Local Type Inference*, ACM TOPLAS (POPL '98 / TOPLAS 2000).
- Dunfield & Krishnaswami (2021), *Bidirectional Typing*, ACM Computing Surveys 54(5).
- Chaudhuri, Vekris, Goldman, Roch & Levi (2017), *Fast and Precise Type Checking for JavaScript* (Flow), OOPSLA 2017: https://doi.org/10.1145/3133872 | https://arxiv.org/abs/1708.08021
- Parreaux (2020), *The Simple Essence of Algebraic Subtyping* (`Simple-sub`), ICFP 2020: https://doi.org/10.1145/3409006 | https://github.com/LPTK/simple-sub | https://github.com/LPTK/simpler-sub | https://github.com/hkust-taco/mlscript
- Bierman, Abadi & Torgersen (2014), *Understanding TypeScript*, ECOOP 2014: https://doi.org/10.1007/978-3-662-44202-9_11
- Jensen, Møller & Thiemann (2009), *Type Analysis for JavaScript* (`TAJS`), SAS 2009, LNCS 5673.

### HTML Parsing, Import Maps, Script Semantics & Embedded LSP
- **WHATWG & ECMAScript Specs:**
  - HTML Script Processing Model (`<script>`, `defer`, `async`, `nomodule`, classic vs. module): https://html.spec.whatwg.org/multipage/scripting.html
  - HTML Tokenization (`script data` & double-escaped states): https://html.spec.whatwg.org/multipage/parsing.html#script-data-double-escaped-state
  - HTML Import Maps & `merge existing and new import maps` (PR #10528, Baseline Dec 2026): https://html.spec.whatwg.org/multipage/webappapis.html#import-maps | https://html.spec.whatwg.org/multipage/webappapis.html#merge-existing-and-new-import-maps
  - HTML Event Handler Content Attributes & Named Access on `Window`: https://html.spec.whatwg.org/multipage/webappapis.html#event-handler-content-attributes | https://html.spec.whatwg.org/multipage/nav-history-apis.html#named-access-on-the-window-object
  - WHATWG MIME Sniffing (JavaScript MIME types): https://mimesniff.spec.whatwg.org/#javascript-mime-type
  - ECMAScript `16.1.7 GlobalDeclarationInstantiation`: https://tc39.es/ecma262/#sec-globaldeclarationinstantiation
  - MDN `<script type="importmap">` & Modules: https://developer.mozilla.org/en-US/docs/Web/HTML/Reference/Elements/script/type/importmap | https://developer.mozilla.org/en-US/docs/Web/JavaScript/Guide/Modules
- **Rust HTML, URL & Spanned-JSON Crates (verified 2026-12-29):**
  - `html5gum` (`0.9.2`): https://crates.io/api/v1/crates/html5gum | https://crates.io/crates/html5gum | https://github.com/untitaker/html5gum
  - `url` (`2.5`): https://crates.io/crates/url | https://docs.rs/url/latest/url/
  - `json-spanned-value` (`0.2.2`): https://crates.io/crates/json-spanned-value | https://docs.rs/json-spanned-value/0.2.2
  - Evaluated alternatives: `html5ever` (`0.40.1`, https://crates.io/crates/html5ever), `lol_html` (`3.0.3`, https://crates.io/crates/lol_html), `biome_html_parser` (`0.7.3`, https://crates.io/crates/biome_html_parser), `tree-sitter-html` (`0.23.2`, https://crates.io/crates/tree-sitter-html), `tl` (`0.7.8`, https://crates.io/crates/tl), `html5tokenizer` (`0.5.2`, https://crates.io/crates/html5tokenizer)
- **Embedded Language LSP Prior Art:**
  - VS Code Embedded Languages: https://code.visualstudio.com/api/language-extensions/embedded-languages/background
  - Volar: https://volarjs.dev/ | https://github.com/volarjs/volar.js
  - TypeScript DOM Manipulation / `HTMLElementTagNameMap`: https://www.typescriptlang.org/docs/handbook/dom-manipulation.html

### Module Resolution, `.d.ts` & JSDoc
- **`oxc_resolver` & Alternatives:** https://crates.io/crates/oxc_resolver | https://docs.rs/oxc_resolver/ | https://docs.rs/rspack-resolver/
- **Node.js Resolution Specs:** https://nodejs.org/api/esm.html | https://nodejs.org/api/packages.html
- **TypeScript Libs, Declaration Merging & JSDoc:**
  - https://github.com/microsoft/TypeScript/blob/main/src/lib/es5.d.ts
  - https://www.typescriptlang.org/docs/handbook/declaration-merging.html
  - https://www.typescriptlang.org/docs/handbook/jsdoc-supported-types.html

### LSP, Neovim, CLI, Diagnostics & Testing Crates
- **LSP Protocol & Crates:**
  - https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/
  - https://crates.io/crates/lsp-server | https://docs.rs/lsp-server/latest/lsp_server/
  - https://github.com/ribru17/gen-lsp-types | https://crates.io/crates/gen-lsp-types
  - https://github.com/tower-lsp-community/tower-lsp-server | https://crates.io/crates/tower-lsp-server
  - https://github.com/tower-lsp-community/ls-types | https://crates.io/crates/ls-types
  - https://github.com/oxalica/async-lsp | https://docs.rs/async-lsp/latest/async_lsp/
  - Legacy (avoid): https://crates.io/crates/tower-lsp | https://crates.io/crates/lsp-types
- **Neovim LSP:** https://neovim.io/doc/user/lsp.html | https://github.com/neovim/nvim-lspconfig
- **CLI, Diagnostics & File Watching:**
  - https://crates.io/crates/clap | https://crates.io/crates/ignore
  - https://docs.rs/oxc_diagnostics/latest/oxc_diagnostics/ | https://docs.rs/miette/latest/miette/ | https://crates.io/crates/ariadne | https://crates.io/crates/codespan-reporting
  - https://crates.io/crates/serde-sarif | https://crates.io/crates/notify | https://crates.io/crates/notify-debouncer-mini | https://crates.io/crates/notify-debouncer-full
- **Testing & Benchmarking:**
  - https://crates.io/crates/insta
  - https://github.com/nvzqz/divan | https://nikolaivazquez.com/blog/divan/
