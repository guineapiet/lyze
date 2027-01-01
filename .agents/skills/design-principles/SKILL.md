---
name: design-principles
description: Enforces lyze-rs's durable architectural and engineering design principles—covering Salsa/HIR boundaries, pragmatic plain-JS type inference, cycle-safe Rust ownership, early cutoff, graceful degradation, and empirical verification. Activate when designing a feature, writing an RFC, structuring crates or queries, reviewing a PR/diff, or resolving architectural trade-offs in lyze.
---

# `lyze` Design Principles

Durable engineering invariants for `lyze` (`lyze-rs`): a Rust JavaScript analyzer, type inferencer/checker, and LSP server. These principles distill the architecture and prior-art lessons in `RESEARCH.md` (Ezno, STC, `typescript-go`, Flow, Biome v2, Oxc, Astral `ty`, Meta `pyrefly`) into operational rules.

---

## Core Principles

### 1. One Engine, Zero Drift
- **Rule:** `lyze check` (CLI, `--watch`, JSON/SARIF) and `lyze lsp` execute the exact same Salsa `RootDatabase` and query pipeline. Both `.js` and `.html`/`.htm` files flow through the unified `FileKind` + `JsUnit` (`Standalone` | `Embedded`) model—never fork separate lint/editor logic or create synthetic virtual-`.js` VFS URI hacks.
- **Why:** Parallel checking paths and Volar/VS Code-style virtual-file URI shims silently drift in diagnostics, resolution, and span mapping—producing bugs where CI disagrees with the editor. One frozen `db.snapshot()` serves both `rayon` batch workers and LSP request workers.
- **Litmus Test:** If this change alters a diagnostic, inferred type, or resolution rule, do `lyze check` and `lyze lsp`—on both `.js` and embedded `<script>` blocks in `.html`—reflect the identical result from one Salsa query without synthetic URIs?

### 2. Pragmatic Plain-JS First
- **Rule:** Optimize for real-world plain JavaScript, including plain HTML+JS (`<script>`, `<script type="importmap">`, curated Phase 1 Browser/DOM built-ins): high-confidence bug detection, low false positives, and crisp inferred types—not bug-for-bug `tsc` parity or Turing-complete type-level computation.
- **Why:** `tsc` is an undocumented moving spec; STC stalled chasing 100% parity, and Ezno hit friction where complex `@types/*` metaprogramming clashed with soundness-first evaluation.
- **Litmus Test:** Does this change catch a real bug or meaningfully improve plain-JS / HTML+JS DX without requiring undocumented `tsc` heuristics or recursive conditional/mapped type machinery?

### 3. Locality Over Global Cleverness
- **Rule:** Use bidirectional typing + Local Type Inference (LTI) with per-function CFG/use-def narrowing and explicit summary boundaries: `ModuleSummary` for ES/CJS modules, `ClassicScriptSummary` folded into `HtmlGlobalSummary` for classic `<script>` ordering, and interned `HostContextId` (`Standalone` | `HtmlHost`) to parameterize cross-file checking. Never concatenate whole-document ASTs/CFGs or build unconstrained whole-program constraint graphs.
- **Why:** Flow's legacy global inference caused unreadable "action-at-a-distance" errors and poor multi-file scaling until it pivoted to Types-First + LTI. Local summaries keep errors anchored where the mistake happened, avoid $O(H \times F)$ re-checks across multiple HTML pages, and make queries naturally incremental.
- **Litmus Test:** Can a developer explain why an expression got its type or error by inspecting only that function/script body and its direct `ModuleSummary` / `HtmlGlobalSummary`—without tracing distant call sites or concatenated document CFGs?

### 4. Data-Oriented, Ownership-Clean, Cycle-Safe Rust
- **Rule:** Represent IR and types with flat indexed arenas and immutable, interned IDs (`ItemId`, `ExprId`, `BindingId`, `TypeId`). Never leak `'ast` lifetimes into Salsa, never use `unsafe` lifetime transmutes, never build cyclic `Rc<RefCell<T>>` graphs, and never assume JS imports or types form a DAG.
- **Why:** Cyclic mutable graphs fight Rust's borrow checker (STC's stall; why `typescript-go` chose Go). Circular ESM/CJS imports and recursive types are valid JS; Salsa queries that can participate in cycles must define `cycle_initial` and `cycle_fn` with bounded widening.
- **Litmus Test:** Does this type/query cross a Salsa boundary as `Send + Sync + 'static` with zero `unsafe`, zero cyclic `Rc<RefCell<T>>`, and an explicit termination strategy if its dependencies form a cycle?

### 5. Strict Layering & Early Cutoff
- **Rule:** Keep `lyze_syntax` Salsa-free to isolate `oxc_parser`/`oxc_ast`/`oxc_jsdoc` and `html5gum` `0.x` API churn (with AST lowering inside `lyze_hir` completing the parser isolation boundary). Lower each transient `oxc_allocator` arena into owned HIR inside one Salsa query and drop the arena immediately. Separate stable positional HIR IDs from `SourceMap`, and offset-free `HtmlStructure` from `HtmlSourceMap`. Isolate function-body edits behind `ModuleSummary`, importmap parsing (`NormalizedImportMap`) from `oxc_resolver`, and assign explicit Salsa `Durability` tiers (`HIGH` stdlib/`node_modules`, `MEDIUM` configs, `LOW` user JS/HTML).
- **Why:** Without ID/`SourceMap` and `HtmlStructure`/`HtmlSourceMap` separation, whitespace or non-`<script>`/`<base>` HTML edits cascade through the entire graph. Without `ModuleSummary` early cutoff, editing a function body re-checks every downstream importer. Without `lyze_syntax` and importmap isolation, upstream `0.x` upgrades or importmap tweaks churn unrelated crates/caches.
- **Litmus Test:** If a user adds a newline, edits HTML markup outside `<script>`/`<base>`, or edits a non-exported line in a function body, does Salsa stop invalidation before downstream importers recompute—and can `oxc_ast` or `html5gum` change without touching `lyze_types` or `lyze_ide`?

### 6. Graceful Degradation Over Crashes or Noise
- **Rule:** Never panic on broken mid-keystroke syntax, unclosed `<script>` tags, malformed importmap JSON, malformed UTF-16 positions, unsupported `.d.ts` constructs, or runaway recursion. Keep the four gradual/error types semantically distinct:
  - `Ty::Error` — parse/resolution failure (suppresses cascading errors).
  - `Ty::Dynamic(DynamicReason::UnsupportedDts | UnannotatedParam | ExternalUrl)` — unmodeled `.d.ts`, loose-mode unannotated param, or offline remote CDN URL like `https://esm.sh/...` (suppresses false positives and network I/O while staying observable in hover/telemetry).
  - `Ty::Any` — explicit user `any`.
  - `Ty::Unknown` — safe top type requiring narrowing before use.
- **Why:** Editors constantly run on incomplete buffers (`foo.`, unclosed `<script>` tags), malformed `<script type="importmap">` JSON, remote CDN URLs, and npm packages full of advanced `.d.ts`. Collapsing these variants into one `Any` destroys diagnostic clarity and hides regressions.
- **Litmus Test:** Given an incomplete mid-keystroke buffer, unclosed `<script>` tag, malformed importmap JSON, remote URL import, or unsupported recursive `.d.ts` type, does the code return a calm degraded result with the right `Ty` variant rather than panicking, hitting the network, or spamming false positives?

### 7. Empirical Verification Over Intuition
- **Rule:** Reproduce every bug report or hypothesis empirically (`lyze check`, `lyze explain`, `lyze lsp`, live V8 `node`) before editing code—explicitly rejecting any "fix" that loosens `@template` parametricity, required `@param` arity, or `--strict` rules, or introduces internal `Ty::Any`. Back every diagnostic rule, inference refinement, and performance claim with concrete executable evidence before merging:
  - **4-part non-vacuous unit tests (banning `assert!(diags.is_empty())`-only tests):** Every type-system, JSDoc, stdlib/`.`d.ts`, narrowing, or IDE change must assert: (1) **exact inferred signature & `stats.any == 0`** (so silent collapse to `any /* ... */` or dropped JSDoc tags cannot hide behind `0` errors), (2) **valid end-to-end calls across all arities**, (3) **paired negative / fault-injection probes** that *must* fail with the expected diagnostic code, and (4) **feature-interaction & syntax coverage** (`@template` × closures/collections, multi-overload calls, single-line *and* multi-line JSDoc, ESM/CJS/HTML `<script type="importmap">`, default/`--strict-null`/`--strict`/`--certified`). Promote every external dogfood/corpus repro permanently into `crates/lyze_test/tests/`, and whenever you encounter critical existing behavior that lacks a dedicated unit test cementing it, add that unit test immediately in the same change.
  - **Independent adversarial verification:** An agent who did *not* author the code must red-team new analyzer, type-checker, or LSP logic before a milestone closes.
  - **Executable invariant, metamorphic & corpus gates:** No prose-only gates—property/invariant tests (`M1`–`M9` in `tools/fuzz_metamorphic.mjs`, `tools/fuzz_v8_soundness.mjs`), historical OSS bug recall (`tools/historical_bugs.py`), and real-world JS+HTML corpus sweeps (`tools/corpora.sh`) must run via `./tools/verify_all.sh --fast` alongside `cargo test --workspace`.
  Coordinate goals and benchmark methodology with [project-goals](../project-goals/SKILL.md), [empirical-research](../empirical-research/SKILL.md), and root [AGENTS.md](../../../AGENTS.md).
- **Why:** Happy-path or single-feature tests written by the same author miss feature-interaction bugs (e.g., `WeakMap` inside `@template T`, multi-overload `promisify(execFile)` called with 3 args, single-line multi-tag JSDoc) and pass vacuously when types silently degrade to `Dynamic`/`Any`.
- **Litmus Test:** Does this change include all 4 unit-test parts (exact signature + valid consumption + failing negative mutation + feature interaction), pass `./tools/verify_all.sh --fast`, and (for milestone logic) pass an independent red-team audit by a non-author?

### 8. Incremental, Reversible Scope
- **Rule:** Ship small vertical slices with staged built-ins/features and explicit non-goals (e.g., Phase 1 curated stdlib stubs → Phase 2 80/20 `.d.ts` subset → Phase 3 binary-serialized `.d.ts` snapshots). Prefer simple structures that are easy to delete or refine once corpus data demands it.
- **Why:** Speculative generalization delays working end-to-end feedback and locks in premature abstractions before real-world JS repos reveal what actually matters.
- **Litmus Test:** Can this change be landed as a working vertical slice with explicit deferred non-goals, without adding speculative machinery for a future phase?

### 9. Aggressive Simplification & Zero Comments
- **Rule:** Aggressively simplify code, data structures, and crate layout before moving to the next step. Keep modules focused and auditable—split monolithic files exceeding ~600–800 lines into small, single-responsibility modules (e.g., separate narrowing, calls, expressions, and statements). **Comments are banned completely in Rust source files** (`//`, `///`, `//!`, `/* */` — zero comments, zero doc comments; test fixture strings like `// error:` inside `.md` fixtures or JS test inputs are test data, not Rust comments). Delete dead code, unused helpers, unused crates, and `#[allow(dead_code)]` immediately rather than keeping them "for later."
- **Why:** Multi-thousand-line files get rubber-stamped instead of audited line-by-line; comments rot and mask unclear code; dead code and speculative stubs add maintenance drag. Small modules, self-explanatory naming, and lean types keep the codebase easy to read and refactor.
- **Litmus Test:** Is every touched file focused and under ~600–800 lines (or split cleanly), with **zero** Rust comments, **zero** dead code or unused placeholder crates/helpers, and no simpler equivalent way to achieve the same behavior?

---

## Decision & Review Procedure

Apply these steps when evaluating a design proposal, RFC, or PR:

1. **Locate the layer.** Confirm the change lives in the right crate (`lyze_db`, `lyze_syntax`, `lyze_hir`, `lyze_resolve`, `lyze_types`, `lyze_check`, `lyze_ide`, `lyze_server`, `lyze_cli`) and respects one-way dependencies.
2. **Run the litmus tests.** Walk Principles 1–9 and flag any "no" answer explicitly with the principle number and concrete violation.
3. **Check invalidation & failure paths.** Ask:
   - What happens on a whitespace-only edit or HTML markup edit outside `<script>`/`<base>`?
   - What happens on a body-only edit?
   - What happens on a circular import or recursive type?
   - What happens on `foo.` (broken syntax), an unclosed `<script>` tag, malformed importmap JSON, an offline remote URL, or an unsupported `.d.ts` type?
4. **Verify evidence & hygiene.** Confirm paired positive + negative/preservation tests, runnable invariant/corpus `cargo test` gates, and matching `$0`/`insta`/`divan` evidence; require an independent non-author red-team pass before closing a milestone. Before signing off, confirm focused modules (~600–800 lines max, split by responsibility), **zero** Rust comments (`//`, `///`, `//!`, `/* */`), **zero** dead code/`#[allow(dead_code)]`/unused crates or helpers, and no unaddressed simplification opportunity.
5. **Resolve principle conflicts explicitly.** When two principles pull in opposite directions, state the trade-off and choose the default bias below (override only with written evidence):
   - *Precision vs. Locality (2/3):* Prefer **locality** and low false positives unless a local rule fails on a common plain-JS pattern shown in real-world tests.
   - *Performance vs. Early Cutoff / Layering (5):* Keep **layering and early cutoff** unless a `divan` benchmark shows the boundary itself is the dominant bottleneck.
   - *Soundness vs. Graceful Degradation (2/6):* Prefer **graceful degradation** (`Ty::Dynamic(...)` with a visible reason) over panics or cascading false positives in plain JS; tighten behavior behind `--strict`.
   - *Completeness vs. Reversible Scope (8):* Ship the **small vertical slice** and record the deferred tail as an explicit non-goal.
