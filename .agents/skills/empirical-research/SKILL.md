---
name: empirical-research
description: Runs evidence-backed technical research for `lyze` (`lyze-rs`). Activate whenever evaluating a new ask, feature proposal, dependency or crate choice, performance optimization, `.d.ts`/JSDoc/type-system tradeoff, or uncertain design hypothesis.
---

# Empirical Research

## Purpose & Core Rule

Never evaluate new asks, APIs, crate choices, or performance/accuracy claims from intuition or stale memory alone.

Every research output must:
1. Evaluate the idea against **both** [`.agents/skills/design-principles/SKILL.md`](../design-principles/SKILL.md) (`/design-principles`) and [`.agents/skills/project-goals/SKILL.md`](../project-goals/SKILL.md) (`/project-goals`).
2. Back every decision-shaping claim with **empirical verification**—measured behavior, inspected source/crate metadata, or verified primary specs.

---

## Workflow

### Step 1 — Frame the Decision, Triage External Reports & State Falsifiable Hypotheses

Before searching or coding, write down:
- **Decision / Ask:** What exact question are we answering, and what milestone or subsystem does it affect?
- **Bug Triage & Anti-Loosening Check (mandatory for bug/dogfood/corpus reports):** Reproduce every reported issue first with `lyze check`, `lyze explain <file>[:<line>:<col>]`, `lyze lsp`, and live V8 (`node -e ...`), then classify it explicitly:
  - *True Bug:* Fixing it sharpens types, matches ECMA-262/WHATWG/MDN/V8 runtime behavior, or removes a genuine false positive without losing precision.
  - *Loosening Trap (REJECT):* Any change that would silence an error by weakening required `@param` arity, allowing untyped `[]`/`{}`/literals into rigid `@template T`, relaxing `--strict` unannotated-parameter checks, or degrading types to `Any`/`Dynamic`/`Unknown`.
- **Candidate Options:** At least two alternatives—**always include *defer / do nothing*** (or reject if the ask is a loosening trap).
- **Falsifiable Hypotheses:** 2–5 concrete claims that an experiment, inspection, or primary source can prove or disprove (e.g., *"`oxc_parser` recovers enough of `foo.` to identify `foo` as the receiver"*, not *"error recovery is good"*).

### Step 2 — Alignment Check Against Project Skills & Prior Research

Load before forming a recommendation:
- `.agents/skills/design-principles/SKILL.md` (`/design-principles`)
- `.agents/skills/project-goals/SKILL.md` (`/project-goals`)
- The relevant section(s) of `RESEARCH.md` (architecture, prior art, crates, milestones, and references).

Map each candidate option to:
- **Supports:** Which principles and goals it advances.
- **Tensions / Risks:** Where it bends a principle, pulls scope forward, adds dependency churn, or risks a known trap (e.g., `stc`/Ezno `.d.ts` parity spiral, Flow action-at-a-distance, cyclic mutable graphs).

If an option conflicts with `/project-goals` or `/design-principles`, call it out explicitly instead of smoothing it over.

### Step 3 — Choose & Execute the Strongest Feasible Empirical Check

Use the highest tier of evidence that is practical for the question:

1. **Runnable code / spike / test (strongest)**
   - Minimal isolated unit/integration test or throwaway spike proving actual runtime behavior.
   - **Type-flow provenance inspection (`lyze explain`):** Whenever investigating a surprising diagnostic, unexpected `unknown`/`Dynamic` fallback, narrowing failure, or inference change on JS or HTML, run `lyze explain <file>:<line>:<col>` (or `lyze explain <file>` for file-level hotspots and binding timelines) to inspect exact `TypeId`, nominal chain, `open` status, `DynamicReason`, flow timeline, and summary guards before proposing fixes.
   - **Epistemic non-collapse measurement (`lyze check --stats` / `./tools/corpora.sh check --quick`):** Record before/after error counts **alongside** `concrete %`, `dynamic %` (by `DynamicReason`), `unknown %`, `error %`, and `never %` so error reductions are empirically proven not to come from collapsing types to `Dynamic`/`Any`/`Unknown`.
   - Inline `mdtest`-style type fixtures (both ````js` and ````html` fenced blocks, `// revealed: ...`, `// error: ...`) or `$0` cursor IDE fixtures (including `//- /index.html`).
   - Parser error-recovery probes on incomplete/broken syntax (`foo.`, `arr.map(x => x.`, unclosed calls, unclosed `<script>`, malformed `<script type="importmap">`).
   - Scratch benchmark with `divan` (`#[divan::bench]`) capturing wall time **and** heap allocations/counts.
   - In-process `lsp-server` `Connection::memory()` probe for protocol/cancellation behavior.
   - *Hygiene:* Keep spikes isolated (e.g., temporary scratch path or branch) and remove throwaway artifacts before concluding so `git status` is clean.

2. **Direct codebase / corpus / crate inspection**
   - Verify exact crate names, current crates.io versions, feature flags, public APIs, MSRV, license, transitive deps, and maintenance activity.
   - Check incremental compile impact or binary size when adding/swapping dependencies.
   - Inspect real-world JS corpus behavior (false-positive rate, panic count, `.d.ts` patterns, cold/warm latency) rather than toy snippets alone.

3. **Primary-source verification**
   - Read upstream source code, issue trackers, or changelog/release notes directly.
   - Check authoritative specs: ECMAScript, WHATWG HTML (scripts, rawtext, `<base>`, `<template>`), WHATWG MIME Sniffing, WHATWG Import Maps, Node.js ESM/CJS resolution, TypeScript JSDoc/lib `.d.ts`, LSP 3.17 specification, Neovim `:help lsp`.
   - Consult primary engineering write-ups from `ty`, `pyrefly`, `rust-analyzer`, `oxc`, `biome`, `typescript-go`, or `Flow`—always record exact URLs and dates.

> Downgrade honestly when a higher tier is blocked (e.g., no network, missing corpus, or workspace not yet bootstrapped). State what could not be checked and why.

### Step 4 — Adversarial Stress Test

Probe the proposed option against `lyze`'s hardest failure modes (test every item relevant to the decision):

- **Malformed mid-keystroke JS & HTML:** Incomplete member access (`a.`), dangling operators, unclosed parens/braces, partial JSDoc comments, unclosed `<script>` or `<script src="...`, `<script>` rawtext `<!--`/`</script>` double-escaping, literal NUL (`\0`) byte-offset drift, `<template>` inert scripts, and invalid `<script type="importmap">` JSON.
- **Circular ESM/CJS imports & dual-mode packages:** Import cycles, mixed `import`/`require`, `package.json` `exports` conditions, `@types/*` fallback.
- **Import maps, browser URLs & multi-HTML hosts:** Multiple import maps (first-wins merge), `<base href>` ordering relative to import maps, `?query`/`#hash` stripping, remote CDN URLs (`DynamicReason::ExternalUrl`, zero network I/O), and two `.html` files loading the same `.js` under different `HostContextId`s.
- **Classic vs. module `<script>` execution order:** Synchronous classic vs. `defer` vs. `async` vs. `type="module"` ordering, cross-script top-level `let`/`const`/`class` collisions, and `nomodule` isolation.
- **Recursive & pathological types:** Self-referential aliases/interfaces, mutually recursive functions, giant unions, deeply nested generics, unmodeled `.d.ts` conditional/mapped types (verify graceful degradation to `Ty::Dynamic(UnsupportedDts)`, zero panics).
- **UTF-16 vs. UTF-8 offsets:** Multi-byte chars, emoji/surrogate pairs, CRLF line endings, stripped JSDoc `* ` prefixes, and embedded `<script>` host-offset remapping.
- **Huge `.d.ts` / `node_modules` inputs:** Cold-start parse latency, peak memory, `Durability::HIGH` caching.
- **Incremental cache invalidation:** Whitespace/comment and non-script HTML markup edits (early cutoff), body-only edits vs. export/`ClassicScriptSummary` changes (`ModuleSummary` / `HtmlGlobalSummary` firewalls), Salsa cancellation (`RequestCancelled`).
- **Neovim multi-client quirks:** `positionEncodings` mismatch warnings alongside `eslint`/`vtsls`, `html` buffer coexistence (`vscode-html-language-server`, `emmet`, no HTML formatting hijack), pull vs. push diagnostics, `didChangeWatchedFiles` noise.

### Step 5 — Produce a Structured Empirical Brief

Report findings using this exact structure:

```markdown
## Question & Options
- **Ask:** <one-sentence decision>
- **Options:**
  1. <Option A>
  2. <Option B>
  3. Defer / do nothing (keep current approach)

## Principle & Goal Alignment Matrix
| Option | `/design-principles` | `/project-goals` | `RESEARCH.md` Fit / Tensions |
| :--- | :--- | :--- | :--- |
| ... | ... | ... | ... |

## Empirical Evidence
### Observed / Measured Facts
- `[MEASURED]` <exact command/test/benchmark/version, inputs, and output>
- `[INSPECTED]` <exact file/crate/upstream line or spec clause verified>

### Assumptions / Inferences
- `[INFERRED]` <reasoning extrapolated from the facts above and its limits>

## Adversarial Stress Test Notes
- <failure modes probed and outcome, or explicitly "not applicable" / "not yet testable">

## Recommendation & Reversibility
- **Recommended:** <option>
- **Why:** <concise synthesis tying evidence to principles and goals>
- **Reversibility:** High / Medium / Low — <isolation boundary and rollback path>

## What Would Change Our Mind
- <specific measurable threshold, benchmark result, or real-world failure that invalidates this choice>

## Verified References
- <exact URLs, crate versions, or repo file paths with line numbers checked in this session>
```

> **Close the feedback loop:** If empirical findings overturn an assumption in `RESEARCH.md`, `/design-principles`, or `/project-goals`, explicitly flag which document or principle needs updating instead of silently diverging from it.

---

## Validation Gate (Anti-Handwaving Checklist)

Do not report back until every box passes:

- [ ] Both `/design-principles` and `/project-goals` were read and explicitly evaluated.
- [ ] *Defer / do nothing* was included as a serious option.
- [ ] Zero unverified crate names, version numbers, feature flags, or API signatures appear in the brief.
- [ ] Every decision-shaping claim is tagged as `[MEASURED]`, `[INSPECTED]`, or `[INFERRED]`.
- [ ] For any inference/type-checker/diagnostic investigation or change, `lyze explain <file>[:<line>:<col>]` verified the actual type-flow provenance, live `node` (V8) verified runtime truth, Loosening Traps were explicitly rejected, and `lyze check --stats` / `corpora.sh` verified non-collapse (`concrete %` did not regress and `any %` did not rise to hide errors).
- [ ] Every confirmed bug or feature-interaction repro was promoted into a permanent 4-part `cargo test` in `crates/lyze_test/tests/` (exact signature + valid call + negative failing mutation + cross-feature/single-line-JSDoc interaction).
- [ ] At least one relevant adversarial failure mode was checked (or the blocker is explicitly stated).
- [ ] Throwaway spikes/scratch files were removed or isolated outside the repo (`git status` clean of scratch artifacts).
- [ ] Unchecked unknowns and concrete reversal triggers are listed explicitly.
