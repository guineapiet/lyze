#!/usr/bin/env bash
# Unified two-tier verification gate for `lyze-rs`:
#
#   ./tools/verify_all.sh --fast   Pre-commit gate:
#     0. Lean 4 mechanized kernel gate (formal/)
#     1. cargo fmt --all -- --check
#     2. cargo clippy --workspace --all-targets -- -D warnings
#     3. cargo test --workspace
#     4. cargo build --release --bin lyze
#     5. node tools/fuzz_v8_soundness.mjs --iterations 500 --seed 0x5EED --lyze-bin ./target/release/lyze
#     6. node tools/fuzz_metamorphic.mjs --iterations 100 --seed 0x5EED --lyze-bin ./target/release/lyze (M1..M9)
#     7. python3 tools/fuzz_lsp_incremental.py --episodes 15 --steps 15 --seed 42 --lyze-bin ./target/release/lyze
#     8. python3 tools/historical_bugs.py --lyze-bin ./target/release/lyze (if present)
#     9. ./tools/corpora.sh check --quick --bin ./target/release/lyze (if present)
#
#   ./tools/verify_all.sh --full   Pre-release proof suite:
#     Steps 1-4 above, plus:
#     5. 2,000 V8 differential soundness seeds
#     6. 300 metamorphic iterations
#     7. 50 stateful incremental LSP episodes
#     8. python3 tools/historical_bugs.py --lyze-bin ./target/release/lyze (if present)
#     9. ./tools/corpora.sh check --quick --bin ./target/release/lyze (if present)

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="--fast"
if (( $# > 0 )); then
  case "$1" in
    --fast|--full)
      MODE="$1"
      shift
      ;;
    -h|--help)
      sed -n '2,20p' "$0"
      exit 0
      ;;
    *)
      echo "usage: $0 [--fast | --full]" >&2
      exit 2
      ;;
  esac
fi

if (( $# > 0 )); then
  echo "error: unexpected trailing arguments: $*" >&2
  exit 2
fi

T0="$(date +%s)"
step() {
  echo ""
  echo "================================================================================"
  echo "[verify_all $MODE] $*"
  echo "================================================================================"
}

step "0. Lean 4 mechanized kernel gate (formal/)"
LAKE_BIN=""
if command -v lake >/dev/null 2>&1; then
  LAKE_BIN="$(command -v lake)"
elif [[ -x "$HOME/.elan/bin/lake" ]]; then
  LAKE_BIN="$HOME/.elan/bin/lake"
fi
if [[ -n "$LAKE_BIN" ]]; then
  "$LAKE_BIN" --dir formal build
else
  echo "SKIP: lake not found in PATH or ~/.elan/bin/lake"
fi

step "1. Formatting check (cargo fmt --all -- --check)"
cargo fmt --all -- --check

step "2. Lint check (cargo clippy --workspace --all-targets -- -D warnings)"
cargo clippy --workspace --all-targets -- -D warnings

step "3. Full test suite (cargo test --workspace)"
cargo test --workspace

step "4. Release build (cargo build --release --bin lyze)"
cargo build --release --bin lyze

if [[ "$MODE" == "--fast" ]]; then
  step "5. Differential V8 runtime soundness fuzzer (500 seeds)"
  node tools/fuzz_v8_soundness.mjs --iterations 500 --seed 0x5EED --lyze-bin ./target/release/lyze

  step "6. Metamorphic soundness law fuzzer (100 iterations, M1..M9)"
  node tools/fuzz_metamorphic.mjs --iterations 100 --seed 0x5EED --lyze-bin ./target/release/lyze

  step "7. Stateful incremental LSP equivalence fuzzer (15 episodes x 15 steps)"
  python3 tools/fuzz_lsp_incremental.py --episodes 15 --steps 15 --seed 42 --lyze-bin ./target/release/lyze

  if [[ -d "$ROOT/../bs/benchmarks/historical_bugs" ]]; then
    step "8. Historical OSS bug-fix benchmark (45 pairs)"
    python3 tools/historical_bugs.py --lyze-bin ./target/release/lyze
  fi

  if [[ -d "$ROOT/../bs/.cache/corpora" || -d "$ROOT/.cache/corpora" || -n "${LYZE_CORPUS_DIR:-}" ]]; then
    step "9. Real-world JS & HTML corpora ratchet (--quick)"
    ./tools/corpora.sh check --quick --bin ./target/release/lyze
  fi
else
  step "5. Differential V8 runtime soundness fuzzer (2,000 seeds)"
  node tools/fuzz_v8_soundness.mjs --iterations 2000 --seed 0x5EED --lyze-bin ./target/release/lyze

  step "6. Metamorphic soundness law fuzzer (300 iterations)"
  node tools/fuzz_metamorphic.mjs --iterations 300 --seed 0x5EED --lyze-bin ./target/release/lyze

  step "7. Stateful incremental LSP equivalence fuzzer (50 episodes x 15 steps)"
  python3 tools/fuzz_lsp_incremental.py --episodes 50 --steps 15 --seed 42 --lyze-bin ./target/release/lyze

  if [[ -d "$ROOT/../bs/benchmarks/historical_bugs" ]]; then
    step "8. Historical OSS bug-fix benchmark (45 pairs)"
    python3 tools/historical_bugs.py --lyze-bin ./target/release/lyze
  else
    step "8. Historical OSS bug-fix benchmark (SKIPPED — ../bs/benchmarks/historical_bugs not found)"
  fi

  if [[ -d "$ROOT/../bs/.cache/corpora" || -d "$ROOT/.cache/corpora" || -n "${LYZE_CORPUS_DIR:-}" ]]; then
    step "9. Real-world JS & HTML corpora sweep (--quick)"
    ./tools/corpora.sh check --quick --bin ./target/release/lyze
  else
    step "9. Real-world JS & HTML corpora sweep (SKIPPED — no corpus dir found)"
  fi

  if [[ -d "$ROOT/../bs/.cache/test262/test/language" ]]; then
    step "10. TC39 Test262 conformance gate (fast)"
    python3 tools/test262_conformance.py --mode fast --lyze-bin ./target/release/lyze
  else
    step "10. TC39 Test262 conformance gate (SKIPPED — ../bs/.cache/test262/test/language not found)"
  fi
fi

ELAPSED=$(( $(date +%s) - T0 ))
echo ""
echo "================================================================================"
echo "[verify_all $MODE] ALL GATES PASSED (${ELAPSED}s)"
echo "================================================================================"
