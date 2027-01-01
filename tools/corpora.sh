#!/usr/bin/env bash
# Real-world JavaScript & HTML corpora verification harness for `lyze`.
#
# Usage:
#   ./tools/corpora.sh status
#   ./tools/corpora.sh check [--quick] [--bin ./target/release/lyze] [--strict]

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

detect_corpus_dir() {
  if [[ -n "${LYZE_CORPUS_DIR:-}" && -d "$LYZE_CORPUS_DIR" ]]; then
    echo "$LYZE_CORPUS_DIR"
    return 0
  fi
  if [[ -d "$ROOT/.cache/corpora" ]]; then
    echo "$ROOT/.cache/corpora"
    return 0
  fi
  if [[ -d "$ROOT/../bs/.cache/corpora" ]]; then
    echo "$(cd "$ROOT/../bs/.cache/corpora" && pwd)"
    return 0
  fi
  return 1
}

QUICK_TARGETS=(
  "acorn/acorn/src"
  "express/lib"
  "dayjs/src"
  "three-full/src"
  "three-full/examples"
)

ALL_TARGETS=(
  "acorn/acorn/src"
  "express/lib"
  "dayjs/src"
  "axios/lib"
  "commander/lib"
  "fastify/lib"
  "koa/lib"
  "marked/src"
  "three-full/src"
  "three-full/examples"
)

CMD="${1:-status}"
if (( $# > 0 )); then
  shift
fi

QUICK=0
LYZE_BIN="$ROOT/target/release/lyze"
STRICT_FLAG=""

while (( $# > 0 )); do
  case "$1" in
    --quick)
      QUICK=1
      shift
      ;;
    --bin)
      if (( $# < 2 )); then
        echo "error: --bin requires a path" >&2
        exit 2
      fi
      LYZE_BIN="$2"
      shift 2
      ;;
    --strict)
      STRICT_FLAG="--strict"
      shift
      ;;
    -h|--help)
      sed -n '2,6p' "$0"
      exit 0
      ;;
    *)
      echo "error: unknown option: $1" >&2
      exit 2
      ;;
  esac
done

CORPUS_DIR="$(detect_corpus_dir || true)"

if [[ "$CMD" == "status" ]]; then
  if [[ -z "$CORPUS_DIR" ]]; then
    echo "[corpora] No corpus directory found (checked \$LYZE_CORPUS_DIR, .cache/corpora, ../bs/.cache/corpora)."
    exit 0
  fi
  echo "[corpora] Corpus dir: $CORPUS_DIR"
  for rel in "${ALL_TARGETS[@]}"; do
    p="$CORPUS_DIR/$rel"
    if [[ -d "$p" ]]; then
      n_js="$(find "$p" -type f \( -name '*.js' -o -name '*.mjs' -o -name '*.cjs' \) | wc -l | tr -d ' ')"
      n_html="$(find "$p" -type f \( -name '*.html' -o -name '*.htm' \) | wc -l | tr -d ' ')"
      printf "  %-24s present  (%s js, %s html)\n" "$rel" "$n_js" "$n_html"
    else
      printf "  %-24s missing\n" "$rel"
    fi
  done
  exit 0
fi

if [[ "$CMD" != "check" ]]; then
  echo "usage: $0 {status | check [--quick] [--bin PATH] [--strict]}" >&2
  exit 2
fi

if [[ -z "$CORPUS_DIR" ]]; then
  echo "[corpora] SKIP: no corpus directory found."
  exit 0
fi

if [[ ! -x "$LYZE_BIN" ]]; then
  echo "[corpora] ERROR: lyze binary not found or not executable: $LYZE_BIN" >&2
  exit 2
fi

if (( QUICK == 1 )); then
  TARGETS=("${QUICK_TARGETS[@]}")
  MODE_LABEL="quick"
else
  TARGETS=("${ALL_TARGETS[@]}")
  MODE_LABEL="full"
fi

echo "[corpora] Running check (mode=$MODE_LABEL, bin=$LYZE_BIN, corpus_dir=$CORPUS_DIR)"
printf "%-24s %6s %6s %3s %6s %6s %7s %7s %7s %6s %7s %7s  %s\n" "Target" "Files" "Time" "RC" "Errs" "Warns" "Concr%" "Taint%" "Dynam%" "Any%" "Unkn%" "Error%" "Top Diagnostic Codes"
echo "------------------------------------------------------------------------------------------------------------------------------------------------------"

FAILURES=0
TOTAL_FILES=0
TOTAL_ERRORS=0
TOTAL_WARNS=0
TOTAL_EXPRS=0
TOTAL_CONCRETE=0
TOTAL_TAINTED=0
TOTAL_DYNAMIC=0
TOTAL_ANY=0
TOTAL_UNKNOWN=0
TOTAL_ERROR_TY=0
TOTAL_T0="$(date +%s%3N)"
RATCHET_FAILURES=0

check_error_ceiling() {
  local rel="$1"
  local errs="$2"
  local max_errs=""
  case "$rel" in
    "acorn/acorn/src") max_errs=0 ;;
    "express/lib") max_errs=2 ;;
    "dayjs/src") max_errs=2 ;;
    # +7 real Map.set / Set.add JSDoc contract violations previously skipped in heap_ops
    "three-full/src") max_errs=693 ;;
    # +544 real OffscreenCanvas -> Node appendChild checks exposed by P12
    "three-full/examples") max_errs=4018 ;;
  esac
  if [[ -n "$max_errs" ]] && (( errs > max_errs )); then
    echo "[corpora] RATCHET FAIL: $rel errors=$errs exceeds ceiling $max_errs" >&2
    RATCHET_FAILURES=$(( RATCHET_FAILURES + 1 ))
  fi
}

for rel in "${TARGETS[@]}"; do
  target_path="$CORPUS_DIR/$rel"
  if [[ ! -d "$target_path" ]]; then
    printf "%-24s %6s\n" "$rel" "SKIP"
    continue
  fi

  n_files="$(find "$target_path" -type f \( -name '*.js' -o -name '*.mjs' -o -name '*.cjs' -o -name '*.html' -o -name '*.htm' \) | wc -l | tr -d ' ')"
  TOTAL_FILES=$(( TOTAL_FILES + n_files ))

  out_json="$(mktemp)"
  err_log="$(mktemp)"

  t0="$(date +%s%3N)"
  set +e
  if [[ -n "$STRICT_FLAG" ]]; then
    "$LYZE_BIN" check --verify-invariants --stats --format=json "$STRICT_FLAG" "$target_path" >"$out_json" 2>"$err_log"
  else
    "$LYZE_BIN" check --verify-invariants --stats --format=json "$target_path" >"$out_json" 2>"$err_log"
  fi
  rc=$?
  set -e
  t1="$(date +%s%3N)"
  elapsed_ms=$(( t1 - t0 ))
  elapsed_s="$(python3 -c "print(f'{$elapsed_ms/1000:.2f}s')")"

  trap_hit=0
  if (( rc >= 2 || rc < 0 )); then
    trap_hit=1
  elif grep -qE "panicked at|invariant violation" "$err_log"; then
    trap_hit=1
  fi

  if (( trap_hit == 1 )); then
    FAILURES=$(( FAILURES + 1 ))
    printf "%-24s %6s %6s %3d %6s %6s %7s %7s %7s %6s %7s %7s  %s\n" "$rel" "$n_files" "$elapsed_s" "$rc" "FAIL" "FAIL" "-" "-" "-" "-" "-" "-" "PANIC / INVARIANT TRAP"
    head -n 8 "$err_log" | sed 's/^/    /'
  else
    summary="$(python3 - "$out_json" <<'PY'
import collections, json, sys
path = sys.argv[1]
try:
    with open(path, encoding="utf-8") as f:
        data = json.load(f)
except Exception as e:
    print(f"PARSE_ERR 0 {e}")
    raise SystemExit(0)
if isinstance(data, dict) and "diagnostics" in data and "epistemic_stats" in data:
    diags = data["diagnostics"]
    st = data["epistemic_stats"]
elif isinstance(data, list):
    diags = data
    st = {}
else:
    print("PARSE_ERR 0 unexpected json shape")
    raise SystemExit(0)
errs = sum(1 for d in diags if d.get("severity") == "error")
warns = sum(1 for d in diags if d.get("severity") == "warning")
codes = collections.Counter(d.get("code", "?") for d in diags)
top = ", ".join(f"{k}:{v}" for k, v in codes.most_common(4)) if codes else "-"
tot = int(st.get("total_exprs", 0))
conc = int(st.get("concrete", 0))
taint = int(st.get("tainted", 0))
dyn = int(st.get("dynamic_total", 0))
any_ty = int(st.get("any", 0))
unk = int(st.get("unknown", 0))
err_ty = int(st.get("error", 0))
print(f"{errs} {warns} {tot} {conc} {taint} {dyn} {any_ty} {unk} {err_ty} {top}")
PY
)"
    if [[ "$summary" == PARSE_ERR* ]]; then
      FAILURES=$(( FAILURES + 1 ))
      printf "%-24s %6s %6s %3d %6s %6s %7s %7s %7s %6s %7s %7s  %s\n" "$rel" "$n_files" "$elapsed_s" "$rc" "FAIL" "FAIL" "-" "-" "-" "-" "-" "-" "$summary"
    else
      read -r errs warns tot conc taint dyn any_ty unk err_ty top_codes <<<"$summary"
      TOTAL_ERRORS=$(( TOTAL_ERRORS + errs ))
      TOTAL_WARNS=$(( TOTAL_WARNS + warns ))
      TOTAL_EXPRS=$(( TOTAL_EXPRS + tot ))
      TOTAL_CONCRETE=$(( TOTAL_CONCRETE + conc ))
      TOTAL_TAINTED=$(( TOTAL_TAINTED + taint ))
      TOTAL_DYNAMIC=$(( TOTAL_DYNAMIC + dyn ))
      TOTAL_ANY=$(( TOTAL_ANY + any_ty ))
      TOTAL_UNKNOWN=$(( TOTAL_UNKNOWN + unk ))
      TOTAL_ERROR_TY=$(( TOTAL_ERROR_TY + err_ty ))
      pcts="$(python3 -c "t=$tot; print(f'{($conc*100/t if t else 0):.1f}% {($taint*100/t if t else 0):.1f}% {($dyn*100/t if t else 0):.1f}% {($any_ty*100/t if t else 0):.1f}% {($unk*100/t if t else 0):.1f}% {($err_ty*100/t if t else 0):.1f}%')")"
      read -r p_conc p_taint p_dyn p_any p_unk p_err <<<"$pcts"
      printf "%-24s %6s %6s %3d %6s %6s %7s %7s %7s %6s %7s %7s  %s\n" "$rel" "$n_files" "$elapsed_s" "$rc" "$errs" "$warns" "$p_conc" "$p_taint" "$p_dyn" "$p_any" "$p_unk" "$p_err" "$top_codes"
      if (( QUICK == 1 )) && [[ -z "$STRICT_FLAG" ]]; then
        check_error_ceiling "$rel" "$errs"
      fi
    fi
  fi

  rm -f "$out_json" "$err_log"
done

TOTAL_T1="$(date +%s%3N)"
TOTAL_S="$(python3 -c "print(f'{($TOTAL_T1 - $TOTAL_T0)/1000:.2f}s')")"
TOTAL_PCTS="$(python3 -c "t=$TOTAL_EXPRS; print(f'{($TOTAL_CONCRETE*100/t if t else 0):.1f}% {($TOTAL_TAINTED*100/t if t else 0):.1f}% {($TOTAL_DYNAMIC*100/t if t else 0):.1f}% {($TOTAL_ANY*100/t if t else 0):.1f}% {($TOTAL_UNKNOWN*100/t if t else 0):.1f}% {($TOTAL_ERROR_TY*100/t if t else 0):.1f}%')")"
read -r tp_conc tp_taint tp_dyn tp_any tp_unk tp_err <<<"$TOTAL_PCTS"
echo "------------------------------------------------------------------------------------------------------------------------------------------------------"
printf "%-24s %6d %6s %3s %6d %6d %7s %7s %7s %6s %7s %7s  exprs=%d failures=%d\n" "TOTAL" "$TOTAL_FILES" "$TOTAL_S" "-" "$TOTAL_ERRORS" "$TOTAL_WARNS" "$tp_conc" "$tp_taint" "$tp_dyn" "$tp_any" "$tp_unk" "$tp_err" "$TOTAL_EXPRS" "$FAILURES"

if (( FAILURES > 0 )); then
  echo "[corpora] FAIL: $FAILURES target(s) hit a panic, invariant trap, or non-zero fatal exit." >&2
  exit 1
fi

if (( QUICK == 1 )) && [[ -z "$STRICT_FLAG" ]] && (( TOTAL_EXPRS > 0 )); then
  total_elapsed_ms=$(( TOTAL_T1 - TOTAL_T0 ))
  conc_pct_int=$(( TOTAL_CONCRETE * 100 / TOTAL_EXPRS ))
  taint_pct_int=$(( TOTAL_TAINTED * 100 / TOTAL_EXPRS ))
  if (( conc_pct_int < 62 )); then
    echo "[corpora] RATCHET FAIL: total concrete typedness ${tp_conc} < 62% floor" >&2
    RATCHET_FAILURES=$(( RATCHET_FAILURES + 1 ))
  fi
  if (( taint_pct_int > 13 )); then
    echo "[corpora] RATCHET FAIL: total nested taint ${tp_taint} > 13% ceiling" >&2
    RATCHET_FAILURES=$(( RATCHET_FAILURES + 1 ))
  fi
  if (( TOTAL_ANY * 100 >= TOTAL_EXPRS )); then
    echo "[corpora] RATCHET FAIL: total explicit any ${tp_any} >= 1.0% ceiling" >&2
    RATCHET_FAILURES=$(( RATCHET_FAILURES + 1 ))
  fi
  if (( total_elapsed_ms > 25000 )); then
    echo "[corpora] RATCHET FAIL: total --quick elapsed ${TOTAL_S} > 25.00s ceiling" >&2
    RATCHET_FAILURES=$(( RATCHET_FAILURES + 1 ))
  fi
  if (( RATCHET_FAILURES > 0 )); then
    echo "[corpora] FAIL: $RATCHET_FAILURES ratchet(s) violated." >&2
    exit 1
  fi
fi

echo "[corpora] PASS: 0 panics and 0 invariant traps across $TOTAL_FILES real-world JS + HTML files."
