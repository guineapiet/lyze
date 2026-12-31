#!/usr/bin/env python3
"""Historical OSS bug-fix bi-directional benchmark for lyze.

Runs `lyze check --verify-invariants --format=json` on each `buggy/` and `fixed/`
pair under `--bugs-dir` (default: `../bs/benchmarks/historical_bugs` relative to
the repository root).
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any


REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BUGS_DIR = REPO_ROOT.parent / "bs" / "benchmarks" / "historical_bugs"
DEFAULT_LYZE_BIN = REPO_ROOT / "target" / "release" / "lyze"


def is_caught(diags: list[dict[str, Any]]) -> bool:
    for d in diags:
        if d.get("severity") == "error":
            return True
        if d.get("severity") == "warning" and d.get("code") == "may-throw":
            return True
    return False


def is_crash_or_trap(proc: subprocess.CompletedProcess[str]) -> bool:
    if proc.returncode < 0 or proc.returncode >= 2:
        return True
    stderr = proc.stderr or ""
    if "panicked at" in stderr or "invariant violation" in stderr:
        return True
    return False


def run_lyze(
    lyze_bin: Path, target_dir: Path, strict: bool, timeout: float = 30.0
) -> tuple[bool, int, list[dict[str, Any]], str, float]:
    cmd = [
        str(lyze_bin),
        "check",
        "--verify-invariants",
        "--format=json",
    ]
    if strict:
        cmd.append("--strict")
    cmd.append(str(target_dir))

    t0 = time.perf_counter()
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    crashed = is_crash_or_trap(proc)
    diags: list[dict[str, Any]] = []
    if proc.stdout.strip():
        try:
            parsed = json.loads(proc.stdout)
            if isinstance(parsed, list):
                diags = parsed
        except json.JSONDecodeError:
            crashed = True

    return crashed, proc.returncode, diags, (proc.stderr or "").strip(), elapsed_ms


def load_meta(case_dir: Path) -> dict[str, Any]:
    meta_path = case_dir / "meta.json"
    if meta_path.is_file():
        try:
            data = json.loads(meta_path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                return data
        except (OSError, json.JSONDecodeError):
            pass
    return {"id": case_dir.name, "category": "unknown"}


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run lyze on the historical OSS bug-fix benchmark suite."
    )
    parser.add_argument(
        "--lyze-bin",
        type=Path,
        default=DEFAULT_LYZE_BIN,
        help="Path to the lyze binary (default: ./target/release/lyze)",
    )
    parser.add_argument(
        "--bugs-dir",
        type=Path,
        default=DEFAULT_BUGS_DIR,
        help="Directory containing historical bug cases (default: ../bs/benchmarks/historical_bugs)",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Pass --strict to lyze check",
    )
    parser.add_argument(
        "--min-solved",
        type=int,
        default=None,
        help="Minimum solved count required to pass (default: 44 in default mode, 0 in strict mode)",
    )
    parser.add_argument(
        "--min-fixed-clean",
        type=int,
        default=None,
        help="Minimum fixed_clean count required to pass (default: 45 in default mode, 0 in strict mode)",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write full JSON results",
    )
    args = parser.parse_args()

    bugs_dir = args.bugs_dir.resolve()
    lyze_bin = args.lyze_bin.resolve()

    if not bugs_dir.is_dir():
        print(
            f"[historical_bugs] SKIP: bugs directory not found: {bugs_dir}"
        )
        return 0

    if not lyze_bin.is_file() or not os.access(lyze_bin, os.X_OK):
        print(
            f"[historical_bugs] ERROR: lyze binary not found or not executable: {lyze_bin}",
            file=sys.stderr,
        )
        return 2

    cases = sorted(
        d
        for d in bugs_dir.iterdir()
        if d.is_dir() and (d / "buggy").is_dir() and (d / "fixed").is_dir()
    )
    if not cases:
        print(f"[historical_bugs] SKIP: no buggy/fixed cases found in {bugs_dir}")
        return 0

    t_start = time.perf_counter()
    results: list[dict[str, Any]] = []
    buggy_caught_count = 0
    fixed_clean_count = 0
    solved_count = 0
    crash_count = 0
    cat_total: Counter[str] = Counter()
    cat_caught: Counter[str] = Counter()
    cat_solved: Counter[str] = Counter()

    mode_label = "strict" if args.strict else "default"
    print(
        f"[historical_bugs] Running {len(cases)} cases "
        f"(mode={mode_label}, bin={lyze_bin})"
    )
    print(
        f"{'Case':<44} {'Category':<28} {'Buggy':<10} {'Fixed':<10} {'Status'}"
    )
    print("-" * 108)

    for case_dir in cases:
        meta = load_meta(case_dir)
        case_id = str(meta.get("id") or case_dir.name)
        category = str(meta.get("category") or "unknown")
        cat_total[category] += 1

        b_crash, b_rc, b_diags, b_err, b_ms = run_lyze(
            lyze_bin, case_dir / "buggy", args.strict
        )
        f_crash, f_rc, f_diags, f_err, f_ms = run_lyze(
            lyze_bin, case_dir / "fixed", args.strict
        )

        b_errors = sum(1 for d in b_diags if d.get("severity") == "error")
        b_warns = sum(1 for d in b_diags if d.get("severity") == "warning")
        f_errors = sum(1 for d in f_diags if d.get("severity") == "error")
        f_warns = sum(1 for d in f_diags if d.get("severity") == "warning")

        buggy_caught = (not b_crash) and is_caught(b_diags)
        fixed_clean = (not f_crash) and (f_errors == 0)
        solved = buggy_caught and fixed_clean
        case_crash = b_crash or f_crash

        if buggy_caught:
            buggy_caught_count += 1
            cat_caught[category] += 1
        if fixed_clean:
            fixed_clean_count += 1
        if solved:
            solved_count += 1
            cat_solved[category] += 1
        if case_crash:
            crash_count += 1

        b_label = "CRASH" if b_crash else f"{b_errors}E/{b_warns}W"
        f_label = "CRASH" if f_crash else f"{f_errors}E/{f_warns}W"
        if case_crash:
            status = "CRASH/TRAP"
        elif solved:
            status = "SOLVED"
        elif buggy_caught and not fixed_clean:
            status = "FP_FIXED"
        elif not buggy_caught and fixed_clean:
            status = "MISS"
        else:
            status = "MISS+FP"

        print(f"{case_id:<44} {category:<28} {b_label:<10} {f_label:<10} {status}")
        if case_crash:
            if b_crash and b_err:
                print(f"    buggy stderr: {b_err.splitlines()[0][:140]}")
            if f_crash and f_err:
                print(f"    fixed stderr: {f_err.splitlines()[0][:140]}")

        results.append(
            {
                "id": case_id,
                "category": category,
                "buggy_caught": buggy_caught,
                "fixed_clean": fixed_clean,
                "solved": solved,
                "crashed": case_crash,
                "buggy_rc": b_rc,
                "fixed_rc": f_rc,
                "buggy_errors": b_errors,
                "buggy_warnings": b_warns,
                "fixed_errors": f_errors,
                "fixed_warnings": f_warns,
                "buggy_codes": [d.get("code") for d in b_diags],
                "fixed_codes": [d.get("code") for d in f_diags],
                "buggy_ms": round(b_ms, 2),
                "fixed_ms": round(f_ms, 2),
                "buggy_stderr": b_err if b_crash else "",
                "fixed_stderr": f_err if f_crash else "",
            }
        )

    total_s = time.perf_counter() - t_start
    total = len(cases)
    print("-" * 108)
    print(
        f"Summary ({total} cases, {total_s:.2f}s, mode={mode_label}):\n"
        f"  buggy_caught : {buggy_caught_count}/{total} ({100.0 * buggy_caught_count / total:.1f}%)\n"
        f"  fixed_clean  : {fixed_clean_count}/{total} ({100.0 * fixed_clean_count / total:.1f}%)\n"
        f"  solved       : {solved_count}/{total} ({100.0 * solved_count / total:.1f}%)\n"
        f"  crashes/traps: {crash_count}"
    )

    print("\nBy category:")
    for cat in sorted(cat_total):
        t = cat_total[cat]
        print(
            f"  {cat:<32} caught={cat_caught[cat]:>2}/{t:<2} solved={cat_solved[cat]:>2}/{t:<2}"
        )

    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(
            json.dumps(
                {
                    "mode": mode_label,
                    "total": total,
                    "buggy_caught": buggy_caught_count,
                    "fixed_clean": fixed_clean_count,
                    "solved": solved_count,
                    "crashes": crash_count,
                    "elapsed_s": round(total_s, 3),
                    "cases": results,
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )

    if crash_count > 0:
        print(
            f"\n[historical_bugs] FAIL: {crash_count} crash(es)/invariant trap(s) detected!",
            file=sys.stderr,
        )
        return 1

    min_solved = args.min_solved if args.min_solved is not None else (0 if args.strict else 44)
    min_fixed_clean = (
        args.min_fixed_clean if args.min_fixed_clean is not None else (0 if args.strict else 45)
    )
    failed_ratchet = False
    if solved_count < min_solved:
        print(
            f"\n[historical_bugs] FAIL: solved {solved_count}/{total} < min-solved {min_solved}",
            file=sys.stderr,
        )
        failed_ratchet = True
    if fixed_clean_count < min_fixed_clean:
        print(
            f"\n[historical_bugs] FAIL: fixed_clean {fixed_clean_count}/{total} < min-fixed-clean {min_fixed_clean}",
            file=sys.stderr,
        )
        failed_ratchet = True
    if failed_ratchet:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
