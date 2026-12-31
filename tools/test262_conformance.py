#!/usr/bin/env python3
import argparse
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def parse_frontmatter(text):
    m = re.match(r"/\*---\s*(.*?)\s*---\*/", text, re.S)
    if not m:
        return {}, []
    fm = m.group(1)
    neg_parse = bool(
        re.search(r"negative:\s*(?:\n\s+[^\n]*)*\n\s+phase:\s*parse\b", fm)
        or re.search(r"negative:\s*\{[^}]*phase:\s*parse\b", fm)
    )
    neg_early = bool(
        re.search(r"negative:\s*(?:\n\s+[^\n]*)*\n\s+phase:\s*early\b", fm)
        or re.search(r"negative:\s*\{[^}]*phase:\s*early\b", fm)
    )
    flags = []
    fm_flags = re.search(r"flags:\s*\[([^\]]*)\]", fm)
    if fm_flags:
        flags = [f.strip() for f in fm_flags.group(1).split(",") if f.strip()]
    return {"neg_parse": neg_parse or neg_early}, flags


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--test262", default="../bs/.cache/test262/test/language")
    ap.add_argument("--mode", choices=["fast", "full"], default="fast")
    ap.add_argument("--lyze-bin", default="./target/release/lyze")
    args = ap.parse_args()

    root = Path(args.test262)
    if not root.is_dir():
        print(f"SKIP: test262 directory not found at {root}")
        return 0

    subdirs = [
        "expressions/super",
        "statements/class",
        "statements/let",
        "statements/const",
        "statements/break",
        "statements/continue",
        "statements/with",
        "expressions/delete",
        "literals/regexp",
    ]
    files = []
    if args.mode == "full":
        for p in sorted(root.rglob("*.js")):
            if "_FIXTURE" in p.name:
                continue
            files.append(p)
    else:
        for sd in subdirs:
            d = root / sd
            if not d.is_dir():
                continue
            for p in sorted(d.rglob("*.js")):
                if "_FIXTURE" in p.name:
                    continue
                files.append(p)
                if len(files) >= 2400:
                    break
            if len(files) >= 2400:
                break

    neg_total = 0
    pos_total = 0
    neg_paths = []
    pos_paths = []
    for p in files:
        try:
            text = p.read_text(encoding="utf-8", errors="ignore")
        except Exception:
            continue
        meta, _ = parse_frontmatter(text)
        if meta.get("neg_parse"):
            neg_total += 1
            neg_paths.append(str(p))
        else:
            pos_total += 1
            pos_paths.append(str(p))

    start = time.time()
    lyze_bin = Path(args.lyze_bin)
    if not lyze_bin.exists():
        print(f"ERROR: lyze binary not found at {lyze_bin}", file=sys.stderr)
        return 2

    def run_check(paths):
        if not paths:
            return 0, set()
        chunk_size = 400
        panics = 0
        files_with_syntax_err = set()
        for i in range(0, len(paths), chunk_size):
            chunk = paths[i : i + chunk_size]
            res = subprocess.run(
                [str(lyze_bin), "check", "--format=json", *chunk],
                capture_output=True,
                text=True,
            )
            if res.returncode >= 2 and "panic" in (res.stderr or "").lower():
                panics += 1
            out = res.stdout or ""
            for m in re.finditer(r'"file"\s*:\s*"([^"]+)"[^}]*"code"\s*:\s*"syntax-error"', out):
                files_with_syntax_err.add(m.group(1))
        return panics, files_with_syntax_err

    panics_neg, neg_caught = run_check(neg_paths)
    panics_pos, pos_syn = run_check(pos_paths)
    elapsed = time.time() - start
    recall = (len(neg_caught) / neg_total * 100.0) if neg_total else 100.0
    print(
        f"Test262 ({args.mode}): {len(files)} files in {elapsed:.2f}s | "
        f"pos={pos_total} (panics={panics_pos}, syntax_err={len(pos_syn)}) | "
        f"neg={neg_total} (caught={len(neg_caught)}, recall={recall:.1f}%, panics={panics_neg})"
    )
    if panics_neg > 0 or panics_pos > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
