#!/usr/bin/env python3
"""
verify_lean_dp_match.py

Live cross-language verification between Lean 4.34.1 (`lean_bundle/DpAudit.lean`)
and the exact-rational Python DP computation:
  - Refuses execution under Python -O / -OO optimization flags.
  - Contains zero Python `assert` statements and zero `float(...)` calls.

Runs `lake env lean DpAudit.lean` inside `lean_bundle/`, parses the four
kernel-evaluated `dpBound` lists for d = 14, 16, 18, 20, freshly computes
the exact integer DP tables in Python from the forbidden-graph caps, and
verifies exact element-by-element equality.
"""
import ast
import os
import subprocess
import sys
from fractions import Fraction

if not __debug__ or sys.flags.optimize > 0:
    raise SystemExit(
        "ERROR: Refusing to run with Python optimization flags (-O / -OO). "
        "Run with standard python3 -I -S -B."
    )

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.path.join(HERE, "lean_bundle")


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"LEAN/PYTHON DP MATCH FAILED: {msg}")


def compute_python_dp_tables():
    z = {6: 7, 8: 3, 10: 1}
    c = {}
    s6 = [12, 18, 28, 42, 47, 58]
    for e in range(1, 7):
        c[(6, e)] = Fraction(s6[e - 1])
    for e in range(1, 9):
        c[(8, e)] = Fraction(5 * e - 2)
    for e in range(1, 11):
        c[(10, e)] = Fraction(2 * e - 2)
    max_e = {14: {6: 1, 8: 2, 10: 5}, 16: {6: 2, 8: 4, 10: 6}}
    tables = {}
    for d in (14, 16, 18, 20):
        me = max_e.get(d, {6: 6, 8: 8, 10: 10})
        items = []
        for s in (6, 8, 10):
            for e in range(1, min(s, me[s]) + 1):
                if d == 18 and (s, e) == (6, 6):
                    continue
                items.append((e + z[s], c[(s, e)]))
        dp = [Fraction(0)] * (d + 1)
        for q in range(1, d + 1):
            best = dp[q - 1]
            for w, val in items:
                if w <= q and dp[q - w] + val > best:
                    best = dp[q - w] + val
            dp[q] = best
        require(all(x.denominator == 1 for x in dp), f"Non-integer DP entry at d={d}")
        tables[d] = [x.numerator for x in dp]
    return tables


def main():
    p = subprocess.run(
        ["lake", "env", "lean", "DpAudit.lean"],
        cwd=LEAN_DIR,
        capture_output=True,
        text=True,
    )
    require(p.returncode == 0, f"lake env lean DpAudit.lean failed (rc={p.returncode}): {p.stdout} {p.stderr}")
    lines = [ln.strip() for ln in p.stdout.splitlines() if ln.strip().startswith("[")]
    require(len(lines) == 4, f"Expected 4 Lean DP tables from DpAudit.lean, got {len(lines)}: {p.stdout!r}")

    py_tables = compute_python_dp_tables()
    print("=== LIVE CROSS-LANGUAGE LEAN/PYTHON DP AUDIT ===")
    for d, ln in zip((14, 16, 18, 20), lines):
        lean_tbl = ast.literal_eval(ln)
        require(
            lean_tbl == py_tables[d],
            f"Mismatch at d={d}: Lean={lean_tbl} vs Python={py_tables[d]}",
        )
        print(f"  [PASS] d={d:2d}: Lean dpBound matches Python DP ({len(lean_tbl)} entries, dp[{d}]={lean_tbl[d]}).")
    print("ALL LIVE LEAN/PYTHON DP TABLE CHECKS PASSED.")


if __name__ == "__main__":
    main()
