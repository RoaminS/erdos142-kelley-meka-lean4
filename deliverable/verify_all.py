#!/usr/bin/env python3
"""Run all 9 standalone local verification suites (outside Lean) from repository root."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = [
    "basis.py",
    "window.py",
    "radii.py",
    "deficit.py",
    "cs.py",
    "handoff.py",
    "chan.py",
    "close.py",
    "finite_checks.py",
]


def main() -> int:
    for name in SCRIPTS:
        script = ROOT / "deliverable" / name
        print(f"=== {name} ===")
        res = subprocess.run([sys.executable, "-I", "-B", str(script)], cwd=ROOT, check=False)
        if res.returncode != 0:
            print(f"[FAIL] {name} exited with {res.returncode}", file=sys.stderr)
            return res.returncode
    print(f"\nALL {len(SCRIPTS)} STANDALONE VERIFICATION SUITES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
