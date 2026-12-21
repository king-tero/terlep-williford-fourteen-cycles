#!/usr/bin/env python3
"""Build and run the finite and symbolic verification suite."""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0")


def run(label, command, expected_error=None):
    result = subprocess.run(
        command, cwd=ROOT, env=ENV, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    if expected_error is not None:
        if result.returncode == 0 or expected_error not in result.stdout:
            raise RuntimeError(label + ": the deliberate error was not detected")
        print(label + ": PASS (deliberate error rejected)")
    else:
        print("\n== " + label + " ==", flush=True)
        print(result.stdout, end="", flush=True)
        if result.returncode:
            raise RuntimeError(label + ": failed with exit code " + str(result.returncode))


def main():
    with tempfile.TemporaryDirectory(prefix="tw-checks-") as temporary:
        binary = str(Path(temporary) / "cycles")
        run(
            "C++17 build",
            [
                "c++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-pedantic",
                "cycles.cpp",
                "-o",
                binary,
            ],
        )
        run(
            "Finite fields and direct incidence enumeration",
            [binary, "2", "3", "4", "5", "7", "8", "9", "11", "13", "25"],
        )
        for script in [
            "symbolic_identities.py",
            "exceptional_cycles.py",
            "heptagon_chart.py",
            "hexagons.py",
            "finite_geometry.py",
            "wenger.py",
            "components.py",
        ]:
            run(script, [sys.executable, "-O", script])
        run(
            "Negative cycle-count control",
            [binary, "--negative-control"],
            "C8 control count disagrees with expectation",
        )
        run(
            "Negative Python check under -O",
            [
                sys.executable,
                "-O",
                "-c",
                "from common import require; require(False, 'negative-check-sentinel')",
            ],
            "negative-check-sentinel",
        )
    print("\nAll finite, symbolic, and negative checks passed.")


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, OSError) as error:
        print("FAIL: " + str(error), file=sys.stderr)
        sys.exit(1)
