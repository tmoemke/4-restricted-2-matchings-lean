# SPDX-License-Identifier: Apache-2.0
"""Build the project, check its theorem dependencies and optionally run the small graph tests."""
from argparse import ArgumentParser
from pathlib import Path
import json
import re
import subprocess


ROOT = Path(__file__).resolve().parent


def run(*args: str) -> None:
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def check_imports() -> None:
    """Fail if a local module is missing from the proof target."""
    modules = {name: ROOT / f"{name}.lean"
               for name in ("FourRestricted", "FourRestrictedSolution")}
    for path in (ROOT / "FourRestricted").rglob("*.lean"):
        modules[".".join(path.relative_to(ROOT).with_suffix("").parts)] = path
    pending = ["FourRestrictedSolution"]
    visited = set()
    while pending:
        module = pending.pop()
        if module in visited:
            continue
        visited.add(module)
        source = modules[module].read_text(encoding="utf-8")
        pending.extend(re.findall(
            r"^(?:public )?import (FourRestricted(?:\.[\w.]+)?)$", source, re.MULTILINE))
    missing = modules.keys() - visited
    if missing:
        raise SystemExit(f"Modules outside the build target: {sorted(missing)}")
    audit = (ROOT / "tests" / "Audit.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"^import all (FourRestricted[\w.]*)$", audit, re.MULTILINE))
    if audited != modules.keys():
        raise SystemExit(f"Audit imports differ from module list: {sorted(audited ^ modules.keys())}")


def check_statement() -> None:
    """Check that the intended theorem is selected and the statement text is synchronized."""
    cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    expected = {
        "challenge_module": "FourRestrictedChallenge",
        "solution_module": "FourRestrictedSolution",
        "theorem_names": ["FourRestrictedPublication.polynomial_time"],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    }
    if cfg != expected:
        raise SystemExit("Unexpected comparator configuration")
    challenge = (ROOT / "FourRestrictedChallenge.lean").read_text(encoding="utf-8")
    solution = (ROOT / "FourRestrictedSolution.lean").read_text(encoding="utf-8")
    prefix, marker, _ = challenge.partition("  sorry\n")
    expected_text = prefix.replace("module\n\n", "module\n\npublic import FourRestricted\n", 1)
    if not marker or not solution.startswith(expected_text):
        raise SystemExit("Challenge and Solution statements differ")


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--smoke", action="store_true", help="test the two solvers and all 648 chorded-square reductions")
    parser.add_argument("--search", action="store_true",
                        help="also run four slower full table tests on four vertices")
    args = parser.parse_args()
    check_imports()
    check_statement()
    run("lake", "build")
    lean = ("lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true")
    run(*lean, "tests/Audit.lean")
    if args.smoke:
        run(*lean, "--run", "tests/Smoke.lean")
        run(*lean, "--run", "tests/Machine.lean")
    if args.search:
        run(*lean, "--run", "tests/Search.lean")


if __name__ == "__main__":
    main()
