#!/usr/bin/env python3
"""Report the axiom dependencies of every Comparator target in the development.

The targets are read from comparator.json. A target that depends on `sorryAx` (or on any
axiom other than propext, Quot.sound and Classical.choice) is unfinished. The intentional
holes of the independent Challenge are not imported or audited. With `--strict` the script
fails unless every target is complete; without it, it only reports.
"""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PERMITTED = {"propext", "Quot.sound", "Classical.choice"}


def main() -> int:
    strict = "--strict" in sys.argv[1:]
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    targets = config["theorem_names"]
    source = "module\n\nimport Solution\n\n" + "\n".join(
        f"#print axioms {name}" for name in targets) + "\n"
    with tempfile.TemporaryDirectory(prefix="transitive-axioms-") as directory:
        audit = Path(directory) / "Audit.lean"
        audit.write_text(source, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(audit)], cwd=ROOT,
                                capture_output=True, text=True, timeout=1800, check=False)
    output = result.stdout + result.stderr
    if result.returncode:
        print(output)
        print("Axiom audit failed: Lean did not elaborate the audit.", file=sys.stderr)
        return 1
    reports: dict[str, set[str]] = {}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        name, entries = match.groups()
        reports[name] = {e.strip() for e in entries.split(",") if e.strip()}
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", output):
        reports[match.group(1)] = set()
    complete = 0
    for name in targets:
        axioms = reports.get(name)
        if axioms is None:
            print(f"MISSING {name}")
            continue
        bad = axioms - PERMITTED
        if bad:
            print(f"OPEN    {name}: {', '.join(sorted(bad))}")
        else:
            complete += 1
            print(f"DONE    {name}")
    print(f"{complete}/{len(targets)} targets proved with the standard axioms only.")
    if strict and complete != len(targets):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
