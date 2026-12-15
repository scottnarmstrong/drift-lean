#!/usr/bin/env python3
"""Check the axioms of the main results (standard library only; run `lake build` first).

Elaborates `scripts/Axioms.lean` and, for each `Comparator/*/comparator.json`, a `#print axioms` of the
theorems it names, imported from its Solution. Every theorem must be reported, with no axiom other than
`propext`, `Classical.choice` and `Quot.sound`. The Solutions are read in separate processes, because they
declare the same auxiliary names.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(path: Path, names: list[str]) -> bool:
    run = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True, text=True)
    out = run.stdout + run.stderr
    found = {m[1]: {a.strip() for a in m[2].split(",") if a.strip()}
             for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)}
    found.update({m[1]: set() for m in re.finditer(r"'([^']+)' does not depend on any axioms", out)})
    good = run.returncode == 0 and bool(names)
    for name in names:
        passed = name in found and found[name] <= ALLOWED
        good &= passed
        print("ok  " if passed else "FAIL", name, sorted(found[name]) if name in found else "not reported")
    if run.returncode:
        print(out)
    return good


def main() -> int:
    probe = ROOT / "scripts" / "Axioms.lean"
    good = check(probe, re.findall(r"(?m)^#print axioms (\S+)", probe.read_text(encoding="utf-8")))
    configs = sorted(ROOT.glob("Comparator/*/comparator.json"))
    good &= len(configs) == 3
    for config in configs:
        data = json.loads(config.read_text(encoding="utf-8"))
        names = data["theorem_names"]
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "Probe.lean"
            file.write_text(f"import {data['solution_module']}\n" + "".join(f"#print axioms {n}\n" for n in names),
                            encoding="utf-8")
            good &= check(file, names)
    print("check-axioms:", "PASS" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
