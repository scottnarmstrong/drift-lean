#!/usr/bin/env python3
"""Check the Lean sources (standard library only; no build is needed).

* No `sorry`, `sorryAx`, `admit`, `stop`, `axiom`, `native_decide`, `maxHeartbeats`, `debug.skipKernelTC`,
  `implemented_by`, `unsafe` or `#exit` in code. Comments and strings are ignored. The exemption is one `sorry` in each
  `Comparator/*/Challenge.lean`, where the theorem is stated without its proof.
* Each `Comparator/*/comparator.json` names its Challenge and Solution, permits only the three standard axioms,
  and names theorems which both files declare. No file imports a Challenge, and no file outside
  `Comparator/` imports a file of `Comparator/`.
* `IsotropicDrift/` and `Comparator/` contain no symbolic links.

Exit status: 0 PASS, 1 FAIL.
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(
    r"(?<![\w.'])(sorry|sorryAx|admit|stop|axiom|native_decide|maxHeartbeats|synthInstance\.maxHeartbeats|debug\.skipKernelTC|implemented_by|unsafe)"
    r"(?![\w'])|#exit\b")
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")
RAW = re.compile(r'r(#*)"')


def code_only(text: str) -> str:
    """The text with comments and strings removed."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif text[i] == "r" and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'.")) and (m := RAW.match(text, i)):
            j = text.find('"' + m[1], m.end())
            i = n if j < 0 else j + 1 + len(m[1])
            out.append(" ")
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif text[i] == "'" and (m := CHAR.match(text, i)) and not (i and (text[i - 1].isalnum() or text[i - 1] in "_'")):
            i = m.end()
            out.append(" ")
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main() -> int:
    errors: list[str] = []
    files = [ROOT / "IsotropicDrift.lean", ROOT / "scripts" / "Axioms.lean"]
    for top in ("IsotropicDrift", "Comparator"):
        for path in sorted((ROOT / top).rglob("*")):
            if path.is_symlink():
                errors.append(f"{path.relative_to(ROOT)}: symbolic link")
            elif path.suffix == ".lean":
                files.append(path)
    code = {p.relative_to(ROOT).as_posix(): code_only(p.read_text(encoding="utf-8")) for p in files}
    for name, text in code.items():
        hits = [m[0] for m in FORBIDDEN.finditer(text)]
        allowed = ["sorry"] if re.fullmatch(r"Comparator/\w+/Challenge\.lean", name) else []
        if name == "scripts/Axioms.lean":
            hits = [h for h in hits if h != "axiom"]
        if hits != allowed:
            errors.append(f"{name}: found {hits}, allowed {allowed}")
        for module in re.findall(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", text):
            if re.fullmatch(r"Comparator\.\w+\.Challenge", module):
                errors.append(f"{name}: imports {module}")
            if module.startswith("Comparator") and not name.startswith("Comparator/"):
                errors.append(f"{name}: imports {module}")
    configs = sorted(ROOT.glob("Comparator/*/comparator.json"))
    if len(configs) != 3:
        errors.append(f"expected three comparator configurations, found {len(configs)}")
    for config in configs:
        data, key = json.loads(config.read_text(encoding="utf-8")), config.parent.name
        if (data["challenge_module"], data["solution_module"]) != (f"Comparator.{key}.Challenge", f"Comparator.{key}.Solution"):
            errors.append(f"{key}: unexpected module names")
        if set(data["permitted_axioms"]) != {"propext", "Classical.choice", "Quot.sound"}:
            errors.append(f"{key}: unexpected permitted axioms")
        if not data["theorem_names"]:
            errors.append(f"{key}: no theorem named")
        for full in data["theorem_names"]:
            for role in ("Challenge", "Solution"):
                if not re.search(rf"(?m)^theorem {re.escape(full.split('.')[-1])}\b", code[f"Comparator/{key}/{role}.lean"]):
                    errors.append(f"{key}/{role}.lean does not declare {full}")
    for error in errors:
        print("FAIL", error)
    print(f"check-sources: {'FAIL' if errors else 'PASS'} ({len(files)} files)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
