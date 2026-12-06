#!/usr/bin/env python3
"""Compare full Lean types and audit axioms locally; not a Comparator receipt."""

import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
CONFIG = json.loads((ROOT / "comparator.json").read_text())
NAMES = CONFIG["theorem_names"]


def main():
    outputs = {}
    for mode, module in [("challenge", CONFIG["challenge_module"]), ("solution", "Solution")]:
        source = f"import {module}\nset_option pp.all true\n"
        source += "".join(f"#check @{name}\n" for name in NAMES)
        if mode == "solution":
            source += "set_option pp.all false\n"
            source += "".join(f"#print axioms {name}\n" for name in NAMES)
        path = ROOT / ".lake" / f"audit-{mode}.lean"
        path.write_text(source)
        result = subprocess.run(["lake", "env", "lean", "-j1", "-M7000", str(path)], cwd=ROOT,
                                capture_output=True, text=True, check=True)
        if result.stderr:
            raise RuntimeError(result.stderr)
        outputs[mode] = result.stdout
        (ROOT / ".lake" / f"audit-{mode}.out").write_text(result.stdout)
    axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]\n", outputs["solution"])
    types = re.sub(r"'[^']+' depends on axioms: \[[^\]]*\]\n", "", outputs["solution"])
    if types != outputs["challenge"]:
        raise RuntimeError("full pp.all challenge/solution types differ")
    if [name for name, _ in axioms] != NAMES:
        raise RuntimeError("axiom audit does not cover exactly the compared theorems")
    for name, used in axioms:
        actual = {s.strip() for s in used.split(",")}
        if not actual <= set(CONFIG["permitted_axioms"]):
            raise RuntimeError(f"unexpected axioms for {name}: {actual}")
        print(f"PASS {name}: identical pp.all type; axioms [{used}]")
    print(f"All {len(NAMES)} theorems passed local type and axiom checks.")
    print("Comparator/Landlock/NanoDa and official receipt verification were not run.")


if __name__ == "__main__":
    main()
