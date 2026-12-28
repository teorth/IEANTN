#!/usr/bin/env python3
"""Verify the vendored source inventory and the proof/statement separation; no Lean runs."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
PROVENANCE = json.loads((HERE / "PROVENANCE.json").read_text())
NOTICE = (
    "/- Compatibility port to IEANTN Lean v4.34.0-rc2 and its exact Mathlib pin.\n"
    "Modified from the source revision recorded in PROVENANCE.json; original attribution retained.\n"
    "This notice is the only change from the locally audited compatibility-port file. -/\n"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    for relative, record in PROVENANCE["files"].items():
        data = (HERE / relative).read_bytes()
        assert digest(data) == record["source_sha256"], relative
        normalization = record.get("module_header_normalization")
        if normalization:
            after = normalization["after"].encode()
            before = normalization["before"].encode()
            assert data.startswith(after), relative
            original = before + data[len(after):]
            assert digest(original) == normalization["preparation_source_sha256"], relative
        if record.get("compatibility_notice_appended"):
            suffix = b"\n" + NOTICE.encode()
            assert data.endswith(suffix), relative
            assert digest(data[:-len(suffix)]) == record["audited_source_sha256"], relative
        elif record.get("transformation") == "byte-identical" or record["origin"] == "Schoenfeld compatibility port":
            assert digest(data) == record["audited_source_sha256"], relative
    assert (HERE / "lean-toolchain").read_bytes() == (CORE / "lean-toolchain").read_bytes()
    core = json.loads((CORE / "lake-manifest.json").read_text())
    solution = json.loads((HERE / "lake-manifest.json").read_text())
    inherited = {p["name"]: p for p in solution["packages"]}
    for pkg in core["packages"]:
        actual = inherited[pkg["name"]]
        assert actual["rev"] == pkg["rev"], pkg["name"]
        assert actual["url"].removesuffix(".git") == pkg["url"].removesuffix(".git")
        assert re.fullmatch(r"[0-9a-f]{40}", actual["rev"])
        assert actual["url"].startswith("https://") and "@" not in actual["url"]
    assert set(inherited) == {p["name"] for p in core["packages"]} | {"IEANTN"}
    assert inherited["IEANTN"]["type"] == "path" and inherited["IEANTN"]["dir"] == "../.."
    assert inherited["mathlib"]["rev"] == PROVENANCE["mathlib_rev"]

    # Use the repository's own comment-aware Lean import parser.
    spec = importlib.util.spec_from_file_location("ieantn_source_check", CORE / "scripts/ieantn.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    seen = set()
    local = set()
    pending = ["Solution"]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        assert name not in {"CompactRH", "Main", "New.Main"}, name
        assert not name.startswith("New."), name
        if name.split(".")[0] in {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq"}:
            continue  # Fixed by the shared manifest; no extra solution package.
        relative = Path(name.replace(".", "/") + ".lean")
        if name.startswith("IEANTN."):
            assert name.endswith(".Conclusions"), name
            source = CORE / relative
        else:
            source = HERE / relative
            assert source.is_file(), f"Missing proof-only dependency: {name}"
            local.add(relative.as_posix())
        assert source.is_file(), source
        pending.extend(module.imports_of(source))
    assert local == set(PROVENANCE["files"]) | {"Solution.lean"}, sorted(local ^ set(PROVENANCE["files"]))
    print(json.dumps({
        "status": "PASS_SOURCE_INVENTORY_AND_PINS",
        "vendored_or_extracted_modules": len(PROVENANCE["files"]),
        "solution_modules": len(local),
        "shared_git_pins": len(core["packages"]),
        "compact_RH_in_solution_closure": False,
        "fresh_compilation": False,
        "exact_type_audit": "PENDING",
        "transitive_axiom_audit": "PENDING",
        "official_comparator": False,
    }, indent=2))


if __name__ == "__main__":
    main()
