#!/usr/bin/env python3
"""Read-only maintenance pass: what is ready to verify, and what a reviewer should look at first.

Run on a schedule by `.github/workflows/maintenance.yml`, and by hand whenever.

**This script writes nothing.** It reads the working tree and asks `gh` for the open pull
requests. It never merges, closes, edits, dispatches or commits. The workflow that runs it holds
`contents: read`.

It exists because three kinds of finding are mechanical, cheap, and were being found by hand:

* **a solution that is merged but unverified.** Nothing else surfaces it -- `housekeeping` queues
  unproved *conclusions*, not unverified *solutions* -- and a Comparator receipt is the only thing
  that produces `lean-comparator`, the sole member of `VERIFIED_KINDS`. So an undispatched
  solution is the cheapest available increase in what the network knows.
* **the pre-review checks on an open pull request** that CI cannot express: whether
  `comparator.json` covers every conclusion, whether `node.status` matches what is actually in the
  tree, whether scaffolding shipped into a file humans read, whether a solution's pins match the
  core's.
* **loose ends in the graph**: a refutation with no corrected version named, a conclusion left
  unjustified with no issue to claim.

Nothing here is a judgement. Every item is a fact a reviewer would otherwise establish by hand,
and each one below has caught a real problem in review.

No Lean. `compute_fingerprints` shells out to `lake`, and the job that runs this has no toolchain,
so nothing here may call it -- see `recorded_fingerprints` if a digest is ever needed.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import os
import pathlib
import re
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent

_spec = importlib.util.spec_from_file_location("ieantn", ROOT / "scripts" / "ieantn.py")
assert _spec and _spec.loader
ieantn = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(ieantn)

#: Scaffolding that `new-node` and `new-solution` leave behind, and that must not reach a file a
#: reader opens. `Conclusions.lean` is one of the files the project expects humans to read, so a
#: stale "not compiled" banner there misdescribes the node -- #290 shipped two.
SCAFFOLD = re.compile(r"\bDRAFT\b|not compiled|to be moved into|Replace each `sorry` below")

#: Paths whose review is not routine, per `.github/CODEOWNERS`. A pull request touching one needs
#: the maintainer specifically, so say so rather than letting it sit looking mergeable.
OWNED = ("IEANTN/Vocabulary/", ".github/", "scripts/verify-comparator.sh", "receipts/")

#: Append-only import registries. Two pull requests sharing one of these have not thereby
#: collided, so they are excluded from the overlapping-file check below.
REGISTRIES = {"IEANTN/Nodes.lean", "IEANTN/Bridges.lean"}

#: `mergeStateStatus` values not printed beside an individual pull request, because they are
#: true of nearly all of them and so discriminate between none of them.
#:
#: `BEHIND` is here for that reason and no other. #337 put it here with the wrong reason attached
#: -- it claimed `main` is unprotected and that a branch therefore "merges perfectly well while
#: behind it". That is false. The ruleset on the default branch sets
#: `strict_required_status_checks_policy: true`, so a behind branch is **refused**: `gh pr merge`
#: answers "the head branch is not up to date with the base branch", which is how the error was
#: found. Suppressing the per-pull-request tag is still right, since every open pull request
#: carries it within minutes of any merge and a universal flag crowds out `DIRTY`. What was wrong
#: was leaving a reader of this file believing it does not matter, so `BEHIND` is now reported
#: once, for the set, by `behind_note` below.
UNINFORMATIVE = {"BEHIND", "CLEAN", "UNKNOWN", "HAS_HOOKS", None, ""}


def behind_note(prs: list[dict]) -> str:
    """One line about the branches that must be updated before they can merge, or `""`.

    Said once rather than per pull request: the strict policy means this is the normal state of
    an open pull request here, not a fault in any particular one, and `update-branch` fixes it
    without a human reading anything.
    """
    behind = sorted(pr["number"] for pr in prs if pr.get("mergeStateStatus") == "BEHIND")
    if not behind:
        return ""
    numbers = ", ".join(f"#{n}" for n in behind)
    return (
        f"{len(behind)} of these cannot merge until their branch is updated, because the default "
        f"branch's ruleset requires the status checks to have run against current `main`: "
        f"{numbers}. That is the normal state of an open pull request here rather than a fault in "
        f"any of them -- `gh api -X PUT repos/teorth/IEANTN/pulls/<n>/update-branch` does it, and "
        f"on a fork the re-run then needs a maintainer to approve it."
    )


def sh(*args: str, check: bool = False) -> str:
    """A command's stdout, or `""`. Never raises on a non-zero exit unless asked."""
    # `encoding="utf-8"`, never bare `text=True`. On Windows text mode decodes with cp1252 and
    # dies on the first Greek letter, and node docstrings are full of them -- this returned None
    # for every `Conclusions.lean` containing a psi or a zeta, so the scaffolding check silently
    # found nothing. CI runs in a UTF-8 locale, so the job would have disagreed with a local run.
    result = subprocess.run(args, cwd=ROOT, capture_output=True, check=check,
                            encoding="utf-8", errors="replace")
    return result.stdout


def git_text(ref: str, path: str) -> str | None:
    """One file out of a git tree, or None if it is not there."""
    result = subprocess.run(["git", "show", f"{ref}:{path}"], cwd=ROOT,
                            capture_output=True, encoding="utf-8", errors="replace")
    return result.stdout if result.returncode == 0 else None


def solution_sources(solution: pathlib.Path):
    """The solution's **own** Lean files.

    Each solution is its own Lake project, so `Solutions/<node>/.lake/packages/mathlib` holds a
    built Mathlib -- tens of thousands of files and gigabytes apiece. Two reasons this matters:
    a `sorry` in a vendored dependency must not be counted against the solution, and the walk
    itself is the whole cost of this script. `.gitignore` excludes `/Solutions/*/.lake` for the
    same reason.

    The subtree is **pruned**, not filtered. `rglob("*.lean")` plus a `".lake" in path.parts`
    test gives the right answer and still descends into every package to do it: that measured
    0.8 seconds for a solution containing one small file, and about 32 seconds across the tree.
    `os.walk` with `dirs[:]` assignment never enters it.
    """
    for parent, dirs, files in os.walk(solution):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for name in files:
            if name.endswith(".lean"):
                yield pathlib.Path(parent) / name


def real_sorries(text: str) -> int:
    """`sorry` in proof position, not in prose.

    `grep -c sorry` over-counts badly. Every hit in `Schoenfeld1976Numerics.v1` is prose -- "no
    `sorry`", "sorry-free prefix" -- and `new-solution`'s boilerplate says "Replace each `sorry`
    below", so a count would call a finished solution unverifiable and suppress the dispatch this
    script exists to offer.

    Comment state is tracked across lines rather than tested per line. The first version of this
    checked only whether a line *started* with `--` or `/-`, which missed the continuation lines
    of a `/-! ... -/` module docstring and so reported a hole in a solution Comparator was at that
    moment accepting. Lean block comments nest, hence the depth counter.
    """
    count, depth, i, n = 0, 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            i = text.find("\n", i)
            if i == -1:
                break
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0 and text.startswith("sorry", i):
            before = text[:i]
            after = text[i + 5:]
            boundary_before = not before or not (before[-1].isalnum() or before[-1] == "_")
            boundary_after = not after or not (after[0].isalnum() or after[0] == "_")
            if boundary_before and boundary_after:
                count += 1
            i += 5
            continue
        i += 1
    return count


# ------------------------------------------------------------------ verification opportunities

def dispatch_candidates() -> tuple[list[str], list[str]]:
    """Nodes whose solution is finished and unverified, and the ones that are blocked.

    The two cheap checks before offering a dispatch, both of which have caught a real problem:
    `comparator.json` must list every conclusion's challenge, because `record_receipt` refuses a
    partly-listed node after the run has already cost an approval; and the solution must be free
    of real holes.
    """
    ready: list[str] = []
    blocked: list[str] = []
    for node_id, node in sorted(ieantn.load_nodes().items()):
        solution = ROOT / "Solutions" / node_id
        if not solution.is_dir():
            continue
        conclusions = ieantn.conclusions_of(node)
        receipts = [ROOT / "receipts" / f"{node_id}.{c.get('id')}.json" for c in conclusions]
        if any(path.is_file() for path in receipts):
            continue

        reasons = []
        config = solution / "comparator.json"
        if not config.is_file():
            reasons.append("no comparator.json")
        else:
            try:
                listed = json.loads(config.read_text(encoding="utf-8")).get("theorem_names", [])
            except (OSError, json.JSONDecodeError) as error:
                listed, _ = [], reasons.append(f"comparator.json unreadable: {error}")
            missing = [c.get("challenge") for c in conclusions if c.get("challenge") not in listed]
            if missing:
                reasons.append("comparator.json omits " + ", ".join(f"`{m}`" for m in missing)
                               + " -- `record_receipt` refuses a partly listed node, so split it")
        holes = sum(real_sorries(f.read_text(encoding="utf-8", errors="replace"))
                    for f in solution_sources(solution))
        if holes:
            reasons.append(f"{holes} `sorry` in proof position")

        status = (node.get("node") or {}).get("status")
        note = "" if status == "awaiting-verification" else f" (status is `{status}`)"
        if reasons:
            blocked.append(f"- `{node_id}`{note}: " + "; ".join(reasons))
        else:
            ready.append(f"- `{node_id}`{note} -- {len(conclusions)} conclusion(s), covered, no holes")
    return ready, blocked


# ---------------------------------------------------------------------------- graph loose ends

def recorded_hypotheses(key: str, receipt_text: str | None) -> list[str] | None:
    """What a receipt says the verified challenge assumed, or None if there is no receipt.

    A receipt's `statement` maps every proposition Comparator was shown to its fingerprint: the
    conclusion itself, and one entry per declared import. So the hypothesis set it attests to is
    readable from the file -- no Lean, no network.
    """
    if receipt_text is None:
        return None
    try:
        statement = (json.loads(receipt_text) or {}).get("statement") or {}
    except (json.JSONDecodeError, AttributeError):
        return None
    return sorted(name for name in statement if name != key)


def voided_receipts() -> list[str]:
    """Receipts whose recorded hypotheses no longer match the node's declared imports.

    This is the gap that let #293 through. Rerouting four `FKS2.v1` corollaries off a refuted
    premise onto its corrected replacement was exactly right, and exactly what `housekeeping`
    asked for -- but all four carry Comparator receipts, and a receipt attests that a challenge
    with a PARTICULAR hypothesis set was proved. Change the set and the receipt no longer covers
    the challenge: "adding one leaves a claim Comparator was not asked about", as `assess` puts
    it. Four receipts went `BROKEN` on merge.

    Nothing caught it beforehand. `Network impact` passed, `check` does not compare a receipt to
    the node's imports, and the ready-to-dispatch section above looks for a MISSING receipt rather
    than an invalidated one. `status` does report it, but only after the fact and only where Lean
    can be built.

    Comparing the two sets needs neither, so it belongs here.
    """
    found = []
    for node_id, node in sorted(ieantn.load_nodes().items()):
        for conclusion in ieantn.conclusions_of(node):
            key = f"{node_id}.{conclusion.get('id')}"
            path = ROOT / "receipts" / f"{key}.json"
            if not path.is_file():
                continue
            recorded = recorded_hypotheses(
                key, path.read_text(encoding="utf-8", errors="replace"))
            if recorded is None:
                found.append(f"- `{key}`: receipt is unreadable")
                continue
            expected = sorted(dict.fromkeys(ieantn.imported_conclusion_keys(conclusion)))
            if recorded == expected:
                continue
            gained = [name for name in expected if name not in recorded]
            dropped = [name for name in recorded if name not in expected]
            parts = []
            if gained:
                parts.append("the receipt does not record "
                             + ", ".join(f"`{n}`" for n in gained))
            if dropped:
                parts.append("it still records " + ", ".join(f"`{n}`" for n in dropped))
            found.append(f"- `{key}` needs re-verifying: " + "; ".join(parts))
    return found


def loose_ends() -> list[str]:
    """Facts about the graph that nothing else reports."""
    found = []
    nodes = ieantn.load_nodes()
    keys = {f"{n}.{c.get('id')}" for n, node in nodes.items() for c in ieantn.conclusions_of(node)}
    for node_id, node in sorted(nodes.items()):
        for conclusion in ieantn.conclusions_of(node):
            key = f"{node_id}.{conclusion.get('id')}"
            refuted = conclusion.get("refuted")
            if refuted and not refuted.get("corrected"):
                issue = refuted.get("issue")
                found.append(f"- `{key}` is refuted with no `corrected` version named"
                             + (f" (#{issue})" if issue else ""))
            if refuted and refuted.get("corrected") not in keys and refuted.get("corrected"):
                found.append(f"- `{key}`'s `corrected` names `{refuted['corrected']}`, "
                             "which is not a conclusion in the network")
    return found


# -------------------------------------------------------------------------- pull request triage

#: What `gh pr list` is asked for. `statusCheckRollup` is here so the pre-review can see that a
#: pull request has no check runs at all, which on a fork usually means the workflow runs are
#: sitting in `action_required` waiting for a maintainer -- six were, and nothing said so.
PR_FIELDS = ("number,title,author,mergeStateStatus,isDraft,files,headRefName,"
             "statusCheckRollup")


def open_pull_requests() -> tuple[list[dict], str | None]:
    """The open pull requests, and an error string if they could not be listed.

    **The error must be returned rather than swallowed.** This function used to go through `sh`,
    which discards stderr, and return `[]` on any failure -- so when the scheduled job lacked the
    `pull-requests: read` scope, every run reported "No mechanical findings on any open pull
    request" having examined none of them. An empty list and a failed call look identical from the
    outside and mean opposite things, so they are no longer spelled the same way.
    """
    result = subprocess.run(
        ["gh", "pr", "list", "--limit", "60", "--json", PR_FIELDS],
        cwd=ROOT, capture_output=True, encoding="utf-8", errors="replace")
    if result.returncode != 0:
        detail = " ".join((result.stderr or "").split())[:400] or "no stderr"
        return [], f"`gh pr list` failed (exit {result.returncode}): {detail}"
    if not result.stdout.strip():
        return [], "`gh pr list` returned nothing at all, not even an empty list"
    try:
        return json.loads(result.stdout), None
    except json.JSONDecodeError as exc:
        return [], f"`gh pr list` returned unparseable JSON: {exc}"


def changed_paths(pr: dict) -> list[str]:
    return [f["path"] for f in pr.get("files") or []]


def review_notes(pr: dict, others: list[dict] | None = None) -> list[str]:
    """The mechanical findings for one pull request, each one a fact rather than an opinion."""
    number = pr["number"]
    paths = changed_paths(pr)
    notes: list[str] = []

    # Conflicts against the base. This is a finding rather than a parenthetical: `DIRTY` is the
    # one `mergeStateStatus` value that always needs a person, and while every pull request was
    # being tagged `(BEHIND)` it would have been read as more of the same.
    if pr.get("mergeStateStatus") == "DIRTY":
        notes.append("conflicts with the base branch and cannot be merged as it stands -- it "
                     "needs a rebase, or `python scripts/triage.py integrate` if it is one of a "
                     "set meant to land together")

    # No check runs at all. On a fork from a new contributor GitHub holds the workflow runs in
    # `action_required` until a maintainer approves them, and the pull request then shows no
    # checks rather than a pending or failing one -- indistinguishable, from the pull request
    # page, from a repository with no CI. Six were sitting like this at once, all reviewed as
    # though CI had passed. A draft is exempt; so is a pull request touching nothing CI covers.
    if not (pr.get("statusCheckRollup") or []) and not pr.get("isDraft") and paths:
        notes.append("no check runs at all -- if this is a fork, the runs are probably held in "
                     "`action_required` awaiting a maintainer's approval, so nothing has been "
                     "built or checked")

    # Two open pull requests editing the same file. Not a conflict by itself -- it is the cheap
    # signal that one is worth computing, and `python scripts/triage.py compose` is the thing
    # that actually decides. #327 and #333 were independent rewrites of one audit, and #322 and
    # #328 both edited one note in `Buthe/v1/formalization.yaml`.
    #
    # The two registries are excluded. Every new node touches `Nodes.lean` and every new bridge
    # touches `Bridges.lean`, both by appending an `import` line, and git merges those appends
    # without complaint -- `compose` passed #290/#330 and #326/#328 even though each pair shares
    # one. A check that fires on every pull request of a kind is one reviewers learn to skip.
    mine = set(paths) - REGISTRIES
    for other in others or []:
        if other["number"] == number:
            continue
        shared = sorted(mine & (set(changed_paths(other)) - REGISTRIES))
        if shared:
            notes.append(f"edits the same file(s) as **#{other['number']}**: "
                         + ", ".join(f"`{x}`" for x in shared[:4])
                         + (f" (+{len(shared) - 4} more)" if len(shared) > 4 else "")
                         + " -- run `python scripts/triage.py compose` before queueing both")

    owned = sorted({p for p in paths for o in OWNED if p.startswith(o)})
    if owned:
        notes.append("needs a code-owner review (`CODEOWNERS`): " + ", ".join(f"`{p}`" for p in owned))

    views = [p for p in paths
             if p in {"STATE.md", "GRAPH.md", "docs/graph.html"} or p.startswith("docs/nodes/")]
    if views:
        notes.append("carries generated views, which CI rejects: " + ", ".join(f"`{v}`" for v in views))

    ref = f"pr-maint-{number}"
    if subprocess.run(["git", "fetch", "-q", "origin", f"pull/{number}/head:{ref}", "-f"],
                      cwd=ROOT, capture_output=True).returncode != 0:
        notes.append("could not fetch the head; checks below were skipped")
        return notes

    try:
        # Scaffolding in a file humans read. #290 shipped "DRAFT ... not compiled" into two
        # `Conclusions.lean` files, which CI cannot see and which were false by the time it ran.
        for path in paths:
            if not path.endswith("Conclusions.lean"):
                continue
            text = git_text(ref, path) or ""
            for n, line in enumerate(text.splitlines(), 1):
                if SCAFFOLD.search(line):
                    notes.append(f"scaffolding left in a reviewed file -- `{path}:{n}`: "
                                 f"{line.strip()[:90]}")

        # `node.status` against what is in the tree. Four pull requests in one week set `active`
        # or `awaiting-solution` on a node holding a complete, unverified solution.
        for path in paths:
            if not re.fullmatch(r"IEANTN/Nodes/[^/]+/[^/]+/formalization\.yaml", path):
                continue
            raw = git_text(ref, path)
            if raw is None:
                continue
            try:
                import yaml
                meta = yaml.safe_load(raw) or {}
            except Exception:
                continue
            node_id = ((meta.get("node") or {}).get("id")) or ""
            status = (meta.get("node") or {}).get("status")
            conclusions = meta.get("conclusions") or []
            has_solution = bool(sh("git", "ls-tree", "--name-only", f"{ref}:Solutions/{node_id}"))
            has_receipt = any(
                git_text(ref, f"receipts/{node_id}.{c.get('id')}.json") is not None
                for c in conclusions if isinstance(c, dict))
            if has_solution and not has_receipt and status != "awaiting-verification":
                notes.append(f"`{node_id}` has a solution and no receipt but says "
                             f"`status: {status}` -- the convention is `awaiting-verification` "
                             "(see docs/NODES.md)")

            # Does this pull request change the imports of a conclusion that already holds a
            # receipt? That voids the receipt, because a receipt attests a challenge with one
            # particular hypothesis set. #293 did it to four `FKS2.v1` corollaries and nothing
            # said so until they went `BROKEN` on `main` after merge. The receipt read here is
            # the one on disk -- the merged state the pull request would land against.
            for entry in conclusions:
                if not isinstance(entry, dict):
                    continue
                cid = entry.get("id")
                conclusion_key = f"{node_id}.{cid}"
                receipt_path = ROOT / "receipts" / f"{conclusion_key}.json"
                if not receipt_path.is_file():
                    continue
                recorded = recorded_hypotheses(
                    conclusion_key, receipt_path.read_text(encoding="utf-8", errors="replace"))
                theirs = sorted(dict.fromkeys(ieantn.imported_conclusion_keys(entry)))
                if recorded is not None and recorded != theirs:
                    notes.append(
                        f"`{conclusion_key}` holds a receipt recording "
                        f"{', '.join(f'`{n}`' for n in recorded) or 'no hypotheses'}, but this "
                        f"branch imports {', '.join(f'`{n}`' for n in theirs) or 'none'} -- the "
                        "receipt would not cover the new challenge, so the node needs "
                        "re-verifying after merge")

            # Does `comparator.json` name every challenge? `record_receipt` refuses a node that
            # is only partly listed, so a solution missing one name passes every local check and
            # then fails at the end of a verification run. This is the check the module docstring
            # has always promised and never performed.
            cj = git_text(ref, f"Solutions/{node_id}/comparator.json")
            if cj is not None:
                try:
                    names = set(json.loads(cj).get("theorem_names") or [])
                except json.JSONDecodeError:
                    notes.append(f"`Solutions/{node_id}/comparator.json` is not valid JSON")
                else:
                    wanted: set[str] = {str(c["challenge"]) for c in conclusions
                                        if isinstance(c, dict) and c.get("challenge")}
                    missing = sorted(wanted - names)
                    extra = sorted(names - wanted)
                    if missing:
                        notes.append(
                            f"`Solutions/{node_id}/comparator.json` does not name "
                            + ", ".join(f"`{m}`" for m in missing)
                            + " -- `record_receipt` refuses a partly-listed node, so the "
                              "verification would fail after Comparator has already run")
                    if extra:
                        notes.append(f"`Solutions/{node_id}/comparator.json` names "
                                     + ", ".join(f"`{e}`" for e in extra)
                                     + ", which is not a challenge of this node")

            # A solution must pin exactly what the core pins, or the receipt records a different
            # environment than the one the statements were elaborated in.
            core_toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
            theirs = git_text(ref, f"Solutions/{node_id}/lean-toolchain")
            if theirs is not None and theirs.strip() != core_toolchain:
                notes.append(f"`Solutions/{node_id}/lean-toolchain` is `{theirs.strip()}`, "
                             f"core is `{core_toolchain}`")
    finally:
        subprocess.run(["git", "branch", "-q", "-D", ref], cwd=ROOT, capture_output=True)
    return notes


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-pull-requests", action="store_true",
                        help="the graph sections only; no `gh` calls")
    args = parser.parse_args()

    ready, blocked = dispatch_candidates()
    print("## Ready for a Comparator run\n")
    print("\n".join(ready) if ready else "- nothing: every solution on `main` holds a receipt.")
    print("\nDispatch needs a branch -- `verify.yml` refuses the default branch -- and the "
          "maintainer's approval at the gate.\n")

    if blocked:
        print("## Has a solution, but cannot be verified yet\n")
        print("\n".join(blocked) + "\n")

    voided = voided_receipts()
    if voided:
        print("## Receipts that no longer cover their challenge\n")
        print("A receipt attests that a challenge with a particular hypothesis set was proved. "
              "These no longer match the node's imports, so the verification does not cover what "
              "is now claimed. Re-verify the node; `status` grades these `BROKEN`.\n")
        print("\n".join(voided) + "\n")

    ends = loose_ends()
    if ends:
        print("## Graph loose ends\n")
        print("\n".join(ends) + "\n")

    if args.skip_pull_requests:
        return 0

    print("## Pull request pre-review\n")
    print("Mechanical findings only -- facts a reviewer would otherwise establish by hand. "
          "A pull request with nothing listed is not thereby approved; the mathematics is "
          "still unread.\n")
    prs, error = open_pull_requests()
    if error:
        print(f"**The pull requests could not be read, so none were examined.** {error}\n")
        print("This is a failure, not a clean bill of health. The scheduled job needs "
              "`pull-requests: read`; a local run needs `gh auth login`.\n")
        return 1
    if not prs:
        print("No open pull requests.\n")
        return 0

    stale = behind_note(prs)
    if stale:
        print(f"{stale}\n")

    any_notes = False
    for pr in sorted(prs, key=lambda p: -p["number"]):
        notes = review_notes(pr, prs)
        state = pr.get("mergeStateStatus")
        flags = ([] if state in UNINFORMATIVE else [state]) \
            + (["draft"] if pr.get("isDraft") else [])
        label = f" ({'/'.join(f for f in flags if f)})" if any(flags) else ""
        head = (f"- **#{pr['number']}**{label} "
                f"by `{(pr.get('author') or {}).get('login')}` -- {pr.get('title')}")
        if notes:
            any_notes = True
            print(head)
            for note in notes:
                print(f"  - {note}")
        else:
            print(head + "  -- nothing mechanical")
    if not any_notes:
        print("\nNo mechanical findings on any open pull request.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
