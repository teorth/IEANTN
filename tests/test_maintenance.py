#!/usr/bin/env python3
"""The maintenance pass must not invent work, and must not hide it.

`real_sorries` decides whether a finished solution gets offered for a Comparator run. Both
directions are costly and neither is cosmetic:

* over-count and a complete solution is reported as unverifiable, so the dispatch never happens.
  The first version of the heuristic did exactly this to `Schoenfeld1976Numerics.v1`, whose 268
  files contain the word only in prose -- including "sorry-free prefix" on a continuation line of
  a `/-! ... -/` docstring, which a per-line prefix test cannot see;
* under-count and an incomplete solution is dispatched, which costs the maintainer an approval and
  a quarter of an hour before Comparator rejects it.
"""
from __future__ import annotations

import importlib.util
import json
import pathlib
import unittest

ROOT = pathlib.Path(__file__).resolve().parent.parent
_spec = importlib.util.spec_from_file_location("maintenance", ROOT / "scripts" / "maintenance.py")
assert _spec and _spec.loader
maintenance = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(maintenance)
real_sorries = maintenance.real_sorries


class TestProseIsNotAHole(unittest.TestCase):
    def test_a_backticked_mention(self) -> None:
        self.assertEqual(real_sorries("/-- proved with no `sorry` here -/\ntheorem a : True := trivial\n"), 0)

    def test_a_docstring_continuation_line(self) -> None:
        """The regression. `sorry-free` sits on a line that starts with neither `--` nor `/-`."""
        text = ("/-!\n"
                "# Prefix\n"
                "PrimeNumberTheoremAnd/StrongPNT.lean (sorry-free prefix, truncated before X).\n"
                "-/\n"
                "theorem a : True := trivial\n")
        self.assertEqual(real_sorries(text), 0)

    def test_the_new_solution_boilerplate(self) -> None:
        """Every scaffolded solution carries this, so counting it would flag all of them."""
        text = ("/-!\n"
                "Replace each `sorry` below. While any remain, record progress in the node's\n"
                "`formalization.yaml` under `progress`.\n"
                "-/\n"
                "theorem a : True := trivial\n")
        self.assertEqual(real_sorries(text), 0)

    def test_a_line_comment(self) -> None:
        self.assertEqual(real_sorries("theorem a : True := trivial  -- no sorry anywhere\n"), 0)

    def test_a_nested_block_comment(self) -> None:
        """Lean block comments nest, so a naive scan closes too early and then counts prose."""
        text = "/- outer /- inner -/ still inside, sorry mentioned -/\ntheorem a : True := trivial\n"
        self.assertEqual(real_sorries(text), 0)

    def test_an_identifier_that_merely_contains_it(self) -> None:
        self.assertEqual(real_sorries("theorem sorryish : True := trivial\ndef my_sorry_count := 0\n"), 0)


class TestAHoleIsAHole(unittest.TestCase):
    def test_a_bare_sorry(self) -> None:
        self.assertEqual(real_sorries("theorem a : True := by\n  sorry\n"), 1)

    def test_several(self) -> None:
        self.assertEqual(real_sorries("theorem a : True := by sorry\ntheorem b : True := by sorry\n"), 2)

    def test_after_a_closed_docstring(self) -> None:
        """Comment state must not leak past `-/`, or every hole after a docstring is missed."""
        self.assertEqual(real_sorries("/-- a `sorry` in prose -/\ntheorem a : True := by sorry\n"), 1)

    def test_a_sorry_at_end_of_file_without_a_newline(self) -> None:
        self.assertEqual(real_sorries("theorem a : True := by sorry"), 1)


class TestVoidedReceipts(unittest.TestCase):
    """A receipt covers a challenge with one particular hypothesis set.

    #293 rerouted four `FKS2.v1` corollaries off a refuted premise onto its corrected
    replacement -- right, and what `housekeeping` asked for -- but all four held receipts, so all
    four went `BROKEN` on merge. Nothing said so beforehand: `Network impact` passed, `check` does
    not compare a receipt to the node's imports, and the dispatch section looks for a missing
    receipt rather than an invalidated one.
    """

    def test_it_reads_the_hypotheses_out_of_a_receipt(self) -> None:
        text = json.dumps({"statement": {"A.v1.main": "d1", "B.v1.main": "d2"}})
        self.assertEqual(maintenance.recorded_hypotheses("A.v1.main", text), ["B.v1.main"])

    def test_no_receipt_is_not_a_mismatch(self) -> None:
        """None, not an empty list -- "no receipt" and "a receipt assuming nothing" differ."""
        self.assertIsNone(maintenance.recorded_hypotheses("A.v1.main", None))

    def test_an_unreadable_receipt_is_not_silently_a_match(self) -> None:
        self.assertIsNone(maintenance.recorded_hypotheses("A.v1.main", "{not json"))

    def test_a_receipt_assuming_nothing_reads_as_an_empty_set(self) -> None:
        text = json.dumps({"statement": {"A.v1.main": "d1"}})
        self.assertEqual(maintenance.recorded_hypotheses("A.v1.main", text), [])

    def test_every_report_is_a_genuine_mismatch(self) -> None:
        """A property against the real tree, so it survives `FKS2.v1` being re-verified.

        Asserting the four FKS2 findings by name would pass today and fail the moment the
        re-verification lands, which is the wrong way round for a regression test.
        """
        reported = {
            line.split("`")[1] for line in maintenance.voided_receipts() if "`" in line
        }
        for node_id, node in maintenance.ieantn.load_nodes().items():
            for conclusion in maintenance.ieantn.conclusions_of(node):
                key = f"{node_id}.{conclusion.get('id')}"
                path = ROOT / "receipts" / f"{key}.json"
                if not path.is_file():
                    self.assertNotIn(key, reported, f"{key} has no receipt to void")
                    continue
                recorded = maintenance.recorded_hypotheses(
                    key, path.read_text(encoding="utf-8", errors="replace"))
                expected = sorted(dict.fromkeys(
                    maintenance.ieantn.imported_conclusion_keys(conclusion)))
                with self.subTest(conclusion=key):
                    self.assertEqual(key in reported, recorded != expected)


class TestTheCommittedSolutions(unittest.TestCase):
    """Against the real tree: the solutions that hold receipts cannot contain holes.

    Comparator rejects `sorryAx`, so a receipted node is proof that its solution is hole-free.
    That makes this a property with an oracle rather than a restatement of the heuristic.
    """

    def test_no_receipted_solution_is_reported_as_holed(self) -> None:
        nodes = maintenance.ieantn.load_nodes()
        checked = 0
        for node_id, node in nodes.items():
            solution = ROOT / "Solutions" / node_id
            if not solution.is_dir():
                continue
            conclusions = maintenance.ieantn.conclusions_of(node)
            if not any((ROOT / "receipts" / f"{node_id}.{c.get('id')}.json").is_file()
                       for c in conclusions):
                continue
            checked += 1
            holes = sum(real_sorries(f.read_text(encoding="utf-8", errors="replace"))
                        for f in maintenance.solution_sources(solution))
            with self.subTest(node=node_id):
                self.assertEqual(holes, 0, f"{node_id} has a receipt, so Comparator found no hole")
        self.assertTrue(checked, "no receipted solution found to check against")


class TestAFailedListingIsNotAnEmptyOne(unittest.TestCase):
    """The bug this suite exists to prevent a second time.

    `open_pull_requests` used to funnel through `sh`, which discards stderr and returns `""` on
    any failure, and then `json.loads` on `""` was caught and turned into `[]`. The scheduled job
    lacked `pull-requests: read`, so every run since the pass was added printed "No mechanical
    findings on any open pull request" having read none of them -- for fifteen pull requests, over
    five days. Silence and success must not share a spelling.
    """

    def _with_gh(self, returncode: int, stdout: str, stderr: str = ""):
        """`open_pull_requests` with `subprocess.run` replaced for the duration."""
        class Result:
            pass

        result = Result()
        result.returncode, result.stdout, result.stderr = returncode, stdout, stderr
        original = maintenance.subprocess.run
        maintenance.subprocess.run = lambda *a, **k: result
        try:
            return maintenance.open_pull_requests()
        finally:
            maintenance.subprocess.run = original

    def test_a_refused_call_reports_the_error(self) -> None:
        prs, error = self._with_gh(1, "", "gh: Resource not accessible by integration (HTTP 403)")
        self.assertEqual(prs, [])
        self.assertIsNotNone(error)
        assert error is not None
        self.assertIn("403", error, "the actual error must reach the report, not be swallowed")

    def test_empty_output_is_an_error_not_an_empty_list(self) -> None:
        """`gh` printing nothing is a failure; a repository with no pull requests prints `[]`."""
        prs, error = self._with_gh(0, "")
        self.assertEqual(prs, [])
        self.assertIsNotNone(error)

    def test_unparseable_output_is_an_error(self) -> None:
        prs, error = self._with_gh(0, "not json at all")
        self.assertEqual(prs, [])
        self.assertIsNotNone(error)

    def test_genuinely_no_pull_requests_is_not_an_error(self) -> None:
        prs, error = self._with_gh(0, "[]")
        self.assertEqual(prs, [])
        self.assertIsNone(error, "an empty repository is not a broken token")

    def test_a_real_listing_comes_back_parsed(self) -> None:
        prs, error = self._with_gh(0, json.dumps([{"number": 7, "title": "t"}]))
        self.assertIsNone(error)
        self.assertEqual([p["number"] for p in prs], [7])


class TestUnapprovedChecksAreVisible(unittest.TestCase):
    """A fork's runs held in `action_required` show as no checks, not as pending ones.

    Six pull requests were in this state at once and every one of them read, from the pull
    request page, exactly like a repository without CI.
    """

    @staticmethod
    def _pr(**overrides):
        pr = {"number": 1, "statusCheckRollup": [], "isDraft": False,
              "files": [{"path": "README.md"}]}
        pr.update(overrides)
        return pr

    def _notes(self, pr, others=None):
        """`review_notes` without the git fetch: only the pre-fetch findings are under test."""
        original = maintenance.subprocess.run

        class Failed:
            returncode = 1

        maintenance.subprocess.run = lambda *a, **k: Failed()
        try:
            return maintenance.review_notes(pr, others)
        finally:
            maintenance.subprocess.run = original

    def test_no_check_runs_is_reported(self) -> None:
        notes = self._notes(self._pr())
        self.assertTrue(any("action_required" in n for n in notes), notes)

    def test_a_draft_is_exempt(self) -> None:
        notes = self._notes(self._pr(isDraft=True))
        self.assertFalse(any("action_required" in n for n in notes), notes)

    def test_a_pull_request_with_checks_is_quiet(self) -> None:
        notes = self._notes(self._pr(statusCheckRollup=[{"conclusion": "SUCCESS"}]))
        self.assertFalse(any("action_required" in n for n in notes), notes)


class TestOverlappingPullRequests(unittest.TestCase):
    def _notes(self, pr, others):
        original = maintenance.subprocess.run

        class Failed:
            returncode = 1

        maintenance.subprocess.run = lambda *a, **k: Failed()
        try:
            return maintenance.review_notes(pr, others)
        finally:
            maintenance.subprocess.run = original

    @staticmethod
    def _pr(number, *paths):
        return {"number": number, "statusCheckRollup": [{"conclusion": "SUCCESS"}],
                "isDraft": False, "files": [{"path": p} for p in paths]}

    def test_a_shared_node_file_is_reported(self) -> None:
        a = self._pr(1, "IEANTN/Nodes/Buthe/v1/formalization.yaml")
        b = self._pr(2, "IEANTN/Nodes/Buthe/v1/formalization.yaml")
        notes = self._notes(a, [a, b])
        self.assertTrue(any("same file" in n and "#2" in n for n in notes), notes)

    def test_the_append_only_registries_are_not_an_overlap(self) -> None:
        """Every new node touches `Nodes.lean`; git merges the appends and `compose` agrees."""
        for registry in sorted(maintenance.REGISTRIES):
            a = self._pr(1, registry)
            b = self._pr(2, registry)
            with self.subTest(registry=registry):
                self.assertEqual([n for n in self._notes(a, [a, b]) if "same file" in n], [])

    def test_a_pull_request_does_not_overlap_itself(self) -> None:
        a = self._pr(1, "IEANTN/Nodes/Buthe/v1/formalization.yaml")
        self.assertEqual([n for n in self._notes(a, [a]) if "same file" in n], [])


class TestComparatorCoverage(unittest.TestCase):
    """`record_receipt` refuses a node whose `comparator.json` lists only some of its challenges.

    So a solution missing one name passes every local check, costs the maintainer an approval and
    a quarter of an hour of Comparator time, and only then fails. The module docstring has
    promised this check since the pass was written; it was never implemented.
    """

    YAML = ("node:\n"
            "  id: Demo.v1\n"
            "  status: awaiting-verification\n"
            "conclusions:\n"
            "- id: first\n"
            "  challenge: Demo.v1.challenge_first\n"
            "- id: second\n"
            "  challenge: Demo.v1.challenge_second\n")

    def _notes(self, theorem_names):
        """`review_notes` over a one-node pull request with a synthetic tree."""
        pr = {"number": 9, "statusCheckRollup": [{"conclusion": "SUCCESS"}], "isDraft": False,
              "files": [{"path": "IEANTN/Nodes/Demo/v1/formalization.yaml"}]}

        def git_text(_ref, path):
            if path.endswith("formalization.yaml"):
                return self.YAML
            if path.endswith("comparator.json"):
                return json.dumps({"theorem_names": theorem_names})
            return None

        class Ok:
            returncode = 0
            stdout = ""

        originals = (maintenance.git_text, maintenance.sh, maintenance.subprocess.run)
        maintenance.git_text = git_text
        maintenance.sh = lambda *a, **k: ""           # no solution directory, no receipt
        maintenance.subprocess.run = lambda *a, **k: Ok()
        try:
            return maintenance.review_notes(pr)
        finally:
            maintenance.git_text, maintenance.sh, maintenance.subprocess.run = originals

    def test_a_missing_challenge_is_reported(self) -> None:
        notes = self._notes(["Demo.v1.challenge_first"])
        self.assertTrue(any("does not name" in n and "challenge_second" in n for n in notes),
                        notes)

    def test_full_coverage_is_quiet(self) -> None:
        notes = self._notes(["Demo.v1.challenge_first", "Demo.v1.challenge_second"])
        self.assertEqual([n for n in notes if "comparator.json" in n], [], notes)

    def test_a_name_that_is_not_a_challenge_is_reported(self) -> None:
        notes = self._notes(["Demo.v1.challenge_first", "Demo.v1.challenge_second",
                             "Demo.v1.challenge_typo"])
        self.assertTrue(any("challenge_typo" in n and "not a challenge" in n for n in notes),
                        notes)


class TestMergeStateIsReportedOnlyWhenItMeansSomething(unittest.TestCase):
    """`BEHIND` is not a finding; `DIRTY` is.

    `main` is not protected here, so a branch merges perfectly well while behind it, and every
    open pull request is behind it almost always -- all fifteen were tagged `(BEHIND)` at once.
    A label that appears on everything is read as decoration, which is exactly where `DIRTY`
    was being filed.
    """

    def _notes(self, state):
        pr = {"number": 4, "mergeStateStatus": state, "isDraft": False,
              "statusCheckRollup": [{"conclusion": "SUCCESS"}],
              "files": [{"path": "README.md"}]}
        original = maintenance.subprocess.run

        class Failed:
            returncode = 1

        maintenance.subprocess.run = lambda *a, **k: Failed()
        try:
            return maintenance.review_notes(pr)
        finally:
            maintenance.subprocess.run = original

    def test_conflicts_are_a_finding(self) -> None:
        self.assertTrue(any("conflicts with the base branch" in n for n in self._notes("DIRTY")),
                        self._notes("DIRTY"))

    def test_behind_is_not_a_finding(self) -> None:
        self.assertEqual([n for n in self._notes("BEHIND") if "conflicts" in n], [])

    def test_behind_and_clean_are_not_printed_beside_a_pull_request(self) -> None:
        for state in ("BEHIND", "CLEAN", "UNKNOWN", None):
            with self.subTest(state=state):
                self.assertIn(state, maintenance.UNINFORMATIVE)

    def test_dirty_is_printed_beside_a_pull_request(self) -> None:
        self.assertNotIn("DIRTY", maintenance.UNINFORMATIVE)


class TestBehindIsReportedOnceForTheSet(unittest.TestCase):
    """Suppressing the per-pull-request tag was right; calling it harmless was not.

    The default branch's ruleset sets `strict_required_status_checks_policy`, so a behind branch
    is refused outright -- `gh pr merge` answers "the head branch is not up to date with the base
    branch". #337 suppressed the flag with a comment claiming the opposite, which would leave a
    maintainer reading this file believing a blocked merge was something else.
    """

    @staticmethod
    def _prs(*states: str) -> list[dict]:
        return [{"number": 300 + i, "mergeStateStatus": s} for i, s in enumerate(states)]

    def test_nothing_is_said_when_no_branch_is_behind(self) -> None:
        self.assertEqual(maintenance.behind_note(self._prs("CLEAN", "DIRTY", "BLOCKED")), "")
        self.assertEqual(maintenance.behind_note([]), "")

    def test_every_behind_pull_request_is_named(self) -> None:
        note = maintenance.behind_note(self._prs("BEHIND", "CLEAN", "BEHIND"))
        self.assertIn("#300", note)
        self.assertIn("#302", note)
        self.assertNotIn("#301", note)
        self.assertIn("2 of these", note)

    def test_the_note_says_it_blocks_the_merge(self) -> None:
        """The whole point of the correction: a reader must not think it is cosmetic."""
        note = maintenance.behind_note(self._prs("BEHIND"))
        self.assertIn("cannot merge", note)
        self.assertIn("update-branch", note, "and how to clear it")

    def test_the_note_warns_that_a_fork_rerun_needs_approval(self) -> None:
        """Updating a fork's branch starts a run that sits at `action_required`."""
        self.assertIn("approve", maintenance.behind_note(self._prs("BEHIND")))


if __name__ == "__main__":
    unittest.main()
