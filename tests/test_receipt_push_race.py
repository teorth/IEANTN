#!/usr/bin/env python3
"""One branch can carry several nodes, and each node's receipt is pushed to it separately.

`verify.yml`'s `plan` rejects a repeated node but not a repeated branch, and #290 legitimately
carries two nodes on one branch. The receipt matrix runs `fail-fast: false` with no `max-parallel`,
so both legs check out the same commit, build for minutes, and push to the same ref. With a single
bare `git push` the loser was rejected non-fast-forward and its receipt was lost **after**
Comparator had already proved it -- the most expensive way available to lose a verification. Two
separate dispatches against one branch race identically and sit in different concurrency groups,
so serialising the matrix would not be enough either.

These are structural assertions about the workflow rather than a simulation of it. The race itself
was reproduced against real git repositories while the fix was written; what is guarded here is
that the three properties the fix depends on do not quietly go away:

* the push retries rather than giving up;
* it rebases, so the sibling's receipt survives;
* it is never forced, which would "fix" the symptom by discarding the sibling's receipt -- the
  exact loss the retry exists to prevent, made silent.
"""
from __future__ import annotations

import pathlib
import unittest

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORKFLOW = ROOT / ".github" / "workflows" / "verify.yml"


def receipt_job() -> dict:
    data = yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))
    return data["jobs"]["receipt"]


def commit_step() -> str:
    steps = receipt_job()["steps"]
    named = [s for s in steps if s.get("name") == "Commit"]
    assert len(named) == 1, "expected exactly one step named Commit in the receipt job"
    return named[0]["run"]


class TestTheReceiptPushSurvivesASibling(unittest.TestCase):
    def test_the_push_is_retried(self) -> None:
        """A single attempt is what lost the receipt."""
        script = commit_step()
        pushes = script.count("git push")
        self.assertEqual(pushes, 1, "one push statement, inside the retry loop")
        self.assertIn("for attempt in", script,
                      "the push must be retried, not attempted once")

    def test_the_retry_rebases_onto_the_branch(self) -> None:
        script = commit_step()
        self.assertIn("git fetch origin", script)
        self.assertIn("git rebase", script,
                      "the receipt has to be replayed onto whatever the sibling landed")

    def test_the_push_is_never_forced(self) -> None:
        """Forcing would discard the sibling's receipt -- the loss, made silent."""
        script = commit_step()
        for flag in ("--force", "-f ", "--force-with-lease", "+refs/"):
            self.assertNotIn(flag, script, f"the receipt push must not use {flag.strip()}")

    def test_a_rebase_that_conflicts_stops(self) -> None:
        """Two nodes' receipts are disjoint, so a conflict means something unexpected."""
        script = commit_step()
        self.assertIn("git rebase --abort", script)
        self.assertIn("exit 1", script, "a conflict must fail the job, not be resolved blindly")

    def test_the_checkout_has_history_to_rebase_against(self) -> None:
        """A depth-1 checkout has no merge base, so the rebase would have nothing to stand on."""
        checkouts = [s for s in receipt_job()["steps"]
                     if str(s.get("uses", "")).startswith("actions/checkout")]
        self.assertEqual(len(checkouts), 1)
        self.assertEqual(checkouts[0].get("with", {}).get("fetch-depth"), 0)

    def test_the_default_branch_guard_is_still_there(self) -> None:
        """The retry must not have become a way around the one thing this step refuses."""
        script = commit_step()
        self.assertIn("DEFAULT_BRANCH", script)
        self.assertIn("refusing to commit a receipt directly to", script)


if __name__ == "__main__":
    unittest.main()
