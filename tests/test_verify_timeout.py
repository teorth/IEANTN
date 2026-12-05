#!/usr/bin/env python3
"""Comparator's time limit is a dispatch input, and these are the properties that makes safe.

The `ZetaZeroLocations` ranges are why it is adjustable at all. `(0, 1000]` measured 67 minutes in
CI -- about 25% faster than the contributor's reference box once the ~6 minutes of tool-building
are subtracted -- and rescaling the measured table that way projects every range above height 4000
past the old flat 180. A flat 360 instead would have meant an ordinary wedged run burning six hours
of someone's attention, so the limit travels with the dispatch and the default stays 180.

Three things have to hold for that to be an improvement rather than a new way to lose a run:

* the default is still 180, so an ordinary dispatch is unchanged;
* a malformed or out-of-range value fails in `plan`, which is a five-minute job *before* the
  approval gate -- not after a maintainer has spent an approval;
* the figure reaches the run summary, which is written before the gate, because approving a
  six-hour run is a different commitment from approving a one-hour one.

The validation is tested by running the workflow's own embedded Python rather than a copy of it, so
the test cannot drift away from the thing it checks.
"""
from __future__ import annotations

import ast
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

import yaml

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORKFLOW = ROOT / ".github" / "workflows" / "verify.yml"


def workflow() -> dict:
    return yaml.safe_load(WORKFLOW.read_text(encoding="utf-8"))


def dispatch_inputs() -> dict:
    # `on` is parsed by PyYAML as the boolean True, this file being YAML 1.1.
    data = workflow()
    trigger = data.get("on", data.get(True))
    assert isinstance(trigger, dict), "verify.yml has no `on:` mapping"
    return trigger["workflow_dispatch"]["inputs"]


def plan_script() -> str:
    """The Python heredoc inside `plan`, dedented to column zero."""
    step = workflow()["jobs"]["plan"]["steps"][0]["run"]
    body = step.split("<<'PY'", 1)[1].rsplit("PY", 1)[0]
    lines = [line[10:] if line.startswith(" " * 10) else line for line in body.splitlines()]
    return "\n".join(lines)


def run_plan(nodes: str, branches: str, timeout: str | None) -> tuple[int, str, str]:
    """Run `plan`'s own script the way the workflow runs it. Returns (rc, stderr, summary)."""
    with tempfile.TemporaryDirectory() as box:
        out = pathlib.Path(box) / "output"
        summary = pathlib.Path(box) / "summary"
        out.touch()
        summary.touch()
        script = pathlib.Path(box) / "plan.py"
        script.write_text(plan_script(), encoding="utf-8")
        env = dict(os.environ)
        env.update(NODES=nodes, BRANCHES=branches,
                   GITHUB_OUTPUT=str(out), GITHUB_STEP_SUMMARY=str(summary))
        if timeout is not None:
            env["TIMEOUT"] = timeout
        else:
            env.pop("TIMEOUT", None)
        done = subprocess.run([sys.executable, "-I", str(script)], env=env,
                              capture_output=True, text=True, encoding="utf-8")
        return done.returncode, done.stderr, out.read_text(encoding="utf-8") + \
            summary.read_text(encoding="utf-8")


class TestTheLimitTravelsWithTheDispatch(unittest.TestCase):
    def test_the_input_exists_and_defaults_to_180(self) -> None:
        """An ordinary dispatch must be unchanged by this."""
        spec = dispatch_inputs()["timeout"]
        self.assertEqual(str(spec["default"]), "180")
        self.assertFalse(spec.get("required", False),
                         "requiring it would break every existing dispatch command")

    def test_the_comparator_job_reads_it_from_plan(self) -> None:
        """Not a literal, and not `inputs.timeout` directly -- `plan` is where it is validated."""
        limit = workflow()["jobs"]["comparator"]["timeout-minutes"]
        self.assertIn("needs.plan.outputs.timeout", str(limit))
        self.assertIn("fromJSON", str(limit),
                      "a job output is a string; timeout-minutes needs a number")

    def test_plan_still_runs_before_the_gate(self) -> None:
        """The validation is only early if nothing has been approved when it runs."""
        jobs = workflow()["jobs"]
        self.assertEqual(jobs["gate"]["needs"], "plan")
        self.assertIn("gate", jobs["comparator"]["needs"])
        self.assertNotIn("environment", jobs["plan"],
                         "plan must not itself sit behind the approval gate")

    def test_the_receipt_job_limit_is_untouched(self) -> None:
        """It builds the core, not the solution, so it does not scale with the range."""
        self.assertEqual(workflow()["jobs"]["receipt"]["timeout-minutes"], 60)


class TestPlanValidatesBeforeAnApprovalIsSpent(unittest.TestCase):
    def test_the_default_is_used_when_nothing_is_passed(self) -> None:
        rc, err, written = run_plan("A.v1", "b", None)
        self.assertEqual(rc, 0, err)
        self.assertIn("timeout=180", written)

    def test_a_longer_limit_is_accepted_and_reported(self) -> None:
        rc, err, written = run_plan("A.v1", "b", "360")
        self.assertEqual(rc, 0, err)
        self.assertIn("timeout=360", written)
        self.assertIn("360 minutes per node", written,
                      "the approver has to see the length they are approving")

    def test_a_limit_above_githubs_ceiling_is_refused(self) -> None:
        """GitHub kills a hosted job at 360, so a larger number would only hide the kill."""
        rc, err, _ = run_plan("A.v1", "b", "600")
        self.assertNotEqual(rc, 0)
        self.assertIn("360", err)

    def test_a_tiny_limit_is_refused(self) -> None:
        """It would kill Comparator mid-proof, and the failure would read like a rejection."""
        self.assertNotEqual(run_plan("A.v1", "b", "1")[0], 0)

    def test_a_non_numeric_limit_is_refused(self) -> None:
        for bad in ["180m", "3.5", "", "-10", "1e3"]:
            with self.subTest(bad=bad):
                rc, _, written = run_plan("A.v1", "b", bad)
                if bad == "":
                    # Empty means "not given", which the workflow's own default covers.
                    self.assertEqual(rc, 0)
                    self.assertIn("timeout=180", written)
                else:
                    self.assertNotEqual(rc, 0, f"`{bad}` must not reach timeout-minutes")

    def test_the_node_and_branch_checks_still_bite(self) -> None:
        """The timeout check is additional, not a replacement."""
        self.assertNotEqual(run_plan("A.v1,A.v1", "b,c", None)[0], 0, "repeated node")
        self.assertNotEqual(run_plan("A.v1", "b,c", None)[0], 0, "branch count mismatch")
        self.assertNotEqual(run_plan("not-a-node", "b", None)[0], 0, "malformed node id")


class TestTheScriptPassesItThrough(unittest.TestCase):
    def test_ieantn_sends_the_flag_only_when_asked(self) -> None:
        import test_ieantn  # noqa: PLC0415 -- the fixture harness lives beside this file
        ieantn = test_ieantn.ieantn
        sent: list[list[str]] = []

        def fake_run(args, **kwargs):
            sent.append(list(args))
            return ieantn.subprocess.CompletedProcess(
                args, 0, "https://github.com/teorth/IEANTN/actions/runs/7\n", "")

        for timeout, expected in [(None, False), (360, True)]:
            sent.clear()
            with unittest.mock.patch.object(ieantn, "repository_slug",
                                            return_value="teorth/IEANTN"), \
                 unittest.mock.patch.object(ieantn, "remote_branch_sha", return_value="tip"), \
                 unittest.mock.patch.object(ieantn.subprocess, "run", side_effect=fake_run), \
                 unittest.mock.patch.object(ieantn, "_gh_json",
                                            side_effect=lambda a: "completed\tsuccess"), \
                 unittest.mock.patch.object(ieantn.time, "sleep"):
                ieantn.verify("A.v1", "b", dispatch=True, precheck=False, timeout=timeout)
            flags = [a for call in sent for a in call]
            self.assertEqual(any(a.startswith("timeout=") for a in flags), expected,
                             f"timeout={timeout} should {'' if expected else 'not '}be sent")
            if expected:
                self.assertIn("timeout=360", flags)

    def test_an_out_of_range_flag_is_refused_without_dispatching(self) -> None:
        import test_ieantn  # noqa: PLC0415
        ieantn = test_ieantn.ieantn
        with unittest.mock.patch.object(ieantn, "repository_slug", return_value="teorth/IEANTN"), \
             unittest.mock.patch.object(ieantn.subprocess, "run") as ran:
            self.assertFalse(
                ieantn.verify("A.v1", "b", dispatch=True, precheck=False, timeout=600))
        ran.assert_not_called()


class TestTheWorkflowStillParsesAsPython(unittest.TestCase):
    def test_the_embedded_plan_script_compiles(self) -> None:
        ast.parse(plan_script())


if __name__ == "__main__":
    unittest.main()
