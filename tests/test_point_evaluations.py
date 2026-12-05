#!/usr/bin/env python3
"""A `numerical` justification on a statement that is really one closed inequality.

Issue 260: `ButheNumerics.v1.lemma_3_constant_gt_at_10` asserted

    0.1 < primeCounting 10 - li 10 + (10 - Chebyshev.theta 10) / Real.log 10

where the right-hand side is `-0.1448739805`. It was **false**, not vacuous, and no part of the
toolchain could see it: `check` looks at shape, closure, acyclicity and receipt provenance, none
of which evaluate an inequality, and `housekeeping` queues work by designated kind, where
`numerical` counts as justified and so is never queued.

`point_evaluation` is the narrow syntactic test that separates a closed evaluation -- which a
Lean proof could settle, and which therefore belongs in the queue -- from the large searches
`numerical` is meant for. These tests pin both directions, because a queue of tasks nobody can
action is the failure mode this report has already been through once.
"""
from __future__ import annotations

import contextlib
import importlib.util
import io
import pathlib
import unittest

from test_ieantn import FixtureRepo
from test_ieantn import ieantn as fixture_ieantn

_SPEC = importlib.util.spec_from_file_location(
    "ieantn", pathlib.Path(__file__).resolve().parent.parent / "scripts" / "ieantn.py"
)
assert _SPEC and _SPEC.loader
ieantn = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(ieantn)


def statement(node_id: str, cid: str) -> str:
    """The Lean source of one conclusion, as `housekeeping` reads it."""
    return ieantn.read_declaration(node_id, cid)[1]


class TestPointEvaluationRecognisesClosedArithmetic(unittest.TestCase):
    def test_the_false_buthe_constant_is_a_point_evaluation(self) -> None:
        """The statement issue 260 is about. This is the case the test exists for."""
        source = statement("ButheNumerics.v1", "lemma_3_constant_gt_at_10")
        self.assertIn("primeCounting 10", source)
        self.assertTrue(ieantn.point_evaluation(source))

    def test_its_true_sibling_is_too(self) -> None:
        """`A(1500) <= 0` is true, and equally provable. Both belong in the queue."""
        self.assertTrue(
            ieantn.point_evaluation(statement("ButheNumerics.v1", "lemma_3_constant_nonpos"))
        )

    def test_a_rescaling_norm_num_would_close(self) -> None:
        self.assertTrue(
            ieantn.point_evaluation(statement("FKS.v1", "rescaled_C_is_short_of_two"))
        )


class TestPointEvaluationExcludesRealComputations(unittest.TestCase):
    """The exclusions matter as much as the inclusions: each of these is `numerical` correctly."""

    def test_a_predicate_hiding_an_exhaustive_search(self) -> None:
        """`RiemannHypothesisUpTo (10 ^ 11)` quantifies inside its own definition."""
        source = statement("FKBJ.v1", "rh_up_to")
        self.assertIn("RiemannHypothesisUpTo", source)
        self.assertFalse(ieantn.point_evaluation(source))

    def test_a_goldbach_verification(self) -> None:
        self.assertFalse(ieantn.point_evaluation(statement("OliveiraESilva2014.v1",
                                                           "even_up_to_4e18")))

    def test_a_claim_about_a_set_of_zeros(self) -> None:
        """Ranging over a set is not a point evaluation, even written as an equation."""
        source = statement("LowZeroes.v1", "no_zeroes_below_first_ordinate")
        self.assertIn("Set.Ioo", source)
        self.assertFalse(ieantn.point_evaluation(source))

    def test_a_quantified_bound(self) -> None:
        self.assertFalse(ieantn.point_evaluation(statement("Buthe.v2", "lemma_3_bounds")))

    def test_a_body_that_could_not_be_read(self) -> None:
        self.assertFalse(ieantn.point_evaluation(""))
        self.assertFalse(ieantn.point_evaluation("def thing : Prop :="))


class TestTheQueueNamesThem(unittest.TestCase):
    def test_housekeeping_queues_a_provable_point_evaluation(self) -> None:
        """The regression that matters: before this, nothing in the tooling mentioned these.

        Pinned to the *set* rather than to a named conclusion, because the named one keeps
        getting resolved. This test first named `ButheNumerics.v1.lemma_3_constant_gt_at_10`,
        which was then refuted (#260) and so stopped being provable work; it was repointed at
        `lemma_3_constant_nonpos`, which `ButheNumerics.v2` then proved, so that conclusion
        became `bridged` and left the queue too. Then #331 designated the verified bridges on
        the two `FKS.v1` rescalings, which were the last two, and the set became empty.

        Three breakages, every one of them caused by the work being *finished*. So the
        anti-vacuity guard that used to live here -- an assertion that the repository still
        contains at least one queueable point evaluation -- has moved to
        `TestTheQueueNamesThemInAConstructedRepository` below, where a fixture supplies the
        example and no amount of progress can take it away. What is left here is the half that
        was always about the real network: whichever queueable point evaluations exist are
        queued. If there are none, there is nothing to miss, and that is success rather than a
        regression.
        """
        import contextlib
        import io

        expected = {
            f"{node_id}.{cid}"
            for node_id, node in ieantn.load_nodes().items()
            for conclusion in ieantn.conclusions_of(node)
            if (cid := str(conclusion.get("id") or ""))
            and ieantn.designated_kind(conclusion) == "numerical"
            and not conclusion.get("refuted")
            and ieantn.point_evaluation(statement(node_id, cid))
        }
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            ieantn.housekeeping()
        printed = out.getvalue()
        for key in sorted(expected):
            with self.subTest(conclusion=key):
                self.assertIn(f"prove     {key}", printed)
        if expected:
            self.assertIn("a closed evaluation Lean can settle", printed)

    def test_a_refuted_statement_is_not_queued_as_provable(self) -> None:
        """Sending someone after a proof that cannot exist is worse than saying nothing."""
        import contextlib
        import io

        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            ieantn.housekeeping()
        printed = out.getvalue()
        self.assertNotIn("prove     ButheNumerics.v1.lemma_3_constant_gt_at_10", printed)

    def test_every_queued_statement_really_is_closed(self) -> None:
        """A property, so the queue cannot fill up with tasks nobody can action."""
        for node_id, node in ieantn.load_nodes().items():
            for conclusion in ieantn.conclusions_of(node):
                cid = conclusion.get("id")
                if ieantn.designated_kind(conclusion) != "numerical":
                    continue
                source = statement(node_id, cid)
                if not ieantn.point_evaluation(source):
                    continue
                body = source.partition(":=")[2]
                with self.subTest(conclusion=f"{node_id}.{cid}"):
                    self.assertNotIn("∀", body)
                    self.assertNotIn("∃", body)
                    self.assertNotIn("Set", ieantn.LEAN_NAME_RE.findall(body))


class TestTheQueueNamesThemInAConstructedRepository(FixtureRepo):
    """The anti-vacuity half, which the real network can no longer provide.

    `FixtureRepo` comes from `test_ieantn`, and so does the `ieantn` module it redirects at a
    temporary tree -- a *different* module object from the one loaded at the top of this file.
    Everything in this class therefore goes through `fixture_ieantn`; using the module above
    would read the real repository and silently test nothing.
    """

    #: One closed inequality: no quantifier, no `Set`, and a comparison. That is exactly what
    #: `point_evaluation` recognises, and `numerical` on it is the category error being queued.
    POINT_EVALUATION = """
- id: main
  declaration: {node}.main
  challenge: {node}.challenge_main
  imports: []
  justifications:
    - id: computed
      kind: numerical
      source: Somebody
      locator: "a table"
      note: "Asserted on a computation, which is the category error this queue exists to catch."
  designated: computed
"""

    def write_point_evaluation(self, node_id: str = "A.v1") -> None:
        directory = self.write_node(node_id, self.POINT_EVALUATION)
        (directory / "Conclusions.lean").write_text(
            f"import IEANTN.Vocabulary\n\nnamespace {node_id}\n\n"
            "def main : Prop := (0.1 : \u211d) < 2 - 1\n\n"
            f"end {node_id}\n",
            encoding="utf-8",
        )

    def housekeeping_output(self) -> str:
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            fixture_ieantn.housekeeping()
        return out.getvalue()

    def test_the_fixture_really_is_a_point_evaluation(self) -> None:
        """If this stops holding, the test below would pass without exercising anything."""
        self.write_point_evaluation()
        source = fixture_ieantn.read_declaration("A.v1", "main")[1]
        self.assertTrue(fixture_ieantn.point_evaluation(source), source)

    def test_it_is_queued_as_provable(self) -> None:
        self.write_point_evaluation()
        printed = self.housekeeping_output()
        self.assertIn("prove     A.v1.main", printed)
        self.assertIn("a closed evaluation Lean can settle", printed)

    def test_designating_a_bridge_takes_it_out_of_the_queue(self) -> None:
        """What #331 did to the last two real ones, done deliberately."""
        self.write_point_evaluation()
        self.assertIn("prove     A.v1.main", self.housekeeping_output())
        directory = self.root / "IEANTN" / "Nodes" / "A" / "v1"
        path = directory / "formalization.yaml"
        path.write_text(
            path.read_text(encoding="utf-8").replace("kind: numerical", "kind: literature"),
            encoding="utf-8")
        self.assertNotIn("prove     A.v1.main", self.housekeeping_output())


if __name__ == "__main__":
    unittest.main()
