#!/usr/bin/env python3
"""Every justification needs a `note`, and until now nothing said so.

All 335 justifications on `main` carried one. #326 nearly became the first without: a `bridged`
entry with `id`, `kind`, `from` and `bridge`, valid YAML, past every other gate in `check_graph`.
It was found by counting, not by any check.

That is also the case where the omission costs most. The note is where an *undesignated*
justification says why it is undesignated, and without it the natural reading of "not designated"
is "not verified". On #326 that reading would have been wrong in both directions: the premise node
holds a receipt, and so does the conclusion -- the bridge is undesignated because a direct receipt
outranks one reached through another node, which is not something a reader can guess from four
fields.

What this enforces is presence, not quality. It cannot tell a five-word note from a useful one, and
the `lean-comparator` notes are written by the verification workflow so they always pass. Presence
is the part that was being lost silently.
"""
from __future__ import annotations

import pathlib
import unittest

import yaml

from test_ieantn import FixtureRepo, ieantn

ROOT = pathlib.Path(__file__).resolve().parent.parent

#: A `numerical` justification, fully formed. `{note}` is substituted per test.
CONCLUSION = """
- id: main
  declaration: {node}.main
  challenge: {node}.challenge_main
  imports: []
  imports_status: none
  justifications:
    - id: ground
      kind: numerical
      source: Somebody
      locator: "Table 1"
{note}
  designated: ground
"""

WITH_NOTE = '      note: "A computation over a list, re-established by re-running it."'
NO_NOTE = ""
BLANK_NOTE = '      note: "   "'
EMPTY_NOTE = "      note:"


class TestANoteIsRequired(FixtureRepo):
    def _check(self, note: str) -> bool:
        self.write_node("A.v1", CONCLUSION.replace("{note}", note))
        return ieantn.check_graph()

    def test_a_justification_with_a_note_is_accepted(self) -> None:
        self.assertTrue(self._check(WITH_NOTE))

    def test_a_missing_note_is_refused(self) -> None:
        """The #326 shape: every other field present, valid YAML."""
        self.assertFalse(self._check(NO_NOTE))

    def test_a_whitespace_note_is_refused(self) -> None:
        """Otherwise the gate is satisfied by a space, which is worse than no gate."""
        self.assertFalse(self._check(BLANK_NOTE))

    def test_a_null_note_is_refused(self) -> None:
        """`note:` with nothing after it parses as None, not as an empty string."""
        self.assertFalse(self._check(EMPTY_NOTE))

    def test_the_message_says_what_a_note_is_for(self) -> None:
        """A refusal a contributor cannot act on is a worse failure than the omission."""
        import contextlib  # noqa: PLC0415
        import io  # noqa: PLC0415

        self.write_node("A.v1", CONCLUSION.replace("{note}", NO_NOTE))
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            ieantn.check_graph()
        output = printed.getvalue()
        self.assertIn("needs a `note`", output)
        self.assertIn("not designated", output, "the case where it matters most")


class TestTheGateDoesNotDoubleUp(FixtureRepo):
    """`lean-noncompliant` already had its own, more demanding note requirement."""

    NONCOMPLIANT = """
- id: main
  declaration: {node}.main
  challenge: {node}.challenge_main
  imports: []
  imports_status: none
  issue: 7
  justifications:
    - id: port
      kind: lean-noncompliant
  designated: port
"""

    def test_a_noncompliant_justification_is_told_the_specific_thing_once(self) -> None:
        import contextlib  # noqa: PLC0415
        import io  # noqa: PLC0415

        (self.root / "Solutions" / "A.v1").mkdir(parents=True, exist_ok=True)
        (self.root / "Solutions" / "A.v1" / "Solution.lean").write_text("-- p\n", encoding="utf-8")
        self.write_node("A.v1", self.NONCOMPLIANT)
        printed = io.StringIO()
        with contextlib.redirect_stdout(printed):
            self.assertFalse(ieantn.check_graph())
        output = printed.getvalue()
        self.assertIn("what stands between this proof and a receipt", output)
        self.assertNotIn("needs a `note`", output,
                         "the generic message must not repeat the specific one")


class TestTheRepositoryItselfSatisfiesIt(unittest.TestCase):
    """The invariant this gate records was already true of every node; keep it that way."""

    def test_every_justification_on_main_has_a_note(self) -> None:
        missing = []
        for path in sorted((ROOT / "IEANTN" / "Nodes").rglob("formalization.yaml")):
            data = yaml.safe_load(path.read_text(encoding="utf-8")) or {}
            for conclusion in data.get("conclusions") or []:
                for justification in conclusion.get("justifications") or []:
                    if not str(justification.get("note") or "").strip():
                        missing.append(f"{path.parent.name}:{conclusion.get('id')}"
                                       f":{justification.get('id')}")
        self.assertEqual(missing, [])

    def test_the_scaffolding_emits_one(self) -> None:
        """`new-node` must produce something `check` accepts, or the first step fails."""
        source = (ROOT / "scripts" / "ieantn.py").read_text(encoding="utf-8")
        start = source.index("      - id: unjustified")
        block = source[start:start + 200]
        self.assertIn("note:", block)
        self.assertIn("TODO", block, "a placeholder, but a present one")


if __name__ == "__main__":
    unittest.main()
