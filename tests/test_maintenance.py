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


if __name__ == "__main__":
    unittest.main()
