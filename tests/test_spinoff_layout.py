"""Regression coverage for the assembled Palomar module layout."""
import contextlib
import io
import json
import unittest
import unittest.mock
from test_ieantn import LITERATURE, FixtureRepo, bridged, ieantn, importing


def add_sibling_library(solution):
    (solution / "lakefile.toml").write_text(
        '[[lean_lib]]\nname = "Tools"\nsrcDir = "../Tools.v1"\n'
        'roots = ["Estimate", "Bounds.Log"]\n'
        '[[lean_lib]]\nname = "Solution"\nroots = ["Solution"]\n')
    sibling = solution.parent / "Tools.v1"
    (sibling / "Bounds").mkdir(parents=True)
    (sibling / "Estimate.lean").write_text("import Bounds.Log\n")
    (sibling / "Bounds" / "Log.lean").write_text("import Mathlib\n")
    (sibling / "Bounds" / "Unused.lean").write_text("import NeverCopy\n")
    (sibling / "Solution.lean").write_text("import NeverCopy\n")


class TestSpinoffLayout(FixtureRepo):
    def emit(self, global_name=False, nested=False, sibling=False):
        self.write_node("A.v1", LITERATURE)
        nodes = ieantn.load_nodes()
        nodes["A.v1"]["conclusions"][0]["justifications"][0]["kind"] = "lean-comparator"
        solution = self.root / "Solutions" / "A.v1"
        solution.mkdir(parents=True)
        helper = "Helpers.Inner" if nested else "Helper"
        (solution / "Solution.lean").write_text(f"import {helper}\ntheorem A.v1.challenge_main : A.v1.main := trivial\n")
        helper_file = solution.joinpath(*helper.split(".")).with_suffix(".lean")
        helper_file.parent.mkdir(parents=True, exist_ok=True)
        if sibling:
            add_sibling_library(solution)
            helper_file.write_text("import Estimate\n")
        else:
            helper_file.write_text("import IEANTN.Nodes.A.v1.Conclusions\n")
        source = self.root / "IEANTN" / "Nodes" / "A" / "v1" / "Conclusions.lean"
        name = "A.v1.main" if global_name else "main"
        source.write_text(f"import Mathlib\ndef {name} : Prop := True\n")
        decl = dict(module="IEANTN.Nodes.A.v1.Conclusions", name="A.v1.main",
                    startLine=2, startCol=0, endLine=2, endCol=len(f"def {name} : Prop := True"),
                    nameStartLine=2, nameStartCol=4, nameEndLine=2, nameEndCol=4 + len(name))
        result = ieantn.subprocess.CompletedProcess([], 0, json.dumps({"declarations": [decl]}), "")
        # The layout is what is under test, not the receipt: these fixtures designate
        # `lean-comparator` without a receipt file, which `spinoff` otherwise refuses.
        with unittest.mock.patch.object(ieantn, "load_nodes", return_value=nodes), \
             unittest.mock.patch.object(ieantn, "receipt_state", return_value=None), \
             unittest.mock.patch.object(ieantn.subprocess, "run", return_value=result):
            self.assertTrue(ieantn.spinoff("A.v1.main", "export", False))
        return self.root / "export"

    def test_one_level_export_preserves_nested_helpers(self):
        target = self.emit(nested=True)
        self.assertEqual(ieantn.imports_of(target / "Solution.lean"),
                         ["Helpers.Inner", "NodeSolution"])
        self.assertTrue((target / "Helpers" / "Inner.lean").is_file())
        self.assertEqual(ieantn.imports_of(target / "NodeSolution.lean"), ["Helpers.Inner"])

    def test_one_level_export_includes_only_explicit_sibling_roots(self):
        target = self.emit(sibling=True)
        self.assertEqual(ieantn.imports_of(target / "Solution.lean"),
                         ["Bounds.Log", "Estimate", "Helper", "NodeSolution"])
        self.assertEqual(ieantn.imports_of(target / "NodeSolution.lean"), ["Helper"])
        self.assertEqual(ieantn.imports_of(target / "Estimate.lean"), ["Bounds.Log"])
        self.assertTrue((target / "Bounds" / "Log.lean").is_file())
        self.assertFalse((target / "Bounds" / "Unused.lean").exists())

    def test_invalid_sibling_roots_are_refused_before_copying(self):
        directory = self.root / "Solutions" / "A.v1"
        directory.mkdir(parents=True)
        (directory / "Solution.lean").write_text("import Estimate\n")
        add_sibling_library(directory)
        (directory / "Estimate.lean").write_text("import Local\n")
        sibling = directory.parent / "Tools.v1"
        (sibling / "Link.lean").symlink_to(directory / "Estimate.lean")
        target = self.root / "export"
        for src, roots, error in [
            ("../../Tools.v1", ["Estimate"], "immediate sibling"),
            ("../Tools.v1", [], "explicit helper roots"),
            ("../Tools.v1", ["../Escape"], "invalid sibling helper"),
            ("../Tools.v1", ["Missing"], "missing or unsafe"),
            ("../Tools.v1", ["Solution"], "invalid sibling helper"),
            ("../Tools.v1", ["Estimate"], "conflicts"),
            ("../Tools.v1", ["Bounds.Log", "Bounds.Log"], "conflicts"),
            ("../Tools.v1", ["Link"], "missing or unsafe"),
        ]:
            with self.subTest(src=src, roots=roots):
                (directory / "lakefile.toml").write_text(
                    f'[[lean_lib]]\nname = "Tools"\nsrcDir = "{src}"\nroots = {json.dumps(roots)}\n')
                with self.assertRaisesRegex(SystemExit, error):
                    ieantn.vendor_solution("A.v1", target)
                self.assertFalse(target.exists())

    def test_composed_vendor_preserves_nested_paths_and_rewrites_exact_modules(self):
        directory = self.root / "Solutions" / "A.v1"
        sources = {
            "Solution.lean": "import Helpers.Types\nimport Solution.Extra\nimport Helpers.Solution\n",
            "Helpers/Types.lean": "import Solution.Extra\n",
            "Solution/Extra.lean": "import Mathlib\n",
            "Helpers/Solution.lean": "import Helpers.Types\n",
            ".lake/packages/dependency/Poison.lean": "import NeverCopy\n",
            "lakefile.lean": "import Lake\n",
        }
        for name, text in sources.items():
            path = directory / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        target = self.root / "export"
        ieantn.vendor_solution("A.v1", target)
        copied = target / "vendored" / "A" / "v1"
        self.assertEqual(ieantn.imports_of(copied / "NodeSolution.lean"),
                         ["vendored.A.v1.Helpers.Types", "vendored.A.v1.Solution.Extra",
                          "vendored.A.v1.Helpers.Solution"])
        self.assertEqual(ieantn.imports_of(copied / "Helpers" / "Types.lean"),
                         ["vendored.A.v1.Solution.Extra"])
        self.assertEqual(ieantn.imports_of(copied / "Helpers" / "Solution.lean"),
                         ["vendored.A.v1.Helpers.Types"])
        self.assertEqual(sorted(p.relative_to(copied).as_posix() for p in copied.rglob("*.lean")),
                         ["Helpers/Solution.lean", "Helpers/Types.lean", "NodeSolution.lean",
                          "Solution/Extra.lean"])

    def test_composed_vendor_matches_quoted_nested_imports_to_source_files(self):
        directory = self.root / "Solutions" / "A.v1"
        helper = directory / "Helpers" / "Inner.lean"
        helper.parent.mkdir(parents=True)
        helper.write_text("def helper : Nat := 7\n", encoding="utf-8")
        (directory / "Solution.lean").write_text(
            'import Helpers.«Inner»\nexample : helper = 7 := rfl\n', encoding="utf-8")
        target = self.root / "export"
        ieantn.vendor_solution("A.v1", target)
        copied = target / "vendored" / "A" / "v1"
        self.assertEqual((copied / "NodeSolution.lean").read_text(encoding="utf-8"),
                         "import vendored.A.v1.Helpers.Inner\nexample : helper = 7 := rfl\n")
        self.assertEqual((copied / "Helpers" / "Inner.lean").read_text(encoding="utf-8"),
                         "def helper : Nat := 7\n")

    def test_node_solution_collision_is_refused_without_overwriting_a_helper(self):
        directory = self.root / "Solutions" / "A.v1"
        directory.mkdir(parents=True)
        (directory / "Solution.lean").write_text("import NodeSolution\n")
        (directory / "NodeSolution.lean").write_text("def helper := 1\n")
        target = self.root / "export"
        with self.assertRaisesRegex(SystemExit, "NodeSolution"):
            ieantn.vendor_solution("A.v1", target)
        self.assertFalse((target / "vendored" / "A" / "v1" / "NodeSolution.lean").exists())

    def test_nested_output_is_not_copied_back_into_itself(self):
        directory = self.root / "Solutions" / "A.v1"
        directory.mkdir(parents=True)
        (directory / "Solution.lean").write_text("theorem result : True := trivial\n")
        target = directory / "export"
        target.mkdir()
        (target / "Challenge.lean").write_text("def not_a_source := True\n")
        ieantn.vendor_solution("A.v1", target)
        copied = target / "vendored" / "A" / "v1"
        self.assertEqual([p.relative_to(copied).as_posix() for p in copied.rglob("*.lean")],
                         ["NodeSolution.lean"])

    def test_wrapper_imports_vendored_proof_without_importing_itself(self):
        target = self.emit()
        imports = ieantn.imports_of(target / "Solution.lean")
        self.assertEqual(imports, ["Helper", "NodeSolution"])
        self.assertIn("theorem A.v1.challenge_main", (target / "NodeSolution.lean").read_text())
        self.assertIn("namespace A.v1\n", (target / "Challenge.lean").read_text())
        self.assertIn("end A.v1\n", (target / "Challenge.lean").read_text())

    def test_fully_qualified_definition_does_not_emit_unmatched_end(self):
        target = self.emit(global_name=True)
        challenge = (target / "Challenge.lean").read_text()
        self.assertNotIn("\nend ", challenge)
        self.assertIn("def A.v1.main : Prop := True", challenge)

    def test_line_comment_offsets_do_not_corrupt_vendored_imports(self):
        directory = self.root / "Solutions" / "A.v1"
        directory.mkdir(parents=True)
        source = "-- import Helper is only mentioned here.\nimport Helper -- keep λ\n"
        (directory / "Solution.lean").write_text(source, encoding="utf-8")
        (directory / "Helper.lean").write_text("import Mathlib.Data.Nat.Basic\n", encoding="utf-8")
        target = self.root / "export"
        ieantn.vendor_solution("A.v1", target)
        copied = target / "vendored" / "A" / "v1" / "NodeSolution.lean"
        self.assertEqual(copied.read_text(encoding="utf-8"),
                         "-- import Helper is only mentioned here.\n"
                         "import vendored.A.v1.Helper -- keep λ\n")
        self.assertEqual(ieantn.imports_of(copied), ["vendored.A.v1.Helper"])



def _decl() -> dict:
    line = "def main : Prop := True"
    return dict(
        module="IEANTN.Nodes.A.v1.Conclusions", name="A.v1.main",
        startLine=5, startCol=0, endLine=5, endCol=len(line),
        nameStartLine=5, nameStartCol=4, nameEndLine=5, nameEndCol=8,
    )


class TestComposition(FixtureRepo):
    """A spin-off whose hypotheses are not direct imports has to compose the path."""

    def spin(self, key: str = "A.v1.main") -> tuple[bool, str]:
        result = ieantn.subprocess.CompletedProcess([], 0, json.dumps({"declarations": [_decl()]}), "")
        output = io.StringIO()
        with unittest.mock.patch.object(ieantn, "receipt_state", return_value=None), \
             unittest.mock.patch.object(ieantn.subprocess, "run", return_value=result), \
             contextlib.redirect_stdout(output):
            ok = ieantn.spinoff(key, "export", False)
        return ok, output.getvalue()

    def put_solution(self, node_id: str, text: str, helper: str | None = None) -> None:
        directory = self.root / "Solutions" / node_id
        directory.mkdir(parents=True)
        (directory / "Solution.lean").write_text(text, encoding="utf-8")
        if helper is not None:
            (directory / "Helper.lean").write_text(helper, encoding="utf-8")

    def test_two_verified_steps_compose_and_vendor_under_their_nodes(self) -> None:
        self.write_node("Leaf.v1", LITERATURE)
        self.write_node("B.v1", importing("Leaf.v1").replace("kind: none-yet", "kind: lean-comparator"))
        self.write_node("A.v1", importing("B.v1").replace("kind: none-yet", "kind: lean-comparator"))
        self.put_solution("A.v1", "import Helper\ntheorem A.v1.challenge_main : A.v1.main := trivial\n",
                          "import IEANTN\n")
        self.put_solution("B.v1", "theorem B.v1.challenge_main : B.v1.main := trivial\n")
        ok, text = self.spin()
        self.assertTrue(ok, text)
        solution = (self.root / "export" / "Solution.lean").read_text(encoding="utf-8")
        self.assertIn("(A.v1.challenge_main (B.v1.challenge_main leaf_v1_main))", solution)
        self.assertIn("import vendored.A.v1.NodeSolution", solution)
        self.assertIn("import vendored.B.v1.NodeSolution", solution)
        vendored = (self.root / "export" / "vendored" / "A" / "v1" / "NodeSolution.lean").read_text(encoding="utf-8")
        self.assertIn("import vendored.A.v1.Helper", vendored)
        self.assertNotIn("\nimport Helper\n", vendored)
        challenge = (self.root / "export" / "Challenge.lean").read_text(encoding="utf-8")
        self.assertIn("leaf_v1_main : Leaf.v1.main", challenge)
        self.assertNotIn("b_v1_main", challenge)

    def test_composed_export_keeps_each_nodes_nested_helpers_separate(self) -> None:
        self.write_node("Leaf.v1", LITERATURE)
        for node, dependency in [("B.v1", "Leaf.v1"), ("A.v1", "B.v1")]:
            self.write_node(node, importing(dependency).replace("kind: none-yet", "kind: lean-comparator"))
            self.put_solution(node, f"import Shared.Proof\ntheorem {node}.challenge_main := True.intro\n")
            helper = self.root / "Solutions" / node / "Shared" / "Proof.lean"
            helper.parent.mkdir()
            helper.write_text(f"def {node}.marker := True\n")
        ok, text = self.spin()
        self.assertTrue(ok, text)
        for node in ["A.v1", "B.v1"]:
            copied = (self.root / "export" / "vendored").joinpath(*node.split("."))
            self.assertEqual(ieantn.imports_of(copied / "NodeSolution.lean"),
                             [f"vendored.{node}.Shared.Proof"])
            self.assertEqual((copied / "Shared" / "Proof.lean").read_text(),
                             f"def {node}.marker := True\n")
        self.assertIn("- Leaf.v1.main", text)
        self.assertFalse((self.root / "export" / "lakefile.toml").exists())

    def test_composed_export_rewrites_imports_between_sibling_roots(self) -> None:
        self.write_node("Leaf.v1", LITERATURE)
        for node, dependency in [("B.v1", "Leaf.v1"), ("A.v1", "B.v1")]:
            self.write_node(node, importing(dependency).replace("kind: none-yet", "kind: lean-comparator"))
            self.put_solution(node, f"import Estimate\ntheorem {node}.challenge_main := True.intro\n")
        add_sibling_library(self.root / "Solutions" / "A.v1")
        (self.root / "Solutions" / "B.v1" / "Estimate.lean").write_text("import Mathlib\n")
        ok, text = self.spin()
        self.assertTrue(ok, text)
        copied = self.root / "export" / "vendored" / "A" / "v1"
        self.assertEqual(ieantn.imports_of(copied / "NodeSolution.lean"), ["vendored.A.v1.Estimate"])
        self.assertEqual(ieantn.imports_of(copied / "Estimate.lean"), ["vendored.A.v1.Bounds.Log"])
        self.assertEqual(ieantn.imports_of(copied / "Bounds" / "Log.lean"), ["Mathlib"])

    def test_a_citation_in_the_middle_is_refused(self) -> None:
        self.write_node("Other.v1", LITERATURE)
        self.write_node("Mid.v1", importing("Other.v1"))
        self.write_node("A.v1", importing("Mid.v1").replace("kind: none-yet", "kind: lean-comparator"))
        self.put_solution("A.v1", "theorem A.v1.challenge_main : A.v1.main := trivial\n")
        ok, text = self.spin()
        self.assertFalse(ok)
        self.assertIn("Mid.v1.main", text)
        self.assertIn("gap in the proof", text)
        self.assertFalse((self.root / "export").exists())

    def test_a_bridge_is_applied_by_the_theorem_that_states_the_conclusion(self) -> None:
        self.write_node("B.v1", LITERATURE.replace("kind: literature", "kind: lean-comparator"))
        body = bridged("B.v1.main").replace(
            "bridge: IEANTN/Bridges/a.lean",
            "bridge: IEANTN/Bridges/A/FromB.lean",
        )
        self.write_node("A.v1", body)
        bridge = self.root / "IEANTN" / "Bridges" / "A" / "FromB.lean"
        bridge.parent.mkdir(parents=True)
        bridge.write_text(
            "namespace Demo\ntheorem from_b (h : B.v1.main) : A.v1.main := trivial\nend Demo\n",
            encoding="utf-8",
        )
        self.put_solution("B.v1", "theorem B.v1.challenge_main : B.v1.main := trivial\n")
        ok, text = self.spin()
        self.assertTrue(ok, text)
        solution = (self.root / "export" / "Solution.lean").read_text(encoding="utf-8")
        self.assertIn("(Demo.from_b B.v1.challenge_main)", solution)
        self.assertIn("import IEANTN.Bridges.A.FromB", solution)
        self.assertIn("import vendored.B.v1.NodeSolution", solution)

    def test_a_bridge_with_no_matching_theorem_is_refused(self) -> None:
        self.write_node("B.v1", LITERATURE.replace("kind: literature", "kind: lean-comparator"))
        body = bridged("B.v1.main").replace(
            "bridge: IEANTN/Bridges/a.lean",
            "bridge: IEANTN/Bridges/A/FromB.lean",
        )
        self.write_node("A.v1", body)
        bridge = self.root / "IEANTN" / "Bridges" / "A" / "FromB.lean"
        bridge.parent.mkdir(parents=True)
        bridge.write_text("theorem unrelated : True := trivial\n", encoding="utf-8")
        self.put_solution("B.v1", "theorem B.v1.challenge_main : B.v1.main := trivial\n")
        ok, text = self.spin()
        self.assertFalse(ok)
        self.assertIn("Refusing to guess", text)


class TestBridgeTheorems(unittest.TestCase):
    def test_a_namespaced_theorem_is_prefixed_and_a_side_condition_is_not(self) -> None:
        text = (
            "namespace Demo\n"
            "theorem side (h : B.v1.main) (n : Nat) : A.v1.main := trivial\n"
            "theorem from_b (h : B.v1.main) :\n  A.v1.main := trivial\n"
            "end Demo\n"
        )
        found = ieantn.bridge_theorems(text, "A.v1.main", {"B.v1.main"})
        self.assertEqual(found, [("Demo.from_b", ["B.v1.main"])])
