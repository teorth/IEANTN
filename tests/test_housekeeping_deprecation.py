"""Deleting a deprecated node must not strand a consumer's evidence."""
import contextlib
import io

from test_ieantn import FixtureRepo, LITERATURE, REFUTED, bridged, bridged_from, ieantn, importing


class TestHousekeepingDeprecation(FixtureRepo):
    def setUp(self):
        super().setUp()
        self.write_node("A.v2", LITERATURE)
        self.write_node("A.v3", LITERATURE)
        bridge = self.root / "IEANTN" / "Bridges" / "a.lean"
        bridge.parent.mkdir(parents=True)
        bridge.write_text("import IEANTN.Nodes.A.v2.Conclusions\n")
        self.bridge = bridge

    def queue(self):
        self.assertTrue(ieantn.deprecate("A.v2", "A.v3"))
        self.assertTrue(ieantn.check_graph())
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertTrue(ieantn.housekeeping())
        return out.getvalue()

    def test_bridge_consumer_migrates_before_deletion(self):
        self.write_node("A.v1", bridged("A.v2.main"))
        queue = self.queue()
        self.assertIn("migrate  A.v1.main  off deprecated A.v2 -> A.v3", queue)
        self.assertNotIn("delete   A.v2", queue)

    def test_spare_bridge_and_import_queue_each_consumer_once(self):
        self.write_node("B.v1", LITERATURE)
        spare = bridged_from(["B.v1.main", "A.v2.main"]).split("  justifications:\n")[1]
        spare = spare.replace("  designated: bridge", "  designated: paper")
        self.write_node("C.v1", LITERATURE.split("  designated:")[0] + spare)
        self.write_node("D.v1", importing("A.v2"))
        queue = self.queue()
        for user in ("C.v1.main", "D.v1.main"):
            self.assertEqual(queue.count(f"migrate  {user}  off deprecated A.v2 -> A.v3"), 1)
        self.assertNotIn("delete   A.v2", queue)

    def test_correction_and_successor_are_references_not_imports(self):
        self.bridge.unlink()
        self.write_node("A.v1", LITERATURE)
        self.assertTrue(ieantn.deprecate("A.v1", "A.v2"))
        self.write_node("B.v1", REFUTED + "    corrected: A.v2.main\n")
        queue = self.queue()
        self.assertIn("migrate  A.v1  off deprecated A.v2 -> A.v3", queue)
        self.assertIn("migrate  B.v1.main  off deprecated A.v2 -> A.v3", queue)
        self.assertNotIn("delete   A.v2", queue)
        self.assertNotIn("reroute", queue)

    def test_unlisted_bridge_still_compiles_in_the_core(self):
        queue = self.queue()
        self.assertNotIn("delete   A.v2", queue)
        self.assertIn("IEANTN/Bridges/a.lean", queue)

    def test_no_live_external_references_allows_deletion(self):
        self.bridge.unlink()
        self.write_node("B.v1", importing("A.v2"))
        self.assertTrue(ieantn.deactivate(["B.v1"], "No longer needed."))
        self.assertIn("delete   A.v2", self.queue())
