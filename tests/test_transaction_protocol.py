"""Fault-injection tests for the node transaction protocol.

The oracle is the pre-edit filesystem, not the transaction's own journal.
Subprocesses really exit without Python cleanup. These tests do not attest
to power-loss durability or the safety of non-cooperating writers.
"""
import json
import os
import pathlib
import stat
import subprocess
import sys
from unittest import mock

from test_ieantn import FixtureRepo, LITERATURE, ieantn


CHILD = """
import importlib.util, pathlib, os, sys
spec = importlib.util.spec_from_file_location("ieantn", sys.argv[1])
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
m._set_root(pathlib.Path(sys.argv[2]))
p = pathlib.Path(sys.argv[3])
point = sys.argv[4]
"""


class TransactionProtocolTests(FixtureRepo):
    def setUp(self):
        super().setUp()
        self.node = self.write_node("A.v1", LITERATURE)
        self.path = self.node / "Conclusions.lean"
        self.original = self.path.read_bytes()

    def child(self, code, point=""):
        return subprocess.run(
            [sys.executable, "-B", "-c", CHILD + code,
             str(pathlib.Path(ieantn.__file__).resolve()), str(self.root),
             str(self.path), point], capture_output=True, text=True, timeout=30)

    def crash(self, point):
        return self.child("""
original_save = m.NodeEdit.save
count = 0
def save(self):
    global count
    original_save(self)
    count += 1
    if point == str(count):
        os._exit(73)
m.NodeEdit.save = save
@m.checked_node_edit
def edit():
    m._node_write(p, "intermediate")
    m._node_write(p, "new")
    if point == "applied":
        os._exit(73)
    return True
edit()
""", point)

    def test_exit_at_each_persisted_state(self):
        # PREPARED, APPLYING, first intent, second intent, COMMITTED,
        # and both target writes before the COMMITTED record.
        for point in ("1", "2", "3", "4", "5", "applied"):
            with self.subTest(point=point):
                self.path.write_bytes(self.original)
                child = self.crash(point)
                self.assertEqual(child.returncode, 73, child.stderr)
                self.assertTrue(ieantn._pending_edit())
                self.assertTrue(ieantn.recover_node_edit())
                self.assertTrue(ieantn.recover_node_edit())
                expected = b"new" if point == "5" else self.original
                self.assertEqual(self.path.read_bytes(), expected)
                self.assertFalse(ieantn._pending_edit())

    def test_exit_during_reverse_replay(self):
        self.assertEqual(self.crash("applied").returncode, 73)
        child = self.child("""
original_apply = m._apply_state
def apply(path, state):
    original_apply(path, state)
    os._exit(74)
m._apply_state = apply
m.recover_node_edit()
""")
        self.assertEqual(child.returncode, 74, child.stderr)
        self.assertEqual(self.path.read_bytes(), b"intermediate")
        self.assertTrue(ieantn.recover_node_edit())
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertFalse(ieantn._pending_edit())

    def test_live_guard_excludes_reader_writer_and_recovery(self):
        with ieantn._node_guard():
            for arguments in ("export", "new-version A", "recover-node-edit"):
                with self.subTest(arguments=arguments):
                    child = self.child("""
sys.argv = ["ieantn.py"] + point.split()
sys.exit(m.main())
""", arguments)
                    self.assertEqual(child.returncode, 1, child.stderr)
                    self.assertEqual(child.stdout, "")
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertFalse(ieantn._pending_edit())

    def test_nested_false_is_rollback_only(self):
        @ieantn.checked_node_edit
        def inner():
            ieantn._node_write(self.path, "new")
            return False
        @ieantn.checked_node_edit
        def outer():
            inner()
            return True
        self.assertFalse(outer())
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertFalse(ieantn._pending_edit())

    def test_restore_bytes_and_mode(self):
        if sys.platform == "win32":
            self.skipTest("POSIX permission bits")
        self.path.chmod(0o640)
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(self.path, "new")
            return False
        self.assertFalse(edit())
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(stat.S_IMODE(self.path.stat().st_mode), 0o640)

    def test_symlink_is_not_followed(self):
        outside = self.root / "outside"
        outside.write_text("outside", encoding="utf-8")
        link = self.node / "link"
        try:
            link.symlink_to(outside)
        except (OSError, NotImplementedError):
            self.skipTest("symlink creation unavailable")
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(self.path, "new")
            ieantn._node_write(link, "must not follow")
        with self.assertRaises(ValueError):
            edit()
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertEqual(outside.read_bytes(), b"outside")

    def test_nonempty_new_directory_is_not_recursively_deleted(self):
        new = self.node / "newdir"
        external = new / "editor-file"
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_mkdir(new)
            external.write_text("keep", encoding="utf-8")
            return False
        with self.assertRaises(BaseExceptionGroup):
            edit()
        self.assertEqual(external.read_bytes(), b"keep")
        self.assertFalse(ieantn.recover_node_edit())
        external.unlink()
        self.assertTrue(ieantn.recover_node_edit())
        self.assertFalse(new.exists())

    def test_corrupted_journal_does_not_restore_data(self):
        self.assertEqual(self.crash("applied").returncode, 73)
        journal = ieantn._journal_path()
        document = json.loads(journal.read_text(encoding="utf-8"))
        document["entries"][0]["before"]["data"] = "YQ=="
        journal.write_text(json.dumps(document), encoding="utf-8")
        self.assertFalse(ieantn.recover_node_edit())
        self.assertEqual(self.path.read_bytes(), b"new")
        self.assertTrue(journal.exists())

    def test_nonobject_journal_is_refused(self):
        self.assertEqual(self.crash("applied").returncode, 73)
        ieantn._journal_path().write_text("[]", encoding="utf-8")
        self.assertFalse(ieantn.recover_node_edit())
        self.assertEqual(self.path.read_bytes(), b"new")

    def test_receipt_and_designation_rollback_together(self):
        self.write_comparator_config("A.v1")
        metadata = self.node / "formalization.yaml"
        before = metadata.read_bytes()
        with mock.patch.object(ieantn, "compute_fingerprints",
                               return_value={"A.v1.main": "aa"}):
            with mock.patch.object(ieantn, "designate_verification",
                                   side_effect=OSError("designation failure")):
                with self.assertRaisesRegex(OSError, "designation failure"):
                    ieantn.record_receipt("A.v1", "Solutions/A.v1", "http://run", "now")
        self.assertEqual(metadata.read_bytes(), before)
        self.assertFalse((self.root / "receipts").exists())
        self.assertFalse(ieantn._pending_edit())

    def test_legacy_marker_requires_operator(self):
        ieantn._edit_marker().write_text("legacy", encoding="utf-8")
        self.assertFalse(ieantn.recover_node_edit())
        self.assertTrue(ieantn._edit_marker().exists())


    def test_nested_exception_caught_by_outer_still_aborts(self):
        @ieantn.checked_node_edit
        def inner():
            ieantn._node_write(self.path, "new")
            raise OSError("nested failure")
        @ieantn.checked_node_edit
        def outer():
            try:
                inner()
            except OSError:
                pass
            return True
        self.assertFalse(outer())
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_optimistic_fingerprint_rejects_even_a_rolled_back_edit(self):
        @ieantn.checked_node_edit
        def intervening():
            ieantn._node_write(self.path, "transient")
            return False
        def compute():
            self.assertFalse(intervening())
            return {"A.v1.main": "aa"}
        with mock.patch.object(ieantn, "compute_fingerprints", side_effect=compute):
            self.assertFalse(ieantn.fingerprint(False))
        self.assertEqual(self.path.read_bytes(), self.original)
        self.assertFalse((self.node / "fingerprints.json").exists())
        self.assertFalse(ieantn._pending_edit())

    def test_optimistic_fingerprint_publishes_without_intervening_writer(self):
        with mock.patch.object(ieantn, "compute_fingerprints",
                               return_value={"A.v1.main": "aa"}):
            self.assertTrue(ieantn.fingerprint(False))
        self.assertEqual(json.loads((self.node / "fingerprints.json").read_text(
            encoding="utf-8")), {"A.v1.main": "aa"})

    def test_optimistic_progress_rejects_an_intervening_edit(self):
        self.write_node("A.v2", LITERATURE)
        def probe(_node):
            self.assertTrue(ieantn.deprecate("A.v1", "A.v2"))
            return True, ["Solution.lean:5"], {"A.v1.challenge_main": False}
        with mock.patch.object(ieantn, "solution_holes", side_effect=probe):
            self.assertFalse(ieantn.progress("A.v1", True))
        data = ieantn.load_nodes()["A.v1"]
        self.assertEqual(data["node"]["status"], "deprecated")
        self.assertNotIn("progress", ieantn.conclusions_of(data)[0])

    def test_optimistic_progress_publishes_on_unchanged_epoch(self):
        with mock.patch.object(ieantn, "solution_holes",
                               return_value=(True, ["Solution.lean:5"], {"A.v1.challenge_main": False})):
            self.assertTrue(ieantn.progress("A.v1", True))
        conclusion = ieantn.conclusions_of(ieantn.load_nodes()["A.v1"])[0]
        self.assertEqual(conclusion["progress"]["remaining_holes"], 1)

    def test_epoch_rejects_second_commit_after_first(self):
        epoch = ieantn._capture_edit_epoch()
        self.assertIsNotNone(epoch)
        def write():
            ieantn._node_write(self.path, "first")
            return True
        self.assertTrue(ieantn.checked_node_edit(write, expected_epoch=epoch)())
        def stale():
            ieantn._node_write(self.path, "stale")
            return True
        self.assertFalse(ieantn.checked_node_edit(stale, expected_epoch=epoch)())
        self.assertEqual(self.path.read_bytes(), b"first")


    def test_marker_publication_crash_is_recoverable(self):
        child = self.child("""
original_open = pathlib.Path.open
original_replace = os.replace
def open_path(path, *args, **kwargs):
    handle = original_open(path, *args, **kwargs)
    if path == m._edit_marker() and args and args[0] == "x":
        os._exit(79)
    return handle
def replace(src, dst, *args, **kwargs):
    original_replace(src, dst, *args, **kwargs)
    if dst == m._edit_marker():
        os._exit(79)
pathlib.Path.open = open_path
os.replace = replace
@m.checked_node_edit
def edit():
    m._node_write(p, "new")
    return True
edit()
""")
        self.assertEqual(child.returncode, 79, child.stderr)
        self.assertTrue(ieantn.recover_node_edit())
        self.assertEqual(self.path.read_bytes(), self.original)

    def test_missing_journal_must_not_be_reported_as_recovered(self):
        self.assertEqual(self.crash("applied").returncode, 73)
        ieantn._journal_path().unlink()
        self.assertFalse(ieantn.recover_node_edit())
        self.assertTrue(ieantn._edit_marker().exists())
        self.assertEqual(self.path.read_bytes(), b"new")

    def test_cleanup_interruption_preserves_durable_outcome(self):
        for result in ("True", "False"):
            with self.subTest(result=result):
                self.path.write_bytes(self.original)
                child = self.child("""
original_unlink = pathlib.Path.unlink
def unlink(path, *args, **kwargs):
    original_unlink(path, *args, **kwargs)
    if path == m._edit_marker():
        os._exit(80)
pathlib.Path.unlink = unlink
@m.checked_node_edit
def edit():
    m._node_write(p, "new")
    return point == "True"
edit()
""", result)
                self.assertEqual(child.returncode, 80, child.stderr)
                self.assertFalse(ieantn._edit_marker().exists())
                self.assertTrue(ieantn._journal_path().exists())
                self.assertTrue(ieantn.recover_node_edit())
                self.assertTrue(ieantn.recover_node_edit())
                self.assertEqual(self.path.read_bytes(),
                                 b"new" if result == "True" else self.original)

    def test_external_change_before_commit_is_not_success(self):
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(self.path, "new")
            self.path.write_text("external", encoding="utf-8")
            return True
        with self.assertRaises(BaseExceptionGroup):
            edit()
        self.assertEqual(self.path.read_bytes(), b"external")
        self.assertTrue(ieantn._pending_edit())

    def test_second_write_cannot_overwrite_external_change(self):
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(self.path, "new")
            self.path.write_text("external", encoding="utf-8")
            ieantn._node_write(self.path, "second")
            return True
        with self.assertRaises(BaseExceptionGroup):
            edit()
        self.assertEqual(self.path.read_bytes(), b"external")
        self.assertTrue(ieantn._pending_edit())
