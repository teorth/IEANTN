"""A reported lifecycle failure must not leave a half-published graph."""
import os
import pathlib
import shutil
import subprocess
import sys
from unittest import mock

from test_ieantn import FixtureRepo, LITERATURE, ieantn


class LifecycleRollbackTests(FixtureRepo):
    def files(self):
        return {str(p.relative_to(self.root)): p.read_bytes()
                for p in self.root.rglob("*") if p.is_file()
                and ".ieantn-transactions" not in p.relative_to(self.root).parts}

    def test_new_version_rolls_back_a_failed_generation(self):
        self.write_node("A.v1", LITERATURE)
        before = self.files()
        def failed(*args, **kwargs):
            ieantn._node_write(self.root / "IEANTN/Nodes.lean", "partial umbrella")
            return False
        with mock.patch.object(ieantn, "gen_challenges", side_effect=failed):
            self.assertFalse(ieantn.new_version("A"))
        self.assertEqual(self.files(), before)

    def test_new_version_rolls_back_an_exception_during_generation(self):
        self.write_node("A.v1", LITERATURE)
        before = self.files()
        with mock.patch.object(ieantn, "gen_challenges", side_effect=OSError("disk failure")):
            with self.assertRaisesRegex(OSError, "disk failure"):
                ieantn.new_version("A")
        self.assertEqual(self.files(), before)

    def test_batch_deactivation_rolls_back_the_first_edit_when_second_fails(self):
        self.write_node("A.v1", LITERATURE)
        self.write_node("B.v1", LITERATURE)
        before = self.files()
        original = ieantn.edit_yaml
        def edit(path):
            if path.parent.parent.name == "B":
                raise OSError("second file unavailable")
            return original(path)
        with mock.patch.object(ieantn, "edit_yaml", side_effect=edit):
            with self.assertRaisesRegex(OSError, "second file"):
                ieantn.deactivate(["A.v1", "B.v1"], "test retirement")
        self.assertEqual(self.files(), before)

    def test_existing_edit_lock_refuses_to_touch_files(self):
        self.write_node("A.v1", LITERATURE)
        (self.root / ".ieantn-edit.lock").write_text("another process", encoding="utf-8")
        before = self.files()
        self.assertFalse(ieantn.new_version("A"))
        self.assertEqual(self.files(), before)

    def test_abandoned_edit_lock_is_not_staged_by_add_all(self):
        source_root = pathlib.Path(ieantn.__file__).resolve().parent.parent
        shutil.copyfile(source_root / ".gitignore", self.root / ".gitignore")
        (self.root / ".ieantn-edit.lock").write_text("abandoned lock", encoding="utf-8")
        runtime = self.root / ".ieantn-transactions"
        runtime.mkdir()
        (runtime / "journal.json").write_text("abandoned journal", encoding="utf-8")
        empty = self.root / "empty-excludes"
        empty.write_text("", encoding="utf-8")
        git = ["git", "-c", f"core.excludesFile={empty}", "-C", str(self.root)]
        subprocess.run(git + ["init", "--quiet", "--template="], check=True,
                       capture_output=True, text=True)
        subprocess.run(git + ["add", "--all"], check=True, capture_output=True, text=True)
        tracked = subprocess.run(git + ["ls-files"], check=True,
                                 capture_output=True, text=True).stdout.splitlines()
        self.assertIn(".gitignore", tracked)
        self.assertNotIn(".ieantn-edit.lock", tracked)
        self.assertNotIn(".ieantn-transactions/journal.json", tracked)

    def test_none_returning_edit_keeps_its_output(self):
        self.write_node("A.v1", LITERATURE)
        output = self.root / "IEANTN/Nodes/A/v1/retained.txt"

        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(output, "successful edit")

        self.assertIsNone(edit())
        self.assertEqual(output.read_text(encoding="utf-8"), "successful edit")
        self.assertFalse((self.root / ".ieantn-edit.lock").exists())

    def test_successful_lifecycle_commands_release_the_lock(self):
        self.write_node("A.v1", LITERATURE)
        scripts = self.root / "scripts"
        scripts.mkdir()
        script = scripts / "ieantn.py"
        shutil.copyfile(ieantn.__file__, script)
        for arguments in (["new-version", "A"],
                          ["deactivate", "A.v2", "--reason", "fixture retirement"]):
            with self.subTest(arguments=arguments):
                result = subprocess.run([sys.executable, "-I", "-B", str(script), *arguments],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertFalse((self.root / ".ieantn-edit.lock").exists())
        metadata = self.root / "IEANTN/Nodes/A/v2/formalization.yaml"
        self.assertEqual(ieantn.yaml.safe_load(metadata.read_text(encoding="utf-8"))
                         ["node"]["status"], "inactive")


    def test_direct_writers_respect_existing_lock(self):
        self.write_node("A.v1", LITERATURE)
        (self.root / ".ieantn-edit.lock").write_text("legacy lock", encoding="utf-8")
        before = self.files()
        self.assertFalse(ieantn.gen_challenges(False))
        self.assertFalse(ieantn.fingerprint(False))
        self.assertFalse(ieantn.progress("A.v1", True))
        self.assertEqual(self.files(), before)

    def test_unrelated_editor_file_survives_rollback(self):
        directory = self.write_node("A.v1", LITERATURE)
        original = directory / "Conclusions.lean"
        before = original.read_bytes()
        outside_write = directory / "editor-backup"
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(original, "transaction output")
            outside_write.write_text("keep me", encoding="utf-8")
            return False
        self.assertFalse(edit())
        self.assertEqual(original.read_bytes(), before)
        self.assertEqual(outside_write.read_text(encoding="utf-8"), "keep me")

    def test_conflicting_editor_write_is_not_overwritten(self):
        directory = self.write_node("A.v1", LITERATURE)
        path = directory / "Conclusions.lean"
        before = path.read_bytes()
        @ieantn.checked_node_edit
        def edit():
            ieantn._node_write(path, "transaction output")
            path.write_text("external edit", encoding="utf-8")
            raise OSError("primary failure")
        with self.assertRaises(BaseExceptionGroup) as raised:
            edit()
        self.assertEqual(len(raised.exception.exceptions), 2)
        self.assertEqual(path.read_text(encoding="utf-8"), "external edit")
        self.assertTrue(ieantn._journal_path().is_file())
        self.assertFalse(ieantn.recover_node_edit())
        # Explicit operator resolution: return the path to its pre-edit state.
        path.write_bytes(before)
        self.assertTrue(ieantn.recover_node_edit())
        self.assertTrue(ieantn.recover_node_edit())

    def test_recovery_after_process_exit(self):
        directory = self.write_node("A.v1", LITERATURE)
        path = directory / "Conclusions.lean"
        before = path.read_bytes()
        code = """
import importlib.util, os, pathlib, sys
spec = importlib.util.spec_from_file_location("ieantn", sys.argv[1])
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module._set_root(pathlib.Path(sys.argv[2]))
@module.checked_node_edit
def edit():
    module._node_write(pathlib.Path(sys.argv[3]), "interrupted output")
    os._exit(73)
edit()
"""
        child = subprocess.run([sys.executable, "-B", "-c", code,
                                str(pathlib.Path(ieantn.__file__).resolve()),
                                str(self.root), str(path)], capture_output=True)
        self.assertEqual(child.returncode, 73, child.stderr)
        self.assertEqual(path.read_text(encoding="utf-8"), "interrupted output")
        self.assertFalse(ieantn.new_version("A"))
        self.assertTrue(ieantn.recover_node_edit())
        self.assertEqual(path.read_bytes(), before)
        self.assertTrue(ieantn.recover_node_edit())
        self.assertTrue(ieantn.new_version("A"))

    def test_commuting_independent_deprecations(self):
        for node in ("A.v1", "A.v2", "B.v1", "B.v2"):
            self.write_node(node, LITERATURE)
        self.assertTrue(ieantn.deprecate("A.v1", "A.v2"))
        self.assertTrue(ieantn.deprecate("B.v1", "B.v2"))
        first = self.files()
        self.write_node("A.v1", LITERATURE)
        self.write_node("B.v1", LITERATURE)
        self.assertTrue(ieantn.deprecate("B.v1", "B.v2"))
        self.assertTrue(ieantn.deprecate("A.v1", "A.v2"))
        self.assertEqual(self.files(), first)
