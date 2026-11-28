# Canonical node transaction contract

**Status:** implementation candidate. No new mathematical authority is conferred
by a successful transaction. The canonical write surface is node files,
receipts, core umbrellas and the retired root fingerprint file. Generated
documentation is a derived view, not part of this write-ahead log.

## Protocol

1. Obtain the worktree-local OS guard. It is not a distributed lock and its
   inode must not be deleted. A separate versioned marker records an unfinished
   lifecycle command.
2. Persist PREPARED, publish the marker by atomic replacement, then persist
   APPLYING before applying file intents. Each intent contains a path and
   exact before/after states (content, hash, mode, directory or absence).
   Store the intent before changing the target. The last durable after-state
   must still match before another write to that path or final commit.
3. Replace regular files atomically, on the same filesystem, and synchronize
   the file and directories where supported. Nested canonical writers share
   the outer journal. False or exceptions abort the outer operation.
4. Persist COMMITTED after successful application and postimage validation.
   Remove the marker and synchronize its parent before deleting the journal.
   An ordinary failure or an interrupted APPLYING edit uses reverse replay;
   checkpoint each inverse before proceeding. A journal without a marker can
   be replayed or cleaned up; a marker without a journal is ambiguous and
   requires operator inspection. Never report that case as recovered.
5. On recovery, a path already equal to its before state is a no-op. A path
   matching neither state is a conflict: stop and retain the log. Resolve
   conflicts explicitly and retry. A nonempty newly created directory is not
   recursively removed.

## Scope and remainder

- Serialization is cooperative, local to the same worktree, and currently
  exclusive for readers and writers. The standalone verify command does not
  hold a guard while monitoring a remote workflow.
- Fingerprinting and progress writes use an optimistic, worktree-wide epoch.
  Capture a clean epoch under the guard, release it during the expensive
  computation, and reacquire it before publishing. Any participating writer
  advances the epoch before touching sources, including an edit that later
  aborts. A busy or changed epoch discards the result; there is no automatic
  retry. Read-only CLI checks still hold the guard. This is intentionally
  conservative: even unrelated participating edits invalidate the probe.
  A separate SHA-256 content stamp captures the local IEANTN tree, IEANTN.lean,
  Tools, root Lean toolchain and Lake configuration/manifest, and for progress
  the selected solution tree. Each traversed file and directory contributes
  its modification time and, off Windows, its inode change time. Directory
  timestamps detect a transient child create/delete even when the final child
  list and all surviving file contents are identical. On POSIX, restoring
  bytes and mtime with `utime` does not reset inode ctime. Symlinks and
  special files in this scope are refused. The `.lake` subtree, `.git` and
  `__pycache__` remain excluded. Creating the `.lake` directory itself
  changes its parent solution-directory timestamps and conservatively rejects
  that first cold-cache probe; once `.lake` exists, changes below it are
  excluded and do not invalidate subsequent probes. This is not the transitive
  Lean dependency closure: installed packages, other local path dependencies,
  cache concurrency, a change and revert within one coarse timestamp tick,
  a reset system clock, ABA on Windows with mtime restored, and edits racing
  the final comparison remain outside the guarantee. A build which updates
  or merely rewrites a covered file or directory, or a `touch`, requires a
  retry. Nothing may create scratch files in a covered directory during a
  probe, so the axiom probe of `progress` is written to a temporary directory
  outside the solution; an editor's swap or backup file there forces a retry.
  Do not delete the runtime directory during a probe.
- External editors and Git are not locked. The before/after comparison is not
  an OS compare-and-swap; concurrent nonparticipants can race the check.
  Equal byte states cannot identify who wrote them. File ownership, ACLs,
  extended attributes and timestamps are not journaled. No adversarial filesystem
  or concurrent symlink replacement guarantee is claimed.
- The journal is durable only to the extent supported by the filesystem and OS.
  Windows directory fsync is unavailable through this implementation; Windows
  behavior and power-loss durability require separate verification. Cross-device
  replacement fails closed. Temporary files left by a kill remain in the
  ignored runtime directory.
- Direct Python reads, independently launched tooling, and manual file edits
  are outside the CLI isolation contract. Git remains the publication boundary.
- The journal is recovery metadata, not an evidence receipt. It cannot certify
  Lean statements or grant a designation that the existing verification and
  review policy would not permit.

## Untested scenarios

The following are not validated. They are known limits of this change, not
gaps hidden by the evidence below.

- **Windows.** No part of the protocol has run on Windows: not the `msvcrt`
  lock path, not `os.replace` over an open file, not recovery. Windows has
  no directory fsync through this implementation, and `st_ctime` there is
  creation time, so ABA with mtime restored is not caught on Windows.
- **Physical power loss.** Durability rests on fsync ordering and has been
  checked only by process kills and by a model that replays traced syscalls
  into the crash states POSIX or ordered-metadata filesystems allow. No
  machine or VM has been powered off mid-transaction, and device write caches
  or filesystems that do not honour fsync are not covered.

## Validation gates

Run the existing Python suite and the lifecycle tests. For fault injection,
 compare exact pre-edit bytes, presence and file modes; include failure before
and after each journal transition, subprocess termination, concurrent guard
acquisition, reverse replay retries, a conflicting external edit, and
independent edits in both orders. A lost unrelated edit, silent partial
 success, or evidence designation without its receipt is a release blocker.
A passing Python suite is not a Lean/Comparator run.

## Reproduction status

A Linux container exercised a manually extracted copy of the exact initial WAL
block (matched by length and FNV-1a checksum) in 11 standalone unittest cases,
including six subprocess-exit locations, interrupted reverse replay, real
cross-process lock exclusion, nested aborts, conflicts, mode preservation,
symlink rejection and corrupted contents. All 11 passed. This is a bounded
local smoke/fault-injection result, not an execution of the full repository
suite, an independent implementation, a Windows check, or a power-loss test.
The subsequent integration tests in this repository still require execution.

### Follow-up audit (baseline cb9bed7)

A manually reconstructed Linux WAL block matched the baseline source by
length (16156 characters) and FNV-1a checksum (5834d93c). The matched baseline
failed six of nine focused checks: torn marker publication, missing journal,
two cleanup interruption outcomes, and two intervening external writes.
The repaired block (17195 characters, d9c18f9a) passed all 21 standalone
core checks, including the previous 12 and the nine focused checks. No full
repository suite, Lean, Pyright, Comparator, or Windows execution is implied.
The checksum here detects transcription differences; it is not an attestation.
The tests and implementation share authorship. Process exit is not a power
loss. Postimage comparisons are not atomic compare-and-swap against editors.

### Offline integration slice and source-stamp follow-up

At f08e017 the extracted WAL passed 21/21 core checks again. A normalized
33-function integration slice of the repository, checked against the connector
source by length and FNV-1a, passed 12/12 fixture tests. It used real YAML
round-trips and file operations, and mocked Lean fingerprints, proof probes,
provenance inputs and the Problems accumulator. Seven actual process exits
exercised the two-receipt publication from PREPARED to COMMITTED. No real
verification was performed. The negative control confirmed that an epoch
alone did not catch a manual source change.

Five matched source-stamp checks then ran on the same fixtures: the old
implementation failed three persistent-edit rejection tests (core source,
solution source, toolchain pin). Both controls passed on the old version:
excluded cache changes and an explicit manual change-and-revert schedule.
The repaired normalized integration slice passed all 16 tests, including the
remaining ABA counterexample to any stronger guarantee. The modified WAL
block and normalized publication slice match the local execution by length
and FNV-1a (20078/4fb63f6a and 11159/f5736b2c, respectively). These are
transcription checks, not independent evidence. The full repository test
suite and static typing are still unexecuted; no Actions run was dispatched.

The combined final local run of 21 core and 16 integration cases passed 37/37
(Python 3.13.5, PyYAML 6.0.3, ruamel.yaml 0.18.17, Linux). The independent
witness remains outstanding. The audit manifest passed structural validation
with zero errors and two warnings about correlated evidence/no independent
witness. These are not full-checkout test results.

### Full-checkout local run (baseline 59e9387)

A full checkout of 59e9387 and of `main` (e25e4f8) ran side by side on Linux
(Python 3.13.18, PyYAML 6.0.3, ruamel.yaml 0.19.1, Lean v4.34.0-rc2). Neither
hosted CI nor Comparator was used.

- `python3 -m unittest discover -s tests`: 614 tests OK on the branch, 580 OK
  on `main`. Without `requirements-dev.txt` installed, both fail the same
  ruamel-dependent tests, and the branch adds failures of its own; no failure is
  unique to the branch once dependencies are present. The two new modules
  passed five consecutive reruns.
- `pyright@1.1.413` (CI's pin): 0 errors, 0 warnings on both.
- `ieantn.py check`: ok. `lake build`: 3952 jobs, success.
- Real `ieantn.py fingerprint` (actual `lake exe ieantn_hash`, no mocks):
  rewrote 0 of 94 node fingerprint files, so the branch introduces no
  fingerprint drift.
- Adversarial probe: one node fingerprint was overwritten with a stale value,
  then a `lake` shim appended a comment to that node's `Conclusions.lean`
  during `ieantn_hash`. The run exited 1 with "local probe inputs changed;
  result discarded" and left the stale file byte-identical. After the source was
  restored, a clean run rewrote exactly that file (1 of 94) and the tree matched
  HEAD. `recover-node-edit` then reported no pending edit.

The shim edit is persistent, so it is the case the content stamp covers; ABA,
Windows, power loss and `progress` against a real solution remain untested here.

### Adversarial and crash-state follow-up (baseline 93ea664)

Same Linux container; no hosted CI.

- **ABA, real Lean.** A `lake` shim changed `599 < x` to `598 < x` in the
  leaf `Buthe2016.v1` conclusion, let the real `ieantn_hash` run, then
  restored the bytes. Before this change the run exited 0 and published a
  fingerprint for the transient statement; only a later `fingerprint --check`
  caught it. With file times in the stamp the same run is refused, a clean
  run still rewrites 0 of 94 files, and two new unit tests (bytes restored;
  bytes and mtime restored) fail before the change and pass after it.
- **`progress` on a real solution.** `ZetaZeroLocations.v11` (no receipt)
  built, typechecked and recorded `remaining_holes: 0` on both conclusions.
  A persistent edit and a change-and-revert of its `Solution.lean` during the
  solution build were both refused, with `formalization.yaml` left untouched.
  The YAML writer reflows list indentation in this file; a plain round-trip
  with the unchanged `edit_yaml` settings does the same on `main`.
- **Comparator, locally** (`scripts/verify-comparator.sh`, Landlock ABI 7, the
  pinned tooling). `RosserSchoenfeld1962.v5` was accepted by the nanoda and
  Lean kernels; the same solution with `sorry` and with a custom axiom was
  rejected (`Illegal axiom detected`). No receipt was written or recorded.
- **Crash states (a model, not a power cut).** One `deprecate` and one
  `new_version` transaction were traced with `strace` and replayed into crash
  images under two models: POSIX worst case (any operation not forced by an
  fsync of the file, or of the parent directory for directory entries, may
  independently survive) and ext4-like ordered metadata. Recovery ran on
  each: 214 POSIX and 145 ordered images, every one recovered to exactly the
  before or after tree, none refused, none other. A negative control with the
  fsyncs removed from `_atomic_bytes` produced 105 images that recovery
  reported complete while the tree was neither state, so the harness can see
  the failure it is looking for. Physical power loss, device write caches,
  and filesystems that do not honour fsync are not covered.
- **Windows.** Not tested: no Windows machine was available.


### Directory-entry ABA follow-up (baseline 789d3b1)

A further local reproduction showed that the file-level stamp missed a
transient Lean source create/delete in a covered directory: the final child
list and surviving file contents were identical. The probe now includes
directory mtime and, off Windows, ctime. Five focused Linux tests pass:
core-tree create/delete, solution-tree create/delete, restored directory mtime
caught by ctime, excluded warm-cache mutations, and first-time `.lake`
creation followed by a stable warm-cache retry. The first cold-cache probe is
conservatively discarded because creating `.lake` changes the solution
directory; the next run is stable. The baseline miss and repaired detection
were also exercised in an isolated harness. The 10-case focused harness passed
25 consecutive runs (250 test executions) on Linux overlayfs; the 10 tests also pass on Linux tmpfs. The full
repository suite, Pyright, Lean and Windows have not been rerun in this
environment after this final change; no hosted CI was used.

A further POSIX regression explicitly restores the directory's original mtime
after the transient create/delete. The probe still rejects publication because
the directory ctime changes and cannot be reset with `utime`. This control is
skipped on Windows, where `st_ctime` is creation time rather than inode
change time.

### Progress probe self-invalidation (baseline 874c6a6)

With directory times stamped, a real `progress --write` on
`ZetaZeroLocations.v11` (warm cache) was refused on every run: the axiom
probe created and deleted `_ieantn_axioms_*.lean` inside the solution, which
is precisely a directory-entry ABA. The mocked progress tests replace
`solution_holes`, so they could not see it. The probe file now lives in a
temporary directory outside the solution; `lake env lean` resolves the import
through LEAN_PATH. A new test fails before this change and passes after it,
checking that the solution's listing and mtime are unchanged while the probe
runs. Two fakes that matched the probe by its bare file name now match its
basename, with their assertions unchanged.

After the change: 621 tests OK, `pyright@1.1.413` 0 errors, `lake build`
ok; a clean `fingerprint` rewrites 0 of 94 files; two consecutive warm
`progress --write` runs publish `remaining_holes: 0` on both conclusions; a
`lake` shim that creates and deletes `Auxiliary.lean` during the hash step
(node directory) or the solution build is refused, with nothing written. No
hosted CI was used.
