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
  the selected solution tree. The check rejects a persistent content or
  path change in these roots before publication. Symlinks and special files
  in this scope are refused. .lake, .git and __pycache__ are excluded.
  This is not the transitive Lean dependency closure: installed packages,
  other local path dependencies, cache concurrency, external changes between
  comparisons (including change-and-revert/ABA), and edits racing the final
  comparison remain outside the guarantee. A build which legitimately updates
  a covered manifest can require a retry. Do not delete the runtime directory
  during a probe.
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
