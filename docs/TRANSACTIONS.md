# Canonical node transaction contract

**Status:** implementation candidate. No new mathematical authority is conferred
by a successful transaction. The canonical write surface is node files,
receipts, core umbrellas and the retired root fingerprint file. Generated
documentation is a derived view, not part of this write-ahead log.

## Protocol

1. Obtain the worktree-local OS guard. It is not a distributed lock and its
   inode must not be deleted. A separate versioned marker records an unfinished
   lifecycle command.
2. Persist PREPARED and then APPLYING before applying file intents. Each
   intent contains a path and exact before/after states (content, hash, mode,
   directory or absence). Store the intent before changing the target.
3. Replace regular files atomically, on the same filesystem, and synchronize
   the file and directories where supported. Nested canonical writers share
   the outer journal. False or exceptions abort the outer operation.
4. Persist COMMITTED after successful application. Only then remove the
   journal and marker. An ordinary failure or an interrupted APPLYING edit
   uses reverse replay; checkpoint each inverse before proceeding.
5. On recovery, a path already equal to its before state is a no-op. A path
   matching neither state is a conflict: stop and retain the log. Resolve
   conflicts explicitly and retry. A nonempty newly created directory is not
   recursively removed.

## Scope and remainder

- Serialization is cooperative, local to the same worktree, and currently
  exclusive for readers and writers. The standalone verify command does not
  hold a guard while monitoring a remote workflow.
- Fingerprinting and progress writes are conservatively serialized across their
  computations; optimistic validation of the full Lean input closure is not
  implemented. Long builds can therefore block another command.
- External editors and Git are not locked. The before/after comparison is not
  an OS compare-and-swap; concurrent nonparticipants can race the check.
  Equal byte states cannot identify who wrote them. No adversarial filesystem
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
