# Local readiness — 2026-12-28

This is an unpublished, stacked preparation over RH PR #580 at
`e893b705eea8545f85cdc12c2904b49c8f99b029`. It is not ready to claim verification.
The RH contribution and its proof package are unchanged.

| Gate | Status | Evidence or next action |
|---|---|---|
| Original conclusion represented | PASS (source) | Direct alias of the existing Lemma 13 predicate at `seriesConstant`; kernel definitional-equality probe prepared. |
| Mathematical inputs explicit | PASS | Generated challenge has exactly RH, the reciprocal limit and the signed partial-summation identity, in that order. |
| Existing verified results reused | PASS | Mertens-limit and partial-summation receipts from run `47544823649`; no copied implementation of either proof. |
| Parent artifacts preserved and checked | PASS | 84 Schoenfeld source/object pairs and the reused analytic source/object pairs checked against saved audits. |
| Proof sources and dependency pins | PASS (source) | Vendored forward closure, immutable origin revisions, source hashes, original licenses and the core's exact nine git pins. |
| Lake configuration and manifest resolution | PASS | `CONFIGURATION_CHECK.json`: actual Lake resolution preserved all nine pins; only configuration objects were compiled. |
| Source inventory/import separation | PASS | `check_sources.py`: 91 solution modules; no compact RH or challenge import in the solution closure. |
| Repository structure and metadata | PASS | Generator consistency, pin, closure, graph and Palomar metadata checks. The graph warns that this unpublished node has no tracking issue. |
| New solution compilation | BLOCKED | Full-workload memory admission; no new Lean compilation launched. |
| Exact elaborated challenge type | PENDING | Compare `ChallengeType.lean` and `SolutionType.lean` on an admitted runner. |
| Full transitive axiom audit | PENDING | Run `Audit.lean`; historical parent audits are not a check of the new assembly. |
| Statement fingerprints | PENDING | Run the repository fingerprint generator after the core build; no fingerprint fabricated or copied from a different predicate. |
| Clean reproduction | PENDING | Rebuild the pinned source on a suitably provisioned runner. |
| Comparator verification | PENDING | No dispatch or receipt. |
| Publication | BLOCKED | Final node structure, checks and dependency list require review before this separate PR is published. |

At the admission check, `MemAvailable` was 8,790,620 KiB (8.38 GiB). A historical
related analytic assembly reduced available memory by 955,272 KiB (0.91 GiB).
Allowing 1 GiB startup headroom above the mandatory 8 GiB runtime floor requires
9,437,184 KiB (9 GiB). The compiler was not started, so no new runtime, peak RSS,
type comparison or axiom result is claimed. Disk had about 61.5 GiB free.

The historical profile is evidence for a conservative admission decision, not
a proven upper bound for this new closure. The local full runner retains the
6608 MiB process-group RSS cap, 256 MiB swap-out limit, 1,000,000 microsecond
cumulative full-memory-pressure limit and 120-second per-check timeout. The
small-control exception was not applied to that full-verification admission. The prior steering guards remain
unchanged; a separate version records the explicit safe steering handoff.

A subsequent, isolated **configuration-only** check used the authorized small
control envelope, supported by the earlier 823 MiB manifest-resolution profile.
Lake resolved the committed solution manifest successfully and preserved all
nine shared package revisions and the core manifest exactly. Its generated
solution manifest changed formatting only. It took 3.05 seconds, peaked at
839 MiB process-group RSS, and reached a minimum MemAvailable of 7.57 GiB, with
zero swap-in/out pages and 288,361 microseconds of full memory pressure. The
1 GiB runtime minimum, 2.5 GiB RSS limit and pressure/swap protections were enforced.
Only two Lake configuration objects were produced; no mathematical solution,
core statement, fingerprint, axiom audit or Comparator workload was run. This
result does not justify reducing any full-verification safeguard.

The next action is a guarded compilation and full audit on an isolated runner
with adequate available RAM, followed by generated fingerprints and final
structure/dependency review. This preparation does not complete the original
RS1962 three-theorem objective or establish unconditional Lemma 13.
