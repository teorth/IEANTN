# RS1962 Lemma 13, conditional on RH

This separate solution is prepared to prove the implication described by the node's generated
challenge. Its conclusion is the existing original Lemma 13 predicate at
`seriesConstant`; RH is a challenge hypothesis, not part of that conclusion.

The three node inputs are:

1. `Alpoge2026RH.v1.riemann_hypothesis` (the draft RH node in PR #580).
2. `RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit`.
3. `RosserSchoenfeld1962PartialSummation.v1.equation_4_20_from_mertens_limit`.

The latter two have existing receipts from verifier run `47544823649`. Their
proof implementations are not copied or imported here. Their statement modules
and the generated challenge make the dependencies explicit. The input RH node's
scope and verification status remain separate from checking this implication.

The proof follows `strictBound_of_RH` → `original_lemma13_of_psi`. The full
Schoenfeld bound has threshold `73.2` and constant `1 / (8 * pi)`. The analytic
helpers give the original strict Lemma 13 inequality for every real `x ≥ 10^8`,
including its logarithmic correction and negative `1.02` term. The proof needs
neither Theorem 20 nor the finite-range assembly for Theorem 5.

`SchoenfeldRH/` and `PrimeNumberTheoremAnd/` contain only the required forward
closure. `SchoenfeldForward.lean` and four analytic helper modules retain the
audited proofs unchanged. `ThetaTailSolution` and `SchoenfeldConsequences` expose
the two verified node inputs and remove unrelated declarations. No `CompactRH`,
`Main`, `New.Main`, compact RH package, or challenge module is in the solution's
transitive source imports. `ChallengeType.lean` is a separate verification probe;
it is never imported by the solution.

The proof sources are vendored so the contribution commit fixes them together
with their compatibility edits. The separate manifest pins exactly the core's
nine git packages. There is no unpublished external package to resolve.
`PROVENANCE.json`, `ATTRIBUTION.md`, `NOTICE`, and `upstream/` identify the immutable
source revisions, licenses, source hashes and historical local audits.

## Verification status

The parent Schoenfeld proof and RS1962 analytic development passed local kernel
and axiom checks before extraction. Their saved source/object digests have been
rechecked. This is evidence about those inputs, not a completed check of this
new assembly. Compilation of the new solution, exact elaborated challenge-type
comparison, new transitive axiom audit, statement fingerprints and official
Comparator verification are outstanding. See `LOCAL_READINESS.md`.

Lake configuration and manifest resolution have now passed in an isolated local
checkout with exact source pins. `CONFIGURATION_CHECK.json` records the bounded
run: 3.05 seconds, 839 MiB peak process-group RSS, no swap activity, and no change
to any package revision. Only Lake configuration files were compiled. The
manifest committed here uses Lake's generated formatting; its data is unchanged.

## Reproduce on a suitably provisioned runner

Use the committed `lean-toolchain` and `lake-manifest.json`; do not run an update
that changes pins. A matching Mathlib object cache is allowed. Cross-version
objects and machine-local dependency paths are not required or permitted.

From the repository root, first run the ordinary core build and generator checks:

```sh
lake exe cache get
lake build
python3 scripts/ieantn.py gen-challenges --check
python3 scripts/ieantn.py check-pins
python3 scripts/ieantn.py check-closure
python3 scripts/ieantn.py fingerprint
```

Then, from this solution directory:

```sh
python3 check_sources.py
lake exe cache get
lake build Solution
lake env lean ChallengeType.lean > challenge-type.log
lake env lean SolutionType.lean > solution-type.log
diff -u challenge-type.log solution-type.log
lake env lean Audit.lean > axiom-audit.log
```

`Audit.lean` requires all 91 local solution modules to be present, recursively
checks every theorem in them, checks the root's transitive axioms, and checks
the conclusion's definitional equality. It permits only `propext`,
`Classical.choice`, and `Quot.sound`. A successful local run is not a Comparator
receipt. Official dispatch requires the separate upstream review/approval path.

Use an isolated runner with resource monitoring and one Lean compilation at a
time; the commands above do not themselves enforce process concurrency or RAM
limits. Historical input checks reached about 3.8 GiB RSS; the new combined
solution and a clean build have not been measured. A 32 GiB runner is a
conservative planning choice, not a measured minimum or guarantee. Preserve the
local full-workload safeguards (8 GiB MemAvailable floor, 6608 MiB process-group
RSS cap, swap-out and memory-pressure termination). Do not apply the small-control
exception to the full solution, axiom audit, large imports or Comparator replay.
