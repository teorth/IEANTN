# RS1962 Lemma 13, conditional on RH

This solution proves the complete original Lemma 13 inequality at the existing
Meissel–Mertens `seriesConstant`. It preserves the inclusive prime sum, domain
`x ≥ 10^8`, strict inequality, logarithmic correction and negative
`1.02 / ((x - 1) * log x)` term. RH is an explicit challenge hypothesis.

The three node inputs are:

1. `Alpoge2026RH.v1.riemann_hypothesis` (the draft node in PR #580).
2. `RosserSchoenfeld1962MertensLimit.v1.reciprocal_limit`.
3. `RosserSchoenfeld1962PartialSummation.v1.equation_4_20_from_mertens_limit`.

The last two have Comparator receipts from run `47544823649`. Their proof
implementations are not copied or imported here. The RH node's scope and
verification status remain separate from this conditional implication.

The proof follows `strictBound_of_RH` → `original_lemma13_of_psi`: RH gives
Schoenfeld's strict psi bound with threshold `73.2` and constant `1 / (8 * pi)`,
and the analytic helpers give the original Lemma 13 bound. This does not claim
that Rosser and Schoenfeld's original proof needed RH.

The separate project contains 91 proof modules: the required forward Schoenfeld
closure and analytic helpers. There is no compact RH proof, `Main`, `New.Main`,
challenge import, Theorem 5 finite-range assembly, or Theorem 20 calculation in
the solution's transitive imports. The existing small Schoenfeld certificate
is retained unchanged; no new numerical certificate is introduced.

The contribution commit fixes the vendored proof sources. `PROVENANCE.json`
records immutable origin revisions, source hashes and compatibility changes;
`check_sources.py` verifies them and all nine shared package pins. Three adapter
headers use ordinary imports to match IEANTN's statement modules. Their
mathematical declaration bodies are unchanged by that repair. Licenses and
attribution are retained in `LICENSE`, `NOTICE`, `ATTRIBUTION.md` and `upstream/`.

## Local verification

**The reduced conditional proof passed local verification on 2026-12-28.**
All 98 required local/core modules were compiled serially under Lean
`v4.34.0-rc2` and Mathlib `71a80585ee495fc24472fd0eaffc89d94e4fd8d6`.
The generated challenge and solution have identical fully printed elaborated
types. `Audit.lean` checked all 91 proof modules and 1,154 theorem constants,
including the root's transitive axioms and the conclusion's definitional equality.
Only `propext`, `Classical.choice` and `Quot.sound` occur.

The targeted fingerprint uses the unchanged canonical definitions from
`Tools/Hash.lean`. It also reproduces the three recorded input fingerprints.
The local import inspection loaded 6,335 modules, including the 91 proof modules;
source/object inventory evidence is retained with the local verification handoff.
See `LOCAL_VALIDATION.json`, `LOCAL_READINESS.md` and `evidence/`.

This run used matching pinned Mathlib/dependency caches. It is not a complete
clean dependency rebuild or an all-repository core/fingerprint run. Core CI,
independent Comparator replay, maintainer review and publication remain separate.
No receipt or independent IEANTN verification is claimed.

## Reproduction

Use the committed toolchain and manifests; do not update dependency pins.
A matching Mathlib cache is allowed. Cross-version objects and personal cache
paths are not required. The usual repository commands on a provisioned runner are:

```sh
lake exe cache get
lake build
python3 scripts/ieantn.py gen-challenges --check
python3 scripts/ieantn.py check-pins
python3 scripts/ieantn.py check-closure
python3 scripts/ieantn.py fingerprint --check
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

These commands do not themselves enforce process-group or system memory limits.
The local run used individual direct Lean invocations, one at a time, with a
versioned resource guard: 7 GiB available at startup, a 1 GiB runtime reserve,
a 5 GiB process-group RSS cap, 256 MiB system swap-out per check, a 1-second
cumulative full-memory-pressure limit per check and a 120-second timeout per
check. Lean used `-j1 -M4800 --tstack=400000` and the committed Lean options.

Compilation/type/axiom checks peaked at 3.78 GiB RSS; closure inspection peaked
at 4.07 GiB. Minimum observed available RAM was 7.02 GiB. The recorded serial
checks took about 9.3 minutes including the preserved initial header failure.
System-wide swap-out accumulated to about 2.58 GiB across the checks (maximum
137.8 MiB in one check); this is not a measurement of this process's swap use.
The resource report records swap-in, pressure and every exit status as well.
An isolated runner is preferable for independent reproduction. These measurements
do not relax safeguards for the full RH proof or Comparator verification.
