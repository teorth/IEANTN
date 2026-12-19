# Reciprocal-zero sum through height 1000

This independent contribution proves summability and the strict bound

```
sum_{0 < Im(rho) <= 1000} multiplicity(rho) / Im(rho) < 2.03.
```

The sum is over actual zeros of zeta, with the existing `zetaZeroesSum` convention.
Its only imported propositions are the already officially verified
`ZetaZeroLocations.v1.located_0_1000` and `unique_0_1000`. Thus the mathematical proof
closure has no unproved premise; this new node itself awaits official Comparator
verification. It is distinct from the height-20000 bounds in `LowZeroes.v1` and
`PlattZeroSum.v1`, which this contribution does not prove.

## Proof

For each of the existing 649 integer ordinate centers m, set

```
lower(m)       = (m - 10000) / 10^21              -- natural-number division
upperWeight(m) = 10^11 / lower(m) + 1.
```

The verified radius is 10^-20 and centers are scaled by 10^24. Thus an actual
ordinate in that interval is at least `lower(m)/1000`, and its reciprocal is at
most `upperWeight(m)/10^8`. Lean checks positivity of every lower denominator and
that the integer weight sum is below 203000000. Its computed value is 202867173;
that exact value is explanatory, while the proof checks the sufficient inequality.
There is no new zero-location data or certificate family.

Every actual positive zero through height 1000 maps to an entry by the location
statement. Uniqueness makes this map injective. This proves finiteness and
summability and bounds the actual sum by the sum over the 649 indices. The location
statement also proves simplicity, so the actual multiplicity weight equals one.
No separate zero-count or inverse-square estimate is needed by this proof.

`HeadArithmetic.lean` contains the single `decide +kernel` check and the finite-sum
identity. `HeadBound.lean` transfers the bounds to actual zeros. `Solution.lean`
exports the exact generated challenge type. All arithmetic is Lean-kernel checked;
no `native_decide`, added axiom, Challenge import or other solution import is used.

## Local checks and use

```
LEAN_NUM_THREADS=1 lake build
python3 audit.py
```

The complete three-module solution builds in 10.67 seconds, peak 3.67 GiB with the
existing pinned core/Mathlib cache. The standalone integer check takes 2.49 seconds.
The exported theorem passes exact `pp.all` type comparison and the recursive axiom
audit, using only `propext`, `Classical.choice`, and `Quot.sound`. Core compilation,
fingerprints and repository checks are recorded separately in the local evidence.
These checks are not Comparator, Landlock, NanoDa or an official receipt.

A separate locally compiled consumer, retained under `../../.cache/rs-zero-head/`,
uses this conclusion to improve the actual quartic-smoothing finite-head bound
from `11.1*sqrt(x)` to `4.11*sqrt(x)` for x > 0. It reuses the existing analytic
cache and is not included in this focused submission. Propagating that improvement
through the psi estimate and the remaining middle range is subsequent work.

The current steering cycle's two PR slots were used by #353 and #354. This
contribution may be prepared locally but has no new PR or official verification.
