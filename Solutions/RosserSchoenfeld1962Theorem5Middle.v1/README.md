# Theorem 5 on the finite middle interval

This project proves `B < .2617` and both original strict Rosser-Schoenfeld (1962)
Theorem 5 inequalities for every real `681 <= x <= 10^5`. The constant is exactly
the existing `seriesConstant`, already identified with the prime-reciprocal limit.
The prime sum includes primes equal to x, and both interval endpoints are included.

The only external mathematical inputs are the officially Comparator-verified
`MertensConstant.v1.correction_summable` and `.series_constant_gt` (with the
`RosserSchoenfeld1962` prefix). The first conclusion proves the required upper
constant bound; the second imports it and the official lower bound `B > .2612`.
There is no unproved mathematical premise in the dependency closure. This new
node is locally compiled and audited; official Comparator verification is pending.

## Mathematical argument

Nonpositivity of the omitted prime corrections gives
`B <= gamma + log(product_{p<=680}(1-1/p)) + sum_{p<=680}(1/p)`.
The existing table through 680, existing Euler-constant upper bound and certified
logarithms give the sharper comparison `B < .2617`. No new table is used for this step.

For the finite interval, Lean proves that a Boolean divisor check through `sqrt(n)`
is equivalent to `Nat.Prime n`. A list accumulator computes the integer sum
`F(n) = sum_{p<=n} floor(10^10/p)` and is proved equal to the corresponding Finset sum.
The real reciprocal sum S satisfies

```
F(n)/10^10 <= S(n) <= (F(n)+n+1)/10^10.
```

The integers from 1 through 100000 are partitioned into 222 disjoint blocks, each
of length at most 1000. Each block total is proved with `decide +kernel` and
assembled into prefix totals by a proved recurrence. Explicit equalities for the
indices prevent kernel conversion from repeatedly evaluating whole prefixes.
There is no `native_decide`, extra axiom or imported numerical literature input.

On each of 123 closed real intervals `[a,b]`, the solution checks

```
log(log(b)) + .2617 - 1/(2*log(b)^2) < S(a),
S(b) < log(log(a)) + .2612 + 1/(2*log(a)^2).
```

Monotonicity of S and of the two comparison functions gives both strict inequalities
throughout the interval. Seven-term rational logarithm enclosures and all strict
margins are checked in Lean. The final assembly checks coverage of `[681,100000]`.
Python only selects candidates; its values and primality calculations are not trusted.

## Source reuse and verification

The complete project has 29 Lean modules: seven byte-identical reused helpers and
22 new modules. All new modules compile, totalling **684.44 seconds** of successful
passes with peak RSS **4.09 GiB**. They contain 4679 Lean lines / 297578 bytes and
produce 34.12 MiB of ordinary olean files. The preliminary whole-prefix benchmark
at 10000 used 6.53 GiB; the final block method avoids that growth.

The reused helpers contain the existing finite-product, Euler-constant, logarithm
and monotonicity proofs. `source-provenance.json` records their exact sources and
hashes. Previously checked objects are shared through symlinks locally; the full
old helper closure was not rebuilt. No Mathlib rebuild or copied package cache was
needed. The project includes every required source and imports no other solution.

For a clean project with the pinned dependencies available:

```
LEAN_NUM_THREADS=1 lake build
python3 audit.py
```

The public full `pp.all` types match their generated challenges. Recursive axiom
checks find only `propext`, `Classical.choice` and `Quot.sound`. The 4048-job core
build, 138 node fingerprints, network and generated-file checks, source dossiers,
Palomar metadata, source/import audit and preservation checks pass. Generated
endpoint proofs have harmless tactic-style warnings. These local checks do not
constitute Comparator, Landlock or NanoDa verification. Logs and measurements are
in `../../.cache/rs-middle-finite/`.

The candidate and proof generators are supplied. `generate_gate.py` reproduces
`partition.json`; `generate_blocks.py` and `generate_endpoints.py` reproduce the
numeric modules and interval assembly. Candidate generation and Lean verification
remain distinct steps.

This proves a replacement for the use of Theorem 20 on this finite interval, not
Theorem 20's stronger estimate. Combined with the preserved small finite results
and the separately completed local interval `[10^5,exp(28)]`, it removes the
remaining finite coverage gap. The infinite tail above `exp(28)` and official
verification of the local chain remain outstanding.
