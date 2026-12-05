# Rosser–Schoenfeld (1962): the series constant exceeds 0.2612

This solution proves, unconditionally,

```
0.2612 < gamma + sum_p (log(1-1/p) + 1/p).
```

The series is represented by a natural-number sum with zero terms at nonprimes, and its
absolute convergence is proved. Thus no junk value of a divergent `tsum` is used.
This is the series representation in Rosser–Schoenfeld (1962), equation (2.7), p. 65.

**Identification with the prime-reciprocal limit is not proved here.** If B was defined
separately by that limit, the exported implication requires `B = seriesConstant` explicitly.
Alternatively, the earlier Theorem 20, Lemma 13 and Theorem 5 reduction predicates can all
be instantiated with this same series-defined constant. Their input estimates still need
proofs for that constant. No decimal approximation is used to define B.

The five public conclusions are:

* `correction_summable`: absolute convergence of the prime correction series.
* `euler_lower_bound`: `H_n-log n-1/(2n) <= gamma` for every natural `n >= 1`.
* `series_truncation_lower`: at an even cutoff `2*M`, `M >= 2`, the series constant is at
  least `gamma + log P(2*M) + S(2*M) - 1/(4*(2*M-1))`.
* `series_constant_gt`: the series constant is strictly greater than `653/2500`.
* `lower_bound_from_series_identity`: that same strict bound on an arbitrary real B,
  conditional on its equality with the series constant.

Here `S` is the exact inclusive prime reciprocal sum used in the earlier reductions, and
`P(N) = product_{p <= N} (1-1/p)`. The bound on B can be supplied directly to the already
proved `RosserSchoenfeld1962Theorem5Finite.v1.upper_bound_from_constant_lower`.

The analytic proof starts with `log x <= (x-1/x)/2` for `x >= 1`. It gives both the
monotone harmonic approximation to gamma and

```
-1/(2*p*(p-1)) <= log(1-1/p)+1/p <= 0.
```

Comparison with `1/n^2` proves convergence. All primes greater than 2 are odd, so a
telescoping sum over odd integers bounds the omitted tail by `1/(4*(N-1))` at even N.
The finite logarithmic sum is exactly `log P(N)`, reducing many logarithm checks to one.

The numerical proof uses `n=100`, `N=680`, and these certified inequalities:

```
gamma > 5772073 / 10000000,
P(680) >= 85467907101 / 1000000000000,
S(680) >= 21439923141 / 10000000000,
log P(680) >= -245961433 / 100000000.
```

Together with the tail `1/2716`, these give a strict lower expression
`1773664079039/6790000000000 > 0.2612`. Natural products and rounded reciprocal sums
are kernel-checked. Only two scalar logarithm enclosures are needed, using seven terms
of Mathlib's log series and its proved remainder. The prime table and log helper reuse
the previous finite solution's source, copied into this independent solution and rechecked;
the completed earlier files are unchanged.

From the repository root:

```bash
lake build IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Challenge
```

Then from this solution directory:

```bash
lake build
python3 audit.py
```

At the existing Lean `v4.34.0-rc2` / Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6` pin, the final numerical/adapter build passed
in **9.21 s**, peak RSS **3,551,292 KiB (3.39 GiB)**, with helpers and prime table cached.
The separate prime-table build took **48.46 s**, peak RSS **7,985,216 KiB (7.62 GiB)**.
The full solution build directory is about **12 MiB**. No Mathlib modules were rebuilt,
no additional numerical library was installed, and no large certificate family was generated.

All five exact `pp.all` challenge/solution types match. Each axiom list is exactly
`propext`, `Classical.choice`, `Quot.sound`. The full core build also passes (3996 jobs).
These are local checks, not Comparator/Landlock/NanoDa verification. Metadata remains
`none-yet` / `awaiting-verification`; no official receipt is claimed.

The [Mertens-limit solution](../RosserSchoenfeld1962MertensLimit.v1/README.md) separately
proves the constant identification without an unproved analytic premise. Theorem 20 and
Lemma 13 remain necessary for the other ranges of Theorem 5.
