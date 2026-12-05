# Rosser–Schoenfeld (1962), Theorem 5: the small upper interval

This solution supplies the upper bound on `286 <= x < 681` with the explicit comparison
constant `653/2500 = 0.2612`:

```
sum_{p <= x} 1/p < log(log x) + 0.2612 + 1/(2*log(x)^2).
```

The numerical inequality is unconditional. Its corollary for the historical constant B
requires the explicit premise `0.2612 <= B`. This solution does **not** establish that
lower bound, define B by a decimal approximation, identify its series and limit formulas,
or prove Theorem 20, Lemma 13, or the whole of Theorem 5.

The four public conclusions are:

* `upper_main_strictMonoOn`: `U(x)=log(log x)+1/(2*log(x)^2)` is strictly increasing
  on `[3, infinity)`.
* `endpoint_reduction`: on `[a,b+1)`, for natural `a >= 3`, it suffices to check a
  and the primes between a and b. It applies to an arbitrary real B.
* `numerical_upper_bound`: the unconditional numerical inequality displayed above.
* `upper_bound_from_constant_lower`: the desired small upper range, conditional only
  on `653/2500 <= B`, with that same B in the conclusion.

The inclusive prime sum is the exact definition used by the earlier Theorem 5 reductions.
Only that definition is imported from the earlier node; none of its propositions is assumed.
The output supplies the finite premise of its existing `theorem5_from_inputs` assembly once
the bound on B is proved.

The numerical proof checks **63 endpoints**: 286 and 62 primes from 293 through 677.
`PrimeTable.lean` verifies the complete prime set through 680 once. Reciprocal sums are
bounded above by `sum_p (100000000 / p + 1) / 100000000`, with natural-number division
inside the sum. Every integer inequality is checked using `decide +kernel`.

`LogBounds.lean` specializes Mathlib's `sum_range_le_log_div` and
`log_div_le_sum_range_add`, together with its certified bounds on `log 2`. Each endpoint
uses seven terms of the expansion with an explicit remainder, after scaling by `2^8`;
the nested logarithm uses scaling by `2^2`. `norm_num` checks the rational inequalities.
Monotonicity and the stepwise constant prime sum then cover every real x in the interval.

`generate_numerics.py` proposes the rational enclosures and emits `Numerics.lean`, about
50 KB of Lean source. The generator uses exact fractions and no floating point. Its
output is ordinary Lean proof code, fully rechecked by the kernel; the generator is not
part of the trusted basis. There is no LeanCert dependency, `native_decide`, added axiom,
large numerical certificate family or duplicate Mathlib cache.

From the repository root:

```bash
lake build IEANTN.Nodes.RosserSchoenfeld1962Theorem5Finite.v1.Challenge
```

From this solution directory:

```bash
python3 generate_numerics.py   # optional: reproduces Numerics.lean exactly
lake build
python3 audit.py
```

The solution uses the repository's existing Lean `v4.34.0-rc2` and Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6`. The successful final endpoint/adapter build
took **72.08 s**, with peak RSS **3,950,424 KiB (3.77 GiB)**, reusing the checked helpers
and prime table. The separate initial prime-table build took **58.52 s**, with peak RSS
**7,941,288 KiB (7.57 GiB)**; that is the largest measured phase. These are warm Mathlib
cache measurements, not a claim that the full solution checks in 72 seconds from scratch.
The entire solution build directory is about **20 MiB**. No Mathlib module was rebuilt.

The full core build passes (3994 jobs). All four exact `pp.all` challenge/solution types
match, and every axiom list is exactly `propext`, `Classical.choice`, `Quot.sound`.
The generator reproduces `Numerics.lean` byte for byte. The
[constant-bound solution](../RosserSchoenfeld1962MertensConstant.v1/README.md) proves the
required lower bound for the series constant; the
[limit-identification solution](../RosserSchoenfeld1962MertensLimit.v1/README.md) identifies
that constant with the reciprocal limit and explicitly composes the two inputs.

Local builds and exact-type/axiom checks are not official Comparator/Landlock/NanoDa
verification. No official receipt is claimed; Comparator verification is pending.
Metadata remains `none-yet` / `awaiting-verification`. The generated challenge intentionally
contains `sorry` and is never imported by the solution.
