# Rosser–Schoenfeld (1962): identification of the Mertens constant

This solution proves unconditionally that

```
sum_{p <= x} 1/p - log log x  ->  seriesConstant
```

as real `x` tends to infinity. The sum and `seriesConstant` are the exact definitions
already used by the preceding Theorem 5 and constant nodes. Here

```
seriesConstant = gamma + sum_p (log(1-1/p) + 1/p).
```

The series is proved summable. Thus any B defined by the prime-reciprocal limit equals
this same constant; the identity premise of the previously proved `B > 0.2612` is now
available. No theta-error integrability, PNT, RH, numerical certificate, or unproved
literature result is assumed.

The four public conclusions are:

* `von_mangoldt_limit`: the von Mangoldt reciprocal sum minus `log log x` tends to gamma.
* `reciprocal_limit`: the inclusive prime reciprocal sum minus `log log x` tends to
  the existing series constant.
* `constant_identification`: every B satisfying that limit equals the series constant.
* `finite_upper_for_limit_constant`: for that B, the strict Theorem 5 upper inequality
  holds on `286 <= x < 681`, **conditional on two declared node imports**: the previous
  `series_constant_gt` and `upper_bound_from_constant_lower`. Both have complete local
  Lean proofs, but no official receipts yet. This composition avoids rebuilding their
  numerical certificates and leaves their evidence visible in the graph.

The first three conclusions have no imported mathematical assumptions. The fourth is
a verified implication, not an independent re-verification of its imported numerical inputs.
Theorem 20 and Lemma 13 remain unproved.

The proof reuses existing work:

1. `PNTMertens.lean` is the exact body of
   `Solutions/RosserSchoenfeld.v2/Proof/TernaryGoldbach/Prelim/PNTMertens.lean`, with only
   a repository copyright header added. Its original provenance and Apache license are
   preserved. The original body has SHA-256
   `2ad49ecbcba0738aaf0accd9f4ade885b849c966be97fb4c42d50db36b539b4c`.
   It imports only Mathlib. Its `sum_mangoldt_div_log_eq` and `E₂Λ.bound'` give the first
   limit without importing the large psi solution or its finite-RH premise.
2. `CorrectionSummability.lean` reuses the first analytic portion of the previous constant
   solution, in a new namespace. It bounds the prime correction by `1/n²`. No numerical
   part of that solution is copied or imported.
3. `PrimePower.lean` sums the higher-prime-power contributions. For a prime p,
   Mathlib's logarithm series gives
   `sum_{k>=2} 1/(k*p^k) = -(log(1-1/p)+1/p)`.
   Nonnegativity, summability of the correction series, and Mathlib's prime-power
   reindexing justify the double sum; no exchange of divergent sums occurs.
4. `Solution.lean` splits each finite inclusive von Mangoldt sum into its prime and
   higher-power terms, takes the real-variable limit using the natural floor, and applies
   uniqueness of limits. It then composes the two declared finite-range inputs.

```mermaid
flowchart LR
  M["Existing Mertens proof: Mangoldt limit = gamma"] --> L["Prime-reciprocal limit = seriesConstant"]
  C["Summable prime correction + logarithm series"] --> P["Higher-power sum = negative correction"]
  P --> L
  L --> I["Every limit-defined B = seriesConstant"]
  I --> F["Strict upper bound on 286 <= x < 681"]
  B["Earlier node: seriesConstant > 0.2612"] --> F
  N["Earlier node: finite upper comparison"] --> F
```

From the repository root:

```bash
lake build IEANTN.Nodes.RosserSchoenfeld1962MertensLimit.v1.Challenge
```

Then from this solution directory:

```bash
lake build
python3 audit.py
```

At the existing Lean `v4.34.0-rc2` / Mathlib
`71a80585ee495fc24472fd0eaffc89d94e4fd8d6` pin:

| Phase | Local result |
|---|---|
| Isolated existing Mertens source, freshly checked | PASS; 14.24 s, peak RSS 4,061,716 KiB (3.87 GiB). |
| New prime-power proof and initial adapters | PASS; 6.71 s, peak RSS 3,949,184 KiB (3.77 GiB), earlier helper and Mertens modules cached. |
| Final adapters, including finite-range composition | PASS; 4.79 s, peak RSS 3,946,768 KiB (3.76 GiB), other modules cached. |
| All four exact `pp.all` types and axiom audits | PASS; only `propext`, `Classical.choice`, `Quot.sound`. |
| Full core build | PASS; 3998 jobs. |

These are measured phases, not an uncached aggregate build time. The solution build directory
is about 14 MiB. The existing package cache is reused; no Mathlib rebuild or new numerical
certificate family was needed.

Metadata remains `none-yet` / `awaiting-verification`. Comparator/Landlock/NanoDa and official
verification were not run; no official receipt is claimed. Comparator verification is pending.

The [constant-bound solution](../RosserSchoenfeld1962MertensConstant.v1/README.md) and
[finite-range solution](../RosserSchoenfeld1962Theorem5Finite.v1/README.md) contain the
two declared inputs to the finite-range composition. Theorem 20 and Lemma 13 are not
consequences of these limits and remain separate quantitative obligations.
