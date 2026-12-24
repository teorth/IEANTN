/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v4.Tables

/-!
# Node `BKLNW.v4` — Table 15 with the `log 10¹⁰` row rounded up

**The corrected form of `BKLNW.v1.thm_1b_table`, which is refuted.** See issue #369. That
conclusion is Theorem 1b in the form of the paper's Table 15, and the row `b = log 10¹⁰` claims
`x (1 − 3.7787 · 10⁻⁴ / log x) ≤ θ(x)` for `x > 10¹⁰`. Just below the prime `p = 11467849447`,
`θ(x) = 11467662364.52918` while the bound is `11467662364.53197`, so it fails by `0.0028` as
`x → p⁻`, and on all of `(11467849446.99721, p)`.

**The repair is not published, so this node is `asserted` rather than `literature`.** The paper's
Table 13 prints the supremum behind that entry as `𝒟₁(10¹⁰, 2 · 10¹⁰) = 3.77870 · 10⁻⁴`, and Table
15 rounds that up to `3.7787 · 10⁻⁴`, which is exact at five figures; arXiv:2002.11068v1 has no
`log 10¹⁰` row at all. What is lost is Table 13's sixth figure: the true supremum is
`3.7787000056 · 10⁻⁴`, and Table 15's rule of rounding up applied to it gives `3.7788 · 10⁻⁴`, the
value here. Nothing else changes: the other 85 rows and the other four values of this
row are `BKLNW.v1`'s, and `table15` is built from `BKLNW.v1.table15` so they cannot drift.

`BKLNW.v1` stays, as refuted statements always do. Its other conclusions are unaffected.

## What the value rests on

Two independent sieves in #369 checked every row with `e^b < 1.6 · 10¹¹`, all five values and
both sides, at both one-sided limits of every prime up to `1.6 · 10¹¹`. The only failure inside a
row's range is this one, and `3.7788 · 10⁻⁴` holds on `(10¹⁰, 1.6 · 10¹¹]` with about `1.0 · 10⁻⁸`
to spare, the supremum still being the left limit at `11467849447`. Above `1.6 · 10¹¹` the row
rests on the paper's argument, which the refutation does not touch: the remaining intervals of
Table 13 that feed this row print smaller `𝒟₁` values.

## Conventions

As `BKLNW.v1.thm_1b_table`: the range is strict, `e^b < x`; the inequalities are non-strict,
the weaker direction; the `b = 0` row is excluded by `0 < b`; and `M 0` is the paper's `M₁`, with
exponent `k + 1`.
-/

namespace BKLNW.v4

/-- **Theorem 1b in the table form, from Table 15, with `M₁` in the row `b = log 10¹⁰` raised to
`3.7788 · 10⁻⁴`**: for every row `(b, M)` of `table15` with `b > 0`, and every `k`,
`|θ(x) − x| ≤ M_k x / (log x)^k` for all `x > e^b`, written as the two one-sided bounds.

The statement is `BKLNW.v1.thm_1b_table` word for word; only the table differs, and only in that
one value. -/
def thm_1b_table : Prop :=
  ∀ p ∈ table15, 0 < p.1 → ∀ k : Fin 5, ∀ x : ℝ, Real.exp p.1 < x →
    x * (1 - p.2 k / (Real.log x) ^ (k.val + 1)) ≤ Chebyshev.theta x ∧
    Chebyshev.theta x ≤ x * (1 + p.2 k / (Real.log x) ^ (k.val + 1))

end BKLNW.v4
