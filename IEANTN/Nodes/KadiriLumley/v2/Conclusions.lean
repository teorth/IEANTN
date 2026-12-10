/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Node `KadiriLumley.v2`

`KadiriLumley.v1.prime_in_interval_above_exp_59`, the row of Table 2 at `log x₀ = 59`, with its
statement copied unchanged and its imports replaced by the inputs a proof of that row actually
uses.

Kadiri and Lumley's Theorem 2.7, on page 9 of arXiv:1407.7902v1, gives a prime between
`x(1 − Δ⁻¹)` and `x` whenever display (2.64) holds at `X₀`. Table 2 on page 13 records, for the
row at `log x₀ = 59`, the parameters `m = 61`, `δ = 4.589·10⁻⁹`, `T₁ = 20 499 925 573`,
`σ₀ = 0.93`, `a = 0.4522` and `Δ = 1 946 282 821`. The conclusion below is the consequence:
Theorem 1.1 at that row.

## Imports

The inputs of that row, as a proof of display (2.64) at it uses them, are four published
results, each its own node:

* `PlattTrudgian.v1.rh_up_to_exact`, the Riemann hypothesis to height `3 000 175 332 800`, in
  place of the paper's `H = 3.061·10¹⁰` of Theorem 3.2 (a);
* `Rosser1941.v1.theorem_19`, the zero count of Theorem 2.4 (d) and Theorem 3.2 (d);
* `MontgomeryVaughan1973.v1.theorem_2`, the Brun-Titchmarsh inequality for display (2.6);
* `Dusart2010.v1.theorem_5_2_k2_005`, from which Costa Pereira's bounds of Lemma 2.1 follow.

The paper's low-zero sums, zero-free region and zero-density bound, Theorem 3.2 (b), (c) and
(e), are not inputs of that proof: the larger verified height does their work at this row. That
is why `Kadiri2005.v1` and `Platt2017.v1`, the imports of `KadiriLumley.v1`, do not appear.

## The statement

Copied from `KadiriLumley.v1`, including the closed threshold `exp 59 ≤ x` of the Table 2
caption and the interval open on the right. The `KadiriLumley.v1` module docstring explains both.
-/

namespace KadiriLumley.v2

open Real

/-- **A prime in `(x(1 − 1/1 946 282 821), x)` for every `x ≥ exp 59`**, copied from
`KadiriLumley.v1.prime_in_interval_above_exp_59`.

Theorem 1.1 with Table 2 on page 13 of arXiv:1407.7902v1, the row at `log x₀ = 59`, which
Theorem 2.7 on page 9 gives once display (2.64) holds there with `a = 0.4522`. -/
def prime_in_interval_above_exp_59 : Prop :=
  ∀ x : ℝ, exp 59 ≤ x →
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 1946282821) < p ∧ (p : ℝ) < x

end KadiriLumley.v2
