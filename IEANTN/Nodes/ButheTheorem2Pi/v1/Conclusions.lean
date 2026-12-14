/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `ButheTheorem2Pi.v1`: Büthe's Theorem 2, equation (1.9) on `[2, 10¹⁹]`

Proves the exact verbatim statement of `Buthe.v1.theorem_2_li_minus_pi` from
Jan Büthe, *An analytic method for bounding `ψ(x)`*, Math. Comp. **87** (2018), 1991–2009:

for every real `x ∈ [2, 10¹⁹]`,
`li(x) − π(x) ≤ (√x / log x) (1.95 + 3.9 / log x + 19.5 / (log x)²)`.

**Why this is its own pipeline node.** As documented on `Buthe.v3` and `ButheNumerics.v1`, Büthe's
printed Lemma 3 carried both a sign error on `A(a)` and a false integral bound (6.14), leaving a
documented gap on `(10⁷, 5.40 · 10⁸)` in the paper's original derivation of (1.9) from (1.6) at
`a = 1500`. This pipeline node states (1.9) verbatim (identical canonical statement fingerprint to
`Buthe.v1.theorem_2_li_minus_pi`) and proves it in `Solutions/ButheTheorem2Pi.v1/` without refuted
inputs from `ButheNumerics.v1.li_minus_pi_below_1e7`, `Buthe.v4.theorem_2_theta`,
`ButheNumerics.v1.eq_6_2`, and Comparator-verified `BKLNW.v2.corollary_5_1`.
-/

namespace ButheTheorem2Pi.v1

open IEANTN

/-- **Theorem 2, equation (1.9).** For `2 ≤ x ≤ 10¹⁹`,
`li(x) − π(x) ≤ (√x / log x) (1.95 + 3.9 / log x + 19.5 / (log x)²)`.

Identical statement (same canonical statement fingerprint) to `Buthe.v1.theorem_2_li_minus_pi`,
proved in `Solutions/ButheTheorem2Pi.v1/` from `ButheNumerics.v1.li_minus_pi_below_1e7`,
`Buthe.v4.theorem_2_theta`, `ButheNumerics.v1.eq_6_2`, and `BKLNW.v2.corollary_5_1`. -/
def theorem_2_li_minus_pi : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 10 ^ (19 : ℕ) →
    li x - primeCounting x ≤
      Real.sqrt x / Real.log x *
        (1.95 + 3.9 / Real.log x + 19.5 / (Real.log x) ^ (2 : ℕ))

end ButheTheorem2Pi.v1
