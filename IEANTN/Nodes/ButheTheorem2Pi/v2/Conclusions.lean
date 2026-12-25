/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.PrimeCounting

/-!
# Büthe's (1.9) from ψ and the small-range π estimate

The conclusion is unchanged from `ButheTheorem2Pi.v1`. The solution does not use a
uniform θ estimate below `10⁷`. Instead, anchor at 1422 and integrate the π bound
to bound the initial correction term at `10⁷`. Above that point, the sieve and Table 1
bounds for ψ suffice. The proof gives the smaller
leading constant `1.942` on `[10⁷, 10¹⁹]`.
-/

namespace ButheTheorem2Pi.v2

open IEANTN

/-- Büthe (2018), Theorem 2, equation (1.9). -/
def theorem_2_li_minus_pi : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 10 ^ (19 : ℕ) →
    li x - primeCounting x ≤
      Real.sqrt x / Real.log x *
        (1.95 + 3.9 / Real.log x + 19.5 / (Real.log x) ^ (2 : ℕ))

end ButheTheorem2Pi.v2
