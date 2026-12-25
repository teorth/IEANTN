/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Lcm.v2.Conclusions

/-!
# Examples for `Lcm.v2`
-/

namespace Lcm.v2.Examples

open ArithmeticFunction

/-- At the first eligible square there is already a witness to failure of high abundance. -/
example (h : lcmUpto_not_highlyAbundant_of_primeGap) (X : ℕ)
    (hlog : 5 ≤ Real.log X) (hgap : IEANTN.HasPrimeInInterval.logPower X 3) :
    ∃ m : ℕ, m < Nat.lcmUpto (X ^ 2) ∧ sigma 1 (Nat.lcmUpto (X ^ 2)) ≤ sigma 1 m := by
  have hfail := h 5 X le_rfl hlog hgap (X ^ 2) (by simp)
  by_contra hnone
  apply hfail
  intro m hm
  exact lt_of_not_ge fun hle => hnone ⟨m, hm, hle⟩

end Lcm.v2.Examples
