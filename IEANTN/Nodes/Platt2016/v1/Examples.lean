/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Platt2016.v1.Conclusions

/-!
# Examples for `Platt2016.v1`
-/

namespace Platt2016.v1.Examples

/-- The common part of the verified range does not require a parity split. -/
example (h : theorem_10_1) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≤ 400000) (s : ℂ)
    (hz : DirichletCharacter.LFunction χ s = 0) (hl : 0 < s.re) (hr : s.re < 1)
    (ht : |s.im| ≤ 10 ^ 8 / (q : ℝ)) : s.re = 1 / 2 :=
  h q χ hχ hq s hz hl hr (le_max_of_le_left ht)

/-- The second range gives an extra 200 after division by the even modulus. -/
example (h : theorem_10_1) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≤ 400000) (he : Even q) (s : ℂ)
    (hz : DirichletCharacter.LFunction χ s = 0) (hl : 0 < s.re) (hr : s.re < 1)
    (ht : |s.im| ≤ 7.5e7 / (q : ℝ) + 200) : s.re = 1 / 2 := by
  apply h q χ hχ hq s hz hl hr
  apply le_max_of_le_right
  simpa only [if_pos he] using ht

end Platt2016.v1.Examples
