/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Tactic.Linarith
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions

/-!
# Examples for `Buthe.v4`
-/

namespace Buthe.v4.Examples

open IEANTN

/-- With (1.7) from `Buthe.v1`, the corrected (1.6) gives `|θ(x) − x| ≤ 1.94 √x` on
`(1427, 10¹⁹]`. -/
example (h₆ : theorem_2_theta) (h₇ : Buthe.v1.theorem_2_theta_lower) (x : ℝ) (hx : 1427 < x)
    (hX : x ≤ 10 ^ (19 : ℕ)) : |Chebyshev.theta x - x| ≤ 1.94 * Real.sqrt x := by
  have hu := h₆ x hx hX
  have hl := h₇ x (by linarith) hX
  have hs := Real.sqrt_nonneg x
  rw [abs_le]
  constructor <;> linarith

/-- With (1.5) from `Buthe.v1`, it bounds the prime-power part: `ψ(x) − θ(x) ≤ 2.88 √x` on
`(1427, 10¹⁹]`. -/
example (h₅ : Buthe.v1.theorem_2_psi) (h₆ : theorem_2_theta) (x : ℝ) (hx : 1427 < x)
    (hX : x ≤ 10 ^ (19 : ℕ)) : Chebyshev.psi x - Chebyshev.theta x ≤ 2.88 * Real.sqrt x := by
  have hψ := (abs_le.mp (h₅ x (by linarith) hX)).1
  have hθ := h₆ x hx hX
  linarith

end Buthe.v4.Examples
