module

public import Mathlib

/-!
The last arithmetic step of the sharp opposite sign Mellin estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor

/-- LEAF. Class EASY. Helfgott Part IV page 409, proof of Corollary 15.17.
The Stirling factor and the contour allowance on the closed unit strip
fit the coefficient 5.6 at every height at least forty. -/
theorem book_gamma_remainder_budget {t : ℝ} (ht : 40 ≤ t) :
    (1 + 2 / (9 * t)) * (1 + 5.34309 / t) ≤ 1 + 5.6 / t := by
  have ht0 : 0 < t := by linarith
  have hi : 2 / (9 * t) ≤ (2 : ℝ) / (9 * 40) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have hs : (2 : ℝ) / 9 + (1 + 2 / (9 * t)) * 5.34309 ≤ 5.6 := by
    linarith only [hi]
  calc
    _ = 1 + ((2 : ℝ) / 9 + (1 + 2 / (9 * t)) * 5.34309) / t := by ring
    _ ≤ _ := by gcongr

end LeanLab.HelfgottMajor
