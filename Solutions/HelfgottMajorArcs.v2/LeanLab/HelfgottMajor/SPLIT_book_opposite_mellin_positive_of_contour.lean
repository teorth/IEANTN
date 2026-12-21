module

public import LeanLab.HelfgottMajor.BookE
public import LeanLab.HelfgottMajor.Decomp511b
public import LeanLab.HelfgottMajor.SPLIT_book_gamma_remainder_budget

/-!
Assemble the sharp Mellin estimate from the vertical contour and Stirling inputs.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real LeanLab.HelfgottArcs SplitGaussian123

/-- LEAF. Class EASY. Helfgott Part IV pages 408 and 409, Corollary 15.17.
Combine the vertical contour bound of display 15.66 with the explicit
gamma estimate from Part I Corollary 3.10. Both estimates are hypotheses. -/
theorem book_opposite_mellin_positive_of_contour (δ : ℝ) (s : ℂ) (ht : 40 ≤ s.im)
    (hGamma : ‖Complex.Gamma s‖ * exp (π * s.im / 2) ≤
      (1 + 2 / (9 * s.im)) * (√(2 * π) * s.im ^ (s.re - 1 / 2)))
    (hContour : ‖gaussianMellin δ s‖ ≤
      (‖Complex.Gamma s‖ * exp (π * s.im / 2)) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) *
        ((1 + 5.34309 / s.im) / (max (√s.im) (2 * π * |δ|)) ^ s.re)) :
    ‖gaussianMellin δ s‖ ≤
      (1 + 5.6 / s.im) *
        (√(2 * π) * s.im ^ (s.re - 1 / 2) / (max (√s.im) (2 * π * |δ|)) ^ s.re) *
        exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im) := by
  have ht0 : 0 < s.im := by linarith
  let A := √(2 * π) * s.im ^ (s.re - 1 / 2)
  let B := (max (√s.im) (2 * π * |δ|)) ^ s.re
  let Z := exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 < B := by
    apply rpow_pos_of_pos
    exact lt_max_of_lt_left (sqrt_pos.mpr ht0)
  have hZ : 0 ≤ Z := exp_nonneg _
  have hPos : 0 ≤ (1 + 5.34309 / s.im) / B := by positivity
  change ‖gaussianMellin δ s‖ ≤ (1 + 5.6 / s.im) * (A / B) * Z
  calc
    _ ≤ (‖Complex.Gamma s‖ * exp (π * s.im / 2)) * Z * ((1 + 5.34309 / s.im) / B) :=
      hContour
    _ ≤ ((1 + 2 / (9 * s.im)) * A) * Z * ((1 + 5.34309 / s.im) / B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGamma hZ) hPos
    _ = ((1 + 2 / (9 * s.im)) * (1 + 5.34309 / s.im)) * (A / B) * Z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (book_gamma_remainder_budget ht) (by positivity)) hZ

end LeanLab.HelfgottMajor
