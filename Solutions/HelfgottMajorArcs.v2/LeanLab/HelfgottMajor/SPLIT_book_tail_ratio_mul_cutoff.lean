module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
The square of the normalized height in the Gaussian tail.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open Real

/-- LEAF. Class EASY. P0014 pages 40 and 42, Lemma 4.5 and display 4.40.
The paper cutoff bounds the square of the height divided by pi times the shift. -/
theorem book_tail_ratio_mul_cutoff (δ T : ℝ) (hδ : δ ≠ 0) (hT : 4 * π ^ 2 * |δ| ≤ T) :
    16 * π ^ 2 ≤ (T / (π * δ) ^ 2) * T := by
  have hp : 0 < (π * δ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero pi_ne_zero hδ)
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * π ^ 2 * |δ|) hT 2
  have heq : (4 * π ^ 2 * |δ|) ^ 2 = 16 * π ^ 2 * (π * δ) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  rw [heq] at hsquare
  nlinarith only [hsquare]

end LeanLab.HelfgottMajor
