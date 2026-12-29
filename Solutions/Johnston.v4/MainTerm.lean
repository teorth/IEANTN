/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.CH2.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Removing the main term correction in Chirre and Helfgott's Corollary 1.2

We use the decomposition in Terence Tao's `CH2.v1/Section9Cor13`, with bounds uniform
in the verification height up to `√x / 2.5`.
-/

open IEANTN Real

namespace Johnston.v4

/-- After clearing `sinh u`, the two gaps vanish at zero and have nonnegative derivatives. -/
private lemma coth_error {u : ℝ} (hu : 0 < u) : |u / tanh u - 1| ≤ u ^ 2 := by
  have hs (t : ℝ) : 0 ≤ t * sinh t := by
    rcases le_total 0 t with ht | ht
    · exact mul_nonneg ht (sinh_nonneg_iff.mpr ht)
    · exact mul_nonneg_of_nonpos_of_nonpos ht (sinh_nonpos_iff.mpr ht)
  have hl : Monotone (fun t : ℝ => t * cosh t - sinh t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => t * sinh t) _ hs
    intro t
    simpa using! ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
  have hr : Monotone (fun t : ℝ => (1 + t ^ 2) * sinh t - t * cosh t) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun t => t * sinh t + t ^ 2 * cosh t)
    · intro t
      convert! ((((hasDerivAt_id' t).pow 2).const_add 1).mul (hasDerivAt_sinh t)).sub
        ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)) using 1
      norm_num
      ring
    · exact fun t => add_nonneg (hs t) (mul_nonneg (sq_nonneg _) (cosh_pos t).le)
  have h₁ := hl hu.le
  have h₂ := hr hu.le
  simp only [zero_mul, sinh_zero, mul_zero, sub_zero] at h₁ h₂
  have hsu := sinh_pos_iff.mpr hu
  rw [tanh_eq_sinh_div_cosh, div_div_eq_mul_div,
    abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hsu).mpr (by linarith))), sub_le_iff_le_add,
    div_le_iff₀ hsu]
  linarith

/-- Compare `5π` with 15 and use the tangent bound for `log (16 / 15)`. -/
private lemma log_shift : 2.7 < log (2.5 * (2 * π)) := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ) ^ 4 / 15)
  rw [log_div (by norm_num) (by norm_num), log_pow] at h
  norm_num at h
  apply lt_of_lt_of_le _ (log_le_log (by norm_num : (0 : ℝ) < 15) (by linarith [pi_gt_three]))
  linarith [log_two_gt_d9]

/-- Retain the linear term of `CT` when majorizing the quadratic at `log x / 2 - 2.7`. -/
private lemma ct_bound {H x : ℝ} (hH : 10 ^ (7 : ℕ) ≤ H) (hx : 0 ≤ x) (hl : 43 ≤ log x)
    (hu : H ≤ √x / 2.5) :
    CH2.v1.CT H ≤ log x ^ 2 / (8 * π) - 0.424 * log x := by
  have hH₀ : 0 < H := by linarith
  have h₀ : 0 ≤ log (H / (2 * π)) := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity : 0 < 2 * π)]
    linarith [pi_lt_four]
  have h₁ : log (H / (2 * π)) ≤ log x / 2 - 2.7 := by
    calc
      _ ≤ log (√x / (2.5 * (2 * π))) := by
        rw [← div_div (√x) 2.5]
        exact log_le_log (by positivity) (div_le_div_of_nonneg_right hu (by positivity))
      _ ≤ _ := by
        have hs := hH₀.trans_le (hu.trans (div_le_self (sqrt_nonneg x) (by norm_num)))
        rw [log_div hs.ne' (by positivity), log_sqrt hx]
        linarith [log_shift]
  have hgap := mul_nonneg (sub_nonneg.mpr h₁)
    (show 0 ≤ log x / 2 - 2.7 + log (H / (2 * π)) - 1 / 3 by linarith)
  unfold CH2.v1.CT
  field_simp
  linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le (show 0 ≤ log x by linarith)]

private lemma coeff_bound {H : ℝ} (hH : 10 ^ (7 : ℕ) ≤ H) :
    π / (H - 1) + (π / H) ^ 2 ≤ 3.2 / H := by
  have hH₀ : 0 < H := by linarith
  calc
    _ ≤ 3.16 / H + 0.04 / H := by
      apply add_le_add
      · rw [div_le_div_iff₀ (by linarith : 0 < H - 1) hH₀]
        linarith [mul_lt_mul_of_pos_right pi_lt_d2 hH₀]
      · rw [div_pow, sq H, ← div_div, div_le_div_iff_of_pos_right hH₀, div_le_iff₀ hH₀]
        nlinarith [pi_lt_four, pi_pos]
    _ = _ := by ring

/-- Chirre and Helfgott's estimate with the main term replaced by `x` and the error
expressed in terms of `√x / H` and `log x`. -/
lemma ch2_estimate (h : CH2.v1.corollary_1_2_psi) {H x : ℝ} (hH : 10 ^ (7 : ℕ) ≤ H)
    (hr : RiemannHypothesisUpTo H) (hl : 43 ≤ log x) (hx : 10 ^ (9 : ℕ) < x)
    (hu : H ≤ Real.sqrt x / 2.5) :
    |Chebyshev.psi x - x| ≤ 3.2 * (Real.sqrt x / H) * Real.sqrt x +
      (log x ^ 2 / (8 * π) - 0.424 * log x) * Real.sqrt x := by
  have hx₀ : 0 ≤ x := by linarith
  have hH₀ : 0 < H := by linarith
  have hHs := hu.trans (div_le_self (sqrt_nonneg x) (by norm_num))
  have hHx := hHs.trans_lt (sqrt_lt_self_iff.mpr (by linarith : 1 < x))
  have hmain : |x * CH2.v1.mainFactor H - x| ≤ (π / H) ^ 2 * x := by
    rw [← mul_sub_one, abs_mul, abs_of_nonneg hx₀, mul_comm x]
    exact mul_le_mul_of_nonneg_right (coth_error (div_pos pi_pos hH₀)) hx₀
  calc
    _ ≤ _ := abs_sub_le (Chebyshev.psi x) (x * CH2.v1.mainFactor H) x
    _ ≤ _ := add_le_add (h H x hH hr (max_lt hHx hx)) hmain
    _ = (π / (H - 1) + (π / H) ^ 2) * x + CH2.v1.CT H * √x := by ring
    _ ≤ 3.2 / H * x + (log x ^ 2 / (8 * π) - 0.424 * log x) * √x :=
      add_le_add (mul_le_mul_of_nonneg_right (coeff_bound hH) hx₀)
        (mul_le_mul_of_nonneg_right (ct_bound hH hx₀ hl hu) (sqrt_nonneg _))
    _ = _ := by nth_rw 1 [← sq_sqrt hx₀]; ring

end Johnston.v4
