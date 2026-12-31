/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.CH2.v1.Conclusions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Removing the main term correction in Chirre and Helfgott's Corollary 1.2

We use the decomposition in Terence Tao's `CH2.v1/Section9Cor13`, with bounds uniform
in the verification height up to `√x`.
-/

open IEANTN Real

namespace Johnston.v3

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

private lemma ct_bound {H x : ℝ} (hH : 10 ^ (7 : ℕ) ≤ H) (hx : 0 ≤ x) (hu : H ≤ √x) :
    CH2.v1.CT H ≤ log x ^ 2 / (8 * π) := by
  have hH₀ : 0 < H := by linarith
  have h₀ : 0 ≤ log (H / (2 * π)) := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity : 0 < 2 * π)]
    linarith [pi_lt_four]
  have h₁ : log (H / (2 * π)) ≤ log x / 2 := by
    rw [← log_sqrt hx]
    exact log_le_log (by positivity) ((div_le_self hH₀.le (by linarith [pi_gt_three])).trans hu)
  unfold CH2.v1.CT
  calc
    _ ≤ 1 / (2 * π) * log (H / (2 * π)) ^ 2 := sub_le_self _ (by positivity)
    _ ≤ 1 / (2 * π) * (log x / 2) ^ 2 := by gcongr
    _ = _ := by ring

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
    (hr : RiemannHypothesisUpTo H) (hx : 10 ^ (9 : ℕ) < x) (hu : H ≤ Real.sqrt x) :
    |Chebyshev.psi x - x| ≤ 3.2 * (Real.sqrt x / H) * Real.sqrt x +
      0.05 * Real.sqrt x * Real.log x ^ 2 := by
  have hx₀ : 0 ≤ x := by linarith
  have hH₀ : 0 < H := by linarith
  have hHx := hu.trans_lt (sqrt_lt_self_iff.mpr (by linarith : 1 < x))
  have hmain : |x * CH2.v1.mainFactor H - x| ≤ (π / H) ^ 2 * x := by
    rw [← mul_sub_one, abs_mul, abs_of_nonneg hx₀, mul_comm x]
    exact mul_le_mul_of_nonneg_right (coth_error (div_pos pi_pos hH₀)) hx₀
  have hct : CH2.v1.CT H ≤ 0.05 * log x ^ 2 := by
    apply (ct_bound hH hx₀ hu).trans
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← one_div, div_le_iff₀ (by positivity : 0 < 8 * π)]
    linarith [pi_gt_three]
  calc
    _ ≤ _ := abs_sub_le (Chebyshev.psi x) (x * CH2.v1.mainFactor H) x
    _ ≤ _ := add_le_add (h H x hH hr (max_lt hHx hx)) hmain
    _ = (π / (H - 1) + (π / H) ^ 2) * x + CH2.v1.CT H * √x := by ring
    _ ≤ 3.2 / H * x + 0.05 * log x ^ 2 * √x :=
      add_le_add (mul_le_mul_of_nonneg_right (coeff_bound hH) hx₀)
        (mul_le_mul_of_nonneg_right hct (sqrt_nonneg _))
    _ = _ := by nth_rw 1 [← sq_sqrt hx₀]; ring

end Johnston.v3
