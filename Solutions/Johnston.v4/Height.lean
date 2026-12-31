/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A truncation height in Johnston's range
-/

open IEANTN Real

namespace Johnston.v4

/-- The tangent to `log` at `6.5` bounds `log (√L)` uniformly for `L ≥ 43`. -/
private lemma log_upper {L : ℝ} (hl : 43 ≤ L) : log L ≤ 0.588 * sqrt L := by
  have hl' : 0 < L := by linarith
  have hs : 6.5 ≤ sqrt L := le_sqrt_of_sq_le (by linarith)
  have he : 2.7 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have hc : log 6.5 ≤ 1.9 := by
    apply (log_le_iff_le_exp (by norm_num)).2
    rw [show (1.9 : ℝ) = 1 + 1 + (-0.1) by norm_num, exp_add, exp_add]
    calc
      (6.5 : ℝ) ≤ 2.7 * 2.7 * (-0.1 + 1) := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul he he (by norm_num) (exp_pos _).le)
        (add_one_le_exp _) (by norm_num) (by positivity)
  have ht := log_le_sub_one_of_pos (show 0 < sqrt L / 6.5 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt hl'.le] at ht
  rw [show (6.5 : ℝ) = 13 / 2 by norm_num, div_div_eq_mul_div] at ht
  norm_num at hc ht hs
  linarith

/-- A linear lower bound from the tangent to `exp` at 20. -/
private lemma exp_lower {L : ℝ} (hl : 43 ≤ L) : 10 ^ 6 * L ≤ exp (L / 2) := by
  have he : 2.7 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h20 : (10 : ℝ) ^ 8 ≤ exp 20 := by
    calc
      (10 : ℝ) ^ 8 ≤ 2.7 ^ 20 := by norm_num
      _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) he _
      _ = exp 20 := by rw [← exp_nat_mul]; norm_num
  calc
    10 ^ 6 * L ≤ 10 ^ 8 * (L / 2 - 20 + 1) := by linarith
    _ ≤ exp 20 * exp (L / 2 - 20) :=
      mul_le_mul h20 (add_one_le_exp _) (by linarith) (exp_pos _).le
    _ = exp (L / 2) := by rw [← exp_add]; ring_nf

/-- Johnston's range supplies a height suitable for truncation in the large `x` regime. -/
lemma height {x T : ℝ} (hx : 10 ^ (19 : ℕ) ≤ x) (hl : 43 ≤ log x)
    (hr : RiemannHypothesisUpTo T) (hw : Johnston.v1.withinRange T x) :
    ∃ H : ℝ, 10 ^ (7 : ℕ) ≤ H ∧ RiemannHypothesisUpTo H ∧ H ≤ Real.sqrt x / 2.5 ∧
      Real.sqrt x / H ≤ 0.065 * log x := by
  have hx' : 0 < x := by linarith
  let L := log x
  have hL : 0 < L := by unfold L; linarith
  have hs : 6.5 ≤ sqrt L := le_sqrt_of_sq_le (by unfold L; linarith)
  have hc : 3.5 ≤ log L := by
    have he : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
    have h : 7 ≤ log (L ^ 2) := by
      apply (le_log_iff_exp_le (by positivity)).2
      calc
        exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
        _ ≤ 2.72 ^ 7 := pow_le_pow_left₀ (exp_pos _).le he _
        _ ≤ 43 ^ 2 := by norm_num
        _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hl _
    rw [log_pow] at h
    norm_num at h
    linarith
  have hc' : 0 < log L := by linarith
  let H := 9.06 * sqrt x / (sqrt L * log L)
  have hH : 0 < H := by unfold H; positivity
  have hT : H ≤ T := by
    unfold Johnston.v1.withinRange at hw
    rw [sqrt_div hx'.le] at hw
    exact le_trans (by unfold H L; rw [div_mul_div_comm, mul_comm (log (log x))]) hw
  have hratio : sqrt x / H ≤ 0.065 * L := by
    calc
      sqrt x / H = sqrt L * log L / 9.06 := by unfold H; field_simp
      _ ≤ sqrt L * (0.588 * sqrt L) / 9.06 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (log_upper hl) (sqrt_nonneg _))
          (by norm_num)
      _ ≤ 0.065 * L := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 9.06)).2
        linarith [sq_sqrt hL.le]
  refine ⟨H, ?_, ?_, ?_, hratio⟩
  · have h := exp_lower hl
    rw [exp_half, exp_log hx'] at h
    apply le_of_mul_le_mul_left _ hL
    linarith [(div_le_iff₀ hH).1 hratio, show 10 ^ 6 * L ≤ sqrt x from h]
  · refine ⟨fun z ↦ hr.false ⟨z.val, z.property.1, ?_, z.property.2.2⟩⟩
    exact ⟨z.property.2.1.1, z.property.2.1.2.trans hT⟩
  · apply (div_le_div_iff₀ (by positivity : 0 < sqrt L * log L) (by norm_num)).2
    have hd := mul_le_mul hs hc (by norm_num) (sqrt_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hd (sqrt_nonneg x), sqrt_nonneg x]

end Johnston.v4
