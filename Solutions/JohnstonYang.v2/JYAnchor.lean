/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYDefs
import Mathlib.Analysis.Real.Pi.Bounds

/-! Start partial summation at `exp 40`. Both endpoint errors there cost less than the
allowance for the lower endpoint of the integrated majorant. -/
namespace JY

open Real IEANTN

lemma anchor_large : 2657 < exp 40 := by
  have h : (2 : ℝ) ^ 40 < exp 1 ^ 40 := by gcongr; linarith [exp_one_gt_d9]
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

private lemma anchor_range : Buthe2016.v1.withinRange 3000175332800 (exp 40) := by
  unfold Buthe2016.v1.withinRange
  rw [log_exp]
  have h : exp 1 ^ 40 ≤ (3 : ℝ) ^ 40 := by gcongr; linarith [exp_one_lt_d9]
  rw [← exp_nat_mul] at h
  norm_num at h
  have hs : √(exp 40 / 40) ≤ 10 ^ 10 := by
    rw [sqrt_le_iff]
    constructor <;> linarith
  linarith

private lemma anchor_scale : 4 * √(exp 40) ≤ 0.0009 * scale (exp 40) := by
  have hw : exp (-8) ≤ weight 40 := by
    unfold weight
    rw [exp_le_exp]
    have hlog : 1 ≤ log 40 := by
      rw [le_log_iff_exp_le (by norm_num)]
      linarith [exp_one_lt_d9]
    have hd : 1 ≤ log 40 ^ ((1 : ℝ) / 5) := one_le_rpow hlog (by norm_num)
    have hn : (40 : ℝ) ^ ((3 : ℝ) / 5) ≤ 40 := by
      simpa using rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 40 by norm_num)
        (show (3 : ℝ) / 5 ≤ 1 by norm_num)
    rw [le_div_iff₀ (by linarith : 0 < log 40 ^ ((1 : ℝ) / 5))]
    linarith
  have hs : √(exp 40) = exp 20 := by
    rw [sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le, sq, ← exp_add]
    norm_num
  have hb : (2.5 : ℝ) ^ 12 ≤ exp 1 ^ 12 := by gcongr; linarith [exp_one_gt_d9]
  rw [← exp_nat_mul] at hb
  norm_num at hb
  rw [hs, scale, log_exp]
  calc
    _ ≤ 0.0009 * (exp 20 * exp 12) := by
      nlinarith only [mul_le_mul_of_nonneg_left hb (exp_pos 20).le, exp_pos 20]
    _ = 0.0009 * (exp 40 * 1 * exp (-8)) := by rw [mul_one, ← exp_add, ← exp_add]; norm_num
    _ ≤ _ := by
      have h1 : (1 : ℝ) ≤ (40 : ℝ) ^ (0.801 : ℝ) := one_le_rpow (by norm_num) (by norm_num)
      gcongr

theorem anchor (hr : PlattTrudgian.v1.rh_up_to_exact) (ht : Buthe2016.v1.theorem_2_theta)
    (hp : Buthe2016.v1.theorem_2_li_minus_pi) :
    |li (exp 40) - primeCounting (exp 40) - (exp 40 - Chebyshev.theta (exp 40)) / log (exp 40)| ≤
      0.0009 * scale (exp 40) := by
  apply le_trans (abs_sub _ _)
  rw [abs_div, abs_sub_comm, abs_sub_comm (exp 40)]
  have h1 := ht _ hr _ (by linarith [anchor_large]) anchor_range
  have h2 := hp _ hr _ anchor_large anchor_range
  rw [log_exp] at h1 h2 ⊢
  rw [abs_of_pos (show (0 : ℝ) < 40 by norm_num)]
  have hπ : 3 < π := Real.pi_gt_three
  have hh : √(exp 40) * 40 / (8 * π) ≤ 2 * √(exp 40) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sqrt_nonneg (exp 40)]
  apply le_trans _ anchor_scale
  have h3 : √(exp 40) * 40 ^ 2 / (8 * π) = 40 * (√(exp 40) * 40 / (8 * π)) := by ring
  linarith

end JY
