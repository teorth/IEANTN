/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYDefs
import Mathlib.Analysis.Real.Pi.Bounds

/-! Büthe's bounds under partial RH cover the initial ranges of both estimates. -/

namespace JY

open Real IEANTN

private lemma exp_nat_bound (n : ℕ) : exp n ≤ 2.72 ^ n := by
  simpa only [mul_one] using
    (show exp ((n : ℝ) * 1) ≤ 2.72 ^ n by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) n)

private lemma six_le_log {x : ℝ} (hx : 599 < x) : 6 ≤ log x := by
  apply (le_log_iff_exp_le (by linarith : 0 < x)).2
  have h := exp_nat_bound 6
  norm_num at h
  linarith

private lemma within_range {x : ℝ} (hL : 6 ≤ log x) (hX : x ≤ exp 55) :
    Buthe2016.v1.withinRange 3000175332800 x := by
  have h : x / log x ≤ (500000000000 : ℝ) ^ 2 := by
    refine (div_le_div₀ (exp_pos _).le hX (by norm_num : (0 : ℝ) < 6) hL).trans ?_
    have he := exp_nat_bound 55
    norm_num at he
    linarith
  have hs := sqrt_le_iff.mpr ⟨by norm_num, h⟩
  unfold Buthe2016.v1.withinRange
  linarith

private lemma weight_lower {L : ℝ} (hL : 6 ≤ L) : exp (-0.2 * L) ≤ weight L := by
  have hlog : 1 ≤ log L := (le_log_iff_exp_le (by linarith : 0 < L)).2
    (by linarith [exp_one_lt_d9])
  have hd := one_le_rpow hlog (by norm_num : (0 : ℝ) ≤ 1 / 5)
  have hn : L ^ ((3 : ℝ) / 5) ≤ L := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (by norm_num : (3 : ℝ) / 5 ≤ 1)
  apply exp_le_exp.mpr
  apply (le_div_iff₀ (by linarith : 0 < log L ^ ((1 : ℝ) / 5))).mpr
  have := mul_le_mul_of_nonpos_left hd (by linarith : -0.2 * L ≤ 0)
  linarith

/-- The extra power `0.199` costs at most `exp (0.2 * L)`. The remaining
`exp (0.1 * L)` from `√x` absorbs the constant in the estimate. -/
private lemma absorb {x : ℝ} (hx : 0 < x) (hL : 6 ≤ log x) :
    log x ^ (0.199 : ℝ) ≤ 0.027 * (8 * π) * (√x * weight (log x)) := by
  have hl : 0 < log x := by linarith
  have hc : 1 ≤ 0.027 * (8 * π) * exp (0.1 * log x) := by
    calc
      (1 : ℝ) ≤ 0.027 * (8 * 3) * 1.6 := by norm_num
      _ ≤ _ := by
        have he : 1.6 ≤ exp (0.1 * log x) := by linarith [add_one_le_exp (0.1 * log x)]
        gcongr
        exact pi_gt_three.le
  have hs : √x = exp (log x / 2) := by rw [exp_half, exp_log hx]
  calc
    log x ^ (0.199 : ℝ) ≤ exp (0.2 * log x) := by
      rw [rpow_def_of_pos hl, exp_le_exp]
      linarith [log_le_sub_one_of_pos hl]
    _ ≤ 0.027 * (8 * π) * exp (0.1 * log x) * exp (0.2 * log x) :=
      le_mul_of_one_le_left (exp_pos _).le hc
    _ = 0.027 * (8 * π) * (√x * exp (-0.2 * log x)) := by
      rw [mul_assoc, hs, ← exp_add, ← exp_add]
      ring_nf
    _ ≤ _ := by gcongr; exact weight_lower hL

private lemma schoenfeld_le {x : ℝ} (hx : 0 < x) (hL : 6 ≤ log x) :
    √x * log x / (8 * π) ≤ 0.027 * scale x := by
  have hl : 0 < log x := by linarith
  have hpow : log x = log x ^ (0.801 : ℝ) * log x ^ (0.199 : ℝ) := by
    rw [← rpow_add hl]
    norm_num
  apply (div_le_iff₀ (by positivity : 0 < 8 * π)).mpr
  calc
    √x * log x = √x * (log x ^ (0.801 : ℝ) * log x ^ (0.199 : ℝ)) :=
      congrArg (√x * ·) hpow
    _ ≤ √x * (log x ^ (0.801 : ℝ) * (0.027 * (8 * π) * (√x * weight (log x)))) := by
      gcongr
      exact absorb hx hL
    _ = 0.027 * scale x * (8 * π) := by
      unfold scale
      linear_combination
        0.027 * log x ^ (0.801 : ℝ) * weight (log x) * (8 * π) * sq_sqrt hx.le

theorem mid_theta (hr : PlattTrudgian.v1.rh_up_to_exact)
    (ht : Buthe2016.v1.theorem_2_theta) {x : ℝ} (hx : 599 < x) (hX : x ≤ exp 40) :
    Eθ x ≤ 0.027 * log x ^ (1.801 : ℝ) * weight (log x) := by
  have hL := six_le_log hx
  have hl : 0 < log x := by linarith
  have hx0 : 0 < x := by linarith
  have hrange := within_range hL (hX.trans (exp_le_exp.mpr (by norm_num)))
  apply (div_le_iff₀ hx0).mpr
  calc
    |Chebyshev.theta x - x| ≤ √x * log x ^ 2 / (8 * π) := ht _ hr x hx hrange
    _ = √x * log x / (8 * π) * log x := by ring
    _ ≤ 0.027 * scale x * log x := mul_le_mul_of_nonneg_right (schoenfeld_le hx0 hL) hl.le
    _ = _ := by
      unfold scale
      rw [show (1.801 : ℝ) = 0.801 + 1 by norm_num, rpow_add hl, rpow_one]
      ring

theorem mid_pi (hr : PlattTrudgian.v1.rh_up_to_exact)
    (hp : Buthe2016.v1.theorem_2_li_minus_pi) {x : ℝ} (hx : 2657 < x) (hX : x ≤ exp 55) :
    |primeCounting x - li x| ≤ 0.028 * scale x := by
  have hL := six_le_log (by linarith : 599 < x)
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := by linarith
  calc
    |primeCounting x - li x| ≤ √x * log x / (8 * π) := hp _ hr x hx (within_range hL hX)
    _ ≤ 0.027 * scale x := schoenfeld_le hx0 hL
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold scale weight; positivity)

end JY
