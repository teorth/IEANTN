/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Büthe's estimates cover the middle range and the endpoint for partial summation. -/
namespace JClass

open IEANTN Real

private lemma exp_nat_bound (n : ℕ) : exp n ≤ 2.72 ^ n := by
  simpa only [mul_one] using
    (show exp ((n : ℝ) * 1) ≤ 2.72 ^ n by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) n)

private lemma within_range {x : ℝ} (hL : 6 ≤ log x) (hX : x ≤ exp 58) :
    Buthe2016.v1.withinRange 3000175332800 x := by
  have h : x / log x ≤ (600000000000 : ℝ) ^ 2 := by
    rcases le_total x (exp 50) with h | h
    · refine (div_le_div₀ (exp_pos _).le h (by norm_num : (0 : ℝ) < 6) hL).trans ?_
      have he := exp_nat_bound 50
      norm_num at he
      linarith
    · have hl := (le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h
      refine (div_le_div₀ (exp_pos _).le hX (by norm_num : (0 : ℝ) < 50) hl).trans ?_
      have he := exp_nat_bound 58
      norm_num at he
      linarith
  have hs := sqrt_le_iff.mpr ⟨by norm_num, h⟩
  unfold Buthe2016.v1.withinRange
  linarith

private lemma schoenfeld_le {x : ℝ} (hL : log x ≤ 58) :
    √x * log x / (8 * π) ≤ 3 * √x := by
  rw [div_le_iff₀ (by positivity)]
  have h : log x ≤ 3 * (8 * π) := by linarith [pi_gt_three]
  linarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg x)]

private lemma scale_lower {x t : ℝ} (hx : 0 < x) (hL : 1 ≤ log x)
    (ht : t + 0.8274 * √(log x) ≤ log x / 2) :
    √x * exp t ≤ x * log x ^ (0.515 : ℝ) * exp (-0.8274 * √(log x)) := by
  calc
    √x * exp t = exp (log x / 2 + t) := by rw [exp_add, exp_half, exp_log hx]
    _ ≤ exp (log x + -0.8274 * √(log x)) := exp_le_exp.mpr (by linarith)
    _ = x * exp (-0.8274 * √(log x)) := by rw [exp_add, exp_log hx]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hx.le (one_le_rpow hL (by norm_num))) (exp_pos _).le

theorem mid (hr : PlattTrudgian.v1.rh_up_to_exact) (hp : Buthe2016.v1.theorem_2_li_minus_pi)
    {x : ℝ} (hx : 2657 < x) (hX : x ≤ exp 58) :
    |primeCounting x - li x| ≤ 9.59 * x * log x ^ (0.515 : ℝ) * exp (-0.8274 * sqrt (log x)) := by
  have hx0 : 0 < x := by linarith
  have hL : 6 ≤ log x := by
    apply (le_log_iff_exp_le hx0).mpr
    have h := exp_nat_bound 6
    norm_num at h
    linarith
  have hS : √(log x) ≤ log x / 2 := by
    rw [sqrt_le_iff]
    constructor <;> nlinarith
  have hs := scale_lower (t := 0) hx0 (by linarith) (by linarith [sqrt_nonneg (log x)])
  rw [exp_zero, mul_one] at hs
  calc
    _ ≤ √x * log x / (8 * π) := hp _ hr x hx (within_range hL hX)
    _ ≤ 3 * √x := schoenfeld_le ((log_le_iff_le_exp hx0).mpr hX)
    _ ≤ 9.59 * √x := by linarith [sqrt_nonneg x]
    _ ≤ 9.59 * (x * log x ^ (0.515 : ℝ) * exp (-0.8274 * √(log x))) := by gcongr
    _ = _ := by ring

theorem anchor (hr : PlattTrudgian.v1.rh_up_to_exact)
    (hp : Buthe2016.v1.theorem_2_li_minus_pi) (ht : Buthe2016.v1.theorem_2_theta) :
    |li (exp 54) - primeCounting (exp 54) - (exp 54 - Chebyshev.theta (exp 54)) / 54| ≤
      0.001 * (exp 54 * (54 : ℝ) ^ (0.515 : ℝ) * exp (-0.8274 * sqrt 54)) := by
  have he : (2 : ℝ) ^ 13 < exp 1 ^ 13 := by gcongr; linarith [exp_one_gt_d9]
  rw [← exp_nat_mul] at he
  norm_num at he
  have hx : 2657 < exp 54 := by linarith [exp_le_exp.mpr (by norm_num : (13 : ℝ) ≤ 54)]
  have hL := log_exp 54
  have hrange := within_range (by linarith : 6 ≤ log (exp 54)) (exp_le_exp.mpr (by norm_num))
  have h1 := ht _ hr _ (by linarith) hrange
  have h2 := hp _ hr _ hx hrange
  have h3 := schoenfeld_le (by linarith : log (exp 54) ≤ 58)
  have hs := scale_lower (t := 13) (exp_pos 54) (by linarith) (by
    rw [log_exp]
    have h : √(54 : ℝ) ≤ 8 := sqrt_le_iff.mpr (by norm_num)
    linarith)
  rw [log_exp] at h1 h2 h3 hs
  apply le_trans (abs_sub _ _)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 54), abs_sub_comm, abs_sub_comm (exp 54)]
  have h4 : √(exp 54) * 54 ^ 2 / (8 * π) = 54 * (√(exp 54) * 54 / (8 * π)) := by ring
  linarith [mul_le_mul_of_nonneg_left he.le (sqrt_nonneg (exp 54)), sqrt_nonneg (exp 54)]

end JClass
