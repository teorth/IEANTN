/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.Trudgian2016.v1.Conclusions

/-!
# Examples: `Trudgian2016.v1`

A consequence of Theorem 1 (`theorem_1_theta`), taken as a hypothesis. Writing
`X = √(log x / R)`, the bound is `√(8/(17π)) X^{1/2} e^{-X}`, and `X^{1/2} e^{-X}` is at most
`(2e)^{-1/2}` for every `X ≥ 0`. So the theorem already gives a Chebyshev-type estimate with an
explicit constant on its whole range, before `x` is large. At `log x = 100 R` the bound is
`√(80/(17π)) e^{-10} < 5.6 · 10⁻⁵`.
-/

namespace Trudgian2016.v1.Examples

open Real IEANTN

/-- For every `x ≥ 149`, `5x/6 ≤ θ(x) ≤ 7x/6`: the admissible bound never exceeds
`√(4/(17πe)) < 1/6`. -/
example (h : Trudgian2016.v1.theorem_1_theta) (x : ℝ) (hx : 149 ≤ x) :
    5 / 6 * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 7 / 6 * x := by
  have hx0 : 0 < x := by linarith
  have H := h x hx
  unfold Eθ admissibleBound at H
  set u : ℝ := log x / (1291 / 200) with hu_def
  have hu : 0 ≤ u := div_nonneg (log_nonneg (by linarith)) (by norm_num)
  set v : ℝ := u ^ ((1 : ℝ) / 2) with hv_def
  set w : ℝ := u ^ (1 / 4 : ℝ) with hw_def
  set E : ℝ := exp (-1 * v) with hE_def
  set A : ℝ := √(8 / (17 * π)) with hA_def
  have hw : 0 ≤ w := rpow_nonneg hu _
  have hE : 0 ≤ E := (exp_pos _).le
  have hA : 0 ≤ A := sqrt_nonneg _
  have hw2 : w ^ 2 = v := by
    rw [hw_def, hv_def, ← rpow_natCast, ← rpow_mul hu]; norm_num
  have hA2 : A ^ 2 = 8 / (17 * π) := sq_sqrt (by positivity)
  -- `v e^{-2v} ≤ 1/(2e)`, from `2v ≤ e^{2v - 1}`.
  have hkey : v * E ^ 2 * (2 * exp 1) ≤ 1 := by
    have h1 : 2 * v * exp 1 ≤ exp (2 * v) := by
      have := add_one_le_exp (2 * v - 1)
      rw [exp_sub] at this
      rw [le_div_iff₀ (exp_pos 1)] at this
      linarith
    have h2 : E ^ 2 * exp (2 * v) = 1 := by
      rw [hE_def, sq, ← exp_add, ← exp_add,
        show -1 * v + -1 * v + 2 * v = 0 by ring, exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg E)]
  have hpi : 8 / (17 * π) * 36 ≤ 2 * exp 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_d2, exp_one_gt_d9]
  have hz2 : (A * w * E) ^ 2 ≤ 1 / 36 := by
    have : (A * w * E) ^ 2 = 8 / (17 * π) * (v * E ^ 2) := by
      rw [mul_pow, mul_pow, hA2, hw2]; ring
    rw [this]
    have hve : 0 ≤ v * E ^ 2 := mul_nonneg (rpow_nonneg hu _) (sq_nonneg E)
    have hc : 0 ≤ 8 / (17 * π) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hkey hc]
  have hz0 : 0 ≤ A * w * E := by positivity
  have hz : A * w * E ≤ 1 / 6 := by nlinarith
  have hθ : |Chebyshev.theta x - x| ≤ x / 6 := by
    have := H.trans hz
    rwa [div_le_iff₀ hx0, one_div_mul_eq_div] at this
  constructor <;> linarith [abs_le.mp hθ]

/-- At `x = exp 645.5`, where `log x / R = 100`, the relative error in `θ` is below
`5.6 · 10⁻⁵`. -/
example (h : Trudgian2016.v1.theorem_1_theta) : Eθ (exp 645.5) ≤ 0.000056 := by
  have hx : (149 : ℝ) ≤ exp 645.5 := by linarith [add_one_le_exp (645.5 : ℝ)]
  have H := h _ hx
  unfold admissibleBound at H
  rw [log_exp, show (645.5 : ℝ) / (1291 / 200) = 10 ^ (2 : ℝ) by norm_num,
    ← rpow_mul (by norm_num), ← rpow_mul (by norm_num)] at H
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    rpow_one, show (-1 : ℝ) * 10 = -10 by norm_num] at H
  set w : ℝ := (10 : ℝ) ^ (1 / 2 : ℝ) with hw_def
  set A : ℝ := √(8 / (17 * π)) with hA_def
  have hw2 : w ^ 2 = 10 := by
    rw [hw_def, ← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have hA2 : A ^ 2 = 8 / (17 * π) := sq_sqrt (by positivity)
  have he20 : (4.85e8 : ℝ) ≤ exp 20 := by
    have h1 : exp 20 = exp 1 ^ 20 := by rw [← exp_nat_mul]; norm_num
    rw [h1]
    calc (4.85e8 : ℝ) ≤ 2.7182818283 ^ 20 := by norm_num
      _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 20
  have hE2 : exp (-10) ^ 2 * exp 20 = 1 := by
    rw [← exp_nat_mul, ← exp_add]; norm_num
  have hz0 : 0 ≤ A * w * exp (-10) := by positivity
  have hz2 : (A * w * exp (-10)) ^ 2 ≤ 0.000056 ^ 2 := by
    have : (A * w * exp (-10)) ^ 2 = 8 / (17 * π) * 10 * exp (-10) ^ 2 := by
      rw [mul_pow, mul_pow, hA2, hw2]
    rw [this]
    have hc : 8 / (17 * π) * 10 ≤ 1.5 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [pi_gt_d2]
    have hE0 : 0 ≤ exp (-10) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left he20 hE0]
  have hz : A * w * exp (-10) ≤ 0.000056 := by nlinarith
  exact H.trans hz

end Trudgian2016.v1.Examples
