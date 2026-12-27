/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.MTY.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions

/-!
# Examples for `MTY.v1`
-/

namespace MTY.v1.Examples

open IEANTN

/-- `5.558691 < 5.5666305`, so the classical region gives the sharpened `MT.v1` region the `FKS`
chain is calibrated to. -/
example (h : classical_zero_free_region) : MT.v1.zero_free_region_sharpened := by
  intro σ t ht hσ
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  refine h σ t ht (le_trans ?_ hσ)
  have : 1 / (5.5666305 * Real.log t) ≤ 1 / (5.558691 * Real.log t) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-- At `t = exp 1000` the intermediate region, whose boundary there is `1 - 1/3500`, excludes every
`σ ≥ 1 - 1/(5.558691 · 1000)` that the classical region does. -/
example (h : intermediate_zero_free_region) {σ : ℝ} (hσ : 1 - 1 / (5.558691 * 1000) ≤ σ) :
    riemannZeta (σ + Real.exp 1000 * Complex.I) ≠ 0 := by
  refine h σ _ le_rfl (lt_of_lt_of_le ?_ hσ)
  simp only [intermediateHeight, Real.log_exp]
  norm_num

/-- At `t = exp (exp 10)` the Korobov–Vinogradov region is wider than the classical one: it
excludes every `σ ≥ 1 - 1/(5.558691 · log t)`. -/
example (h : korobov_vinogradov_region) {σ : ℝ}
    (hσ : 1 - 1 / (5.558691 * Real.exp 10) ≤ σ) :
    riemannZeta (σ + Real.exp (Real.exp 10) * Complex.I) ≠ 0 := by
  have e3 : (20 : ℝ) ≤ Real.exp 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (2.718 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
    rw [h3]; linarith
  have e13 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
    have := Real.add_one_le_exp (1 / 3 : ℝ); linarith
  have e103 : (26 : ℝ) ≤ Real.exp (10 / 3) := by
    have : Real.exp (10 / 3) = Real.exp 3 * Real.exp (1 / 3) := by
      rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hp : Real.exp 10 ^ ((2 : ℝ) / 3) = Real.exp (20 / 3) := by
    rw [← Real.exp_mul]; norm_num
  have hc : (10 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2.2 := by
    rw [show (2.2 : ℝ) = (2.2 ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h10 : Real.exp 10 = Real.exp (20 / 3) * Real.exp (10 / 3) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (20 / 3) := Real.exp_pos _
  have hcpos : 0 < (10 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hden : 55.241 * Real.exp (20 / 3) * (10 : ℝ) ^ ((1 : ℝ) / 3) ≤
      5.558691 * Real.exp 10 := by
    rw [h10]; nlinarith
  refine h σ _ (by nlinarith [Real.add_one_le_exp (Real.exp 10), Real.add_one_le_exp 10]) ?_
  rw [Real.log_exp, Real.log_exp, hp]
  have : 1 / (5.558691 * Real.exp 10) ≤
      1 / (55.241 * Real.exp (20 / 3) * (10 : ℝ) ^ ((1 : ℝ) / 3)) :=
    one_div_le_one_div_of_le (by positivity) hden
  linarith

end MTY.v1.Examples
