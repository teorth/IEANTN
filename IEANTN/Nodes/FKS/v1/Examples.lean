/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.FKS.v1.Conclusions

/-!
# Examples for `FKS.v1`
-/

namespace FKS.v1.Examples

open IEANTN

/-- At `log x = 100 R` the classical bound reads `121.096 · 1000 · e⁻²⁰`, so
`Eψ(e^{556.66305}) ≤ 2.5 · 10⁻⁴`. -/
example (h : psi_classical_bound) : Eψ (Real.exp 556.66305) ≤ 2.5e-4 := by
  have hb := h (Real.exp 556.66305) (Real.exp_le_exp.mpr (by norm_num))
  have hq : Real.log (Real.exp 556.66305) / 5.5666305 = (10 : ℝ) ^ (2 : ℝ) := by
    rw [Real.log_exp]; norm_num
  have h32 : ((10 : ℝ) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) = 1000 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  have h12 : ((10 : ℝ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = 10 := by
    rw [← Real.rpow_mul (by norm_num)]; norm_num
  rw [admissibleBound, hq, h32, h12] at hb
  have he : (2.7182818283 : ℝ) ^ (20 : ℕ) ≤ Real.exp 20 := by
    calc (2.7182818283 : ℝ) ^ (20 : ℕ) ≤ Real.exp 1 ^ (20 : ℕ) := by
          gcongr; exact Real.exp_one_gt_d9.le
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  have hneg : Real.exp (-2 * 10) = (Real.exp 20)⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [hneg] at hb
  refine hb.trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 20)]
  nlinarith

/-- The all-`x` bound does rescale to `R = 5.5666305`, with `A = 121.0961` and `C = 1.9999999`,
each a notch weaker than the printed classical `121.096` and `2`. This is the converse direction of
`IEANTN/Bridges/FKS/ClassicalToAllX.lean`. -/
example (h : psi_bound_all_x) (x : ℝ) (hx : 2 < x) :
    Eψ x ≤ admissibleBound 121.0961 (3 / 2) 1.9999999 5.5666305 x := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hR : (0 : ℝ) < 5.5666305 := by norm_num
  have hlo : (2.35937078 : ℝ) ≤ Real.sqrt 5.5666305 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hhi : Real.sqrt 5.5666305 ≤ 2.3593708 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsL := Real.sqrt_nonneg (Real.log x)
  have h12 : (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2) =
      Real.sqrt (Real.log x) / Real.sqrt 5.5666305 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ hR.le]
  have hR32 : (5.5666305 : ℝ) ^ ((3 : ℝ) / 2) = 5.5666305 * Real.sqrt 5.5666305 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hR, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h32 : (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) =
      Real.log x ^ ((3 : ℝ) / 2) / (5.5666305 * Real.sqrt 5.5666305) := by
    rw [Real.div_rpow hL.le hR.le, hR32]
  have hA : (9.22022 : ℝ) ≤ 121.0961 / (5.5666305 * Real.sqrt 5.5666305) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hC : -0.8476836 * Real.sqrt (Real.log x) ≤
      -1.9999999 * (Real.sqrt (Real.log x) / Real.sqrt 5.5666305) := by
    have hsR : 0 < Real.sqrt 5.5666305 := by positivity
    rw [mul_div_assoc', le_div_iff₀ hsR]
    nlinarith [mul_le_mul_of_nonneg_left hlo hsL]
  refine (h x hx).le.trans ?_
  rw [admissibleBound, h12, h32]
  have hP : 0 ≤ Real.log x ^ ((3 : ℝ) / 2) := by positivity
  calc 9.22022 * Real.log x ^ ((3 : ℝ) / 2) * Real.exp (-0.8476836 * Real.sqrt (Real.log x))
      ≤ 121.0961 / (5.5666305 * Real.sqrt 5.5666305) * Real.log x ^ ((3 : ℝ) / 2) *
          Real.exp (-1.9999999 * (Real.sqrt (Real.log x) / Real.sqrt 5.5666305)) := by
        gcongr
    _ = _ := by ring

end FKS.v1.Examples
