/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import IEANTN.Nodes.FKS.v3.Conclusions

/-!
# A tail bound for the first Chebyshev function

Rescaling the classical FKS bound directly retains the decay constant `0.84768363`.
For `log x ≥ 2100` the prime powers cost at most `0.00001` in the leading coefficient.
-/

namespace Ramanujan

open IEANTN Real

/-- Only the tail of the classical FKS estimate will be used. -/
def PsiTail : Prop := HasClassicalBound Eψ 121.096 (3 / 2) 2 5.5666305 (exp 2100)

private lemma psiTail (h : PsiTail) {x : ℝ} (hx : exp 2100 ≤ x) :
    |Chebyshev.psi x - x| ≤ 9.22022 * x * (√(log x)) ^ 3 * exp (-0.84768363 * √(log x)) := by
  have hx0 : 0 < x := (exp_pos _).trans_le hx
  have hL : 0 ≤ log x := log_nonneg ((one_le_exp (by norm_num)).trans hx)
  set q := √(5.5666305 : ℝ)
  set w := √(log x / 5.5666305)
  have hw : 0 ≤ w := sqrt_nonneg _
  have hq₁ : 2.3593707 ≤ q := (le_sqrt' (by norm_num)).mpr (by norm_num)
  have hq₂ : q ≤ 2.35937079 := sqrt_le_iff.mpr (by norm_num)
  have hA : (121.096 : ℝ) ≤ 9.22022 * q ^ 3 := calc
    _ ≤ (9.22022 : ℝ) * 2.3593707 ^ 3 := by norm_num
    _ ≤ _ := by gcongr
  have hC : (0.84768363 : ℝ) * q ≤ 2 := by linarith only [hq₂]
  have hsplit : √(log x) = q * w := by
    rw [← sqrt_mul (by norm_num : (0 : ℝ) ≤ 5.5666305)]
    congr 1
    ring
  have hp : (log x / 5.5666305) ^ ((3 : ℝ) / 2) = w ^ 3 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      rpow_mul (by positivity), ← sqrt_eq_rpow, rpow_natCast]
  have hb := h x hx
  rw [Eψ, div_le_iff₀ hx0, admissibleBound, hp, ← sqrt_eq_rpow] at hb
  rw [hsplit]
  refine hb.trans ?_
  calc
    _ ≤ 9.22022 * q ^ 3 * w ^ 3 * exp (-0.84768363 * (q * w)) * x := by
      gcongr ?_ * w ^ 3 * exp ?_ * x
      change -2 * w ≤ -0.84768363 * (q * w)
      linarith only [mul_le_mul_of_nonneg_right hC hw]
    _ = _ := by ring

/-- With `v = √(log x) ≥ 10`, the exponent `v² / 2 - 0.84768363 v` is at least `20`.
Thus `2 ^ 20` suffices as a lower bound for `√x exp(-0.84768363 v)`. -/
private lemma primePowers {x : ℝ} (hx : 0 < x) (hL : 100 ≤ log x) :
    2 * √x * log x ≤ 0.00001 * x * (√(log x)) ^ 3 * exp (-0.84768363 * √(log x)) := by
  have hL0 : 0 ≤ log x := by linarith
  set v := √(log x)
  have hv : 10 ≤ v := (le_sqrt' (by norm_num)).mpr (by norm_num; exact hL)
  have hv2 : v ^ 2 = log x := sq_sqrt hL0
  have he : (2 : ℝ) ^ 20 ≤ √x * exp (-0.84768363 * v) := calc
    _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    _ = exp 20 := by rw [exp_one_pow]; norm_num
    _ ≤ exp (log (√x) + -0.84768363 * v) := by
      rw [exp_le_exp, log_sqrt hx.le]
      nlinarith only [hv, hv2]
    _ = _ := by rw [exp_add, exp_log (by positivity)]
  have hc : 2 ≤ 0.00001 * v * (√x * exp (-0.84768363 * v)) := calc
    _ ≤ (0.00001 : ℝ) * 10 * 2 ^ 20 := by norm_num
    _ ≤ _ := by gcongr
  calc
    _ ≤ 0.00001 * v * (√x * exp (-0.84768363 * v)) * √x * log x := by gcongr
    _ = 0.00001 * (√x) ^ 2 * (log x * v) * exp (-0.84768363 * v) := by ring
    _ = _ := by rw [sq_sqrt hx.le, pow_succ v 2, hv2]

/-- The classical FKS estimate with the contribution of higher prime powers removed. -/
theorem thetaTail (h : PsiTail) {x : ℝ} (hx : exp 2100 ≤ x) :
    |Chebyshev.theta x - x| ≤ 9.22023 * x * (√(log x)) ^ 3 * exp (-0.84768363 * √(log x)) := by
  have hx0 := (exp_pos _).trans_le hx
  have hL := (le_log_iff_exp_le hx0).mpr hx
  obtain ⟨hl, hu⟩ := abs_le.mp (psiTail h hx)
  have hpow := primePowers hx0 (by linarith)
  rw [abs_le]
  constructor
  · linarith only [hl, hpow, Chebyshev.psi_sub_theta_le (x := x) ((one_le_exp (by norm_num)).trans hx)]
  · linarith only [hl, hu, Chebyshev.theta_le_psi x]

end Ramanujan
