/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace RS1962PrimePowerSeven
open Real Chebyshev

/-- A smaller elementary correction, with no finite zero or prime certificates. -/
theorem psi_sub_theta_le_seven_sqrt {x : ℝ} (hx : (12 : ℝ) ^ 6 ≤ x) :
    psi x - theta x ≤ 7 * sqrt x := by
  have hx1 : 1 ≤ x := by norm_num at hx ⊢; linarith
  have hx0 : 0 < x := by linarith
  have hlog : log (4 : ℝ) ≤ 2 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have he : log (4 : ℝ) = log 2 + log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith
  have hp (y : ℝ) (hy : 0 ≤ y) : psi y ≤ 6 * y := by
    have := psi_le_const_mul_self hy
    nlinarith [mul_le_mul_of_nonneg_right hlog hy]
  have h6 : (12 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
    calc
      (12 : ℝ) = ((12 : ℝ) ^ 6) ^ (1 / 6 : ℝ) := by
        simpa using (pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 12)
          (by norm_num : (6 : ℕ) ≠ 0)).symm
      _ ≤ x ^ (1 / 6 : ℝ) := rpow_le_rpow (by positivity) hx (by norm_num)
  have hfactor : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = sqrt x := by
    rw [← rpow_add hx0, sqrt_eq_rpow]
    norm_num
  have hc : 12 * x ^ (1 / 3 : ℝ) ≤ sqrt x := by
    calc
      _ ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h6 (rpow_nonneg hx0.le _)
      _ = sqrt x := by rw [mul_comm, hfactor]
  have h53 : x ^ (1 / 5 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
    rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h2 := hp (x ^ (1 / 2 : ℝ)) (by positivity)
  have h3 := hp (x ^ (1 / 3 : ℝ)) (by positivity)
  have h5 := hp (x ^ (1 / 5 : ℝ)) (by positivity)
  have hb := psi_sub_theta_le_psi_add_psi_add_psi x
  rw [← sqrt_eq_rpow] at h2
  norm_num only [one_div] at h3 h5
  norm_num only at hb
  rw [← sqrt_eq_rpow] at hb
  linarith

#print axioms psi_sub_theta_le_seven_sqrt
end RS1962PrimePowerSeven
