/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
module

public import RS1962Assembly.SevenScalar
public import RS1962Assembly.PrimePowerSeven

@[expose] public section

namespace RS1962SevenEnvelope
open Real Chebyshev

/-- Exact lower threshold needed by the elementary prime-power estimate. -/
theorem prime_power_threshold : (12 : ℝ) ^ 6 < exp 18 := by
  have h9 := RS1962SevenScalar.exp_half_gt_quartic (L := 18) (by norm_num)
  norm_num at h9
  have he : exp (18 : ℝ) = exp 9 ^ 2 := by convert exp_nat_mul (9 : ℝ) 2 using 1 <;> norm_num
  rw [he]
  norm_num
  nlinarith [exp_pos (9 : ℝ)]

/-- The original Lemma 13 endpoint lies in the new analytic range. -/
theorem exp_eighteen_lt_hundred_million : exp (18 : ℝ) < 10 ^ 8 := by
  have h1 : exp (1 : ℝ) < 2.72 := by linarith [exp_one_lt_d9]
  calc
    exp (18 : ℝ) = exp 1 ^ 18 := by simpa using exp_nat_mul 1 18
    _ < (2.72 : ℝ) ^ 18 := by gcongr
    _ < 10 ^ 8 := by norm_num

/-- Pointwise transport of the uniformly certified logarithmic coefficient. -/
theorem sqrt_envelope {x : ℝ} (hx : exp 18 ≤ x) :
    sqrt x * (log x ^ 2 / (8 * Real.pi) + 7) < (6 / 7 : ℝ) * x / log x ^ 2 := by
  have hxpos : 0 < x := (exp_pos 18).trans_le hx
  have hlog : 18 ≤ log x := by
    have := log_le_log (exp_pos 18) hx
    simpa only [log_exp] using this
  have hs : 0 < sqrt x := sqrt_pos.2 hxpos
  have hl : 0 < log x := by linarith
  have hroot : exp (log x / 2) = sqrt x := by
    have he : (exp (log x / 2)) ^ 2 = x := by
      rw [pow_two, ← exp_add, show log x / 2 + log x / 2 = log x by ring, exp_log hxpos]
    nlinarith [exp_pos (log x / 2), sq_sqrt hxpos.le]
  have h := RS1962SevenScalar.theta_coefficient_budget hlog
  rw [exp_neg, hroot, mul_comm, mul_inv_lt_iff₀ hs,
    div_mul_eq_mul_div, lt_div_iff₀ (sq_pos_of_pos hl)] at h
  apply (lt_div_iff₀ (sq_pos_of_pos hl)).2
  nlinarith [mul_lt_mul_of_pos_left h hs, sq_sqrt hxpos.le]

/-- Only the pointwise psi estimate is a hypothesis; the prime-power bound is proved. -/
theorem theta_envelope_of_psi {x : ℝ} (hx : exp 18 ≤ x)
    (hpsi : |psi x - x| < sqrt x * log x ^ 2 / (8 * Real.pi)) :
    |theta x - x| < (6 / 7 : ℝ) * x / log x ^ 2 := by
  have hc := RS1962PrimePowerSeven.psi_sub_theta_le_seven_sqrt
    (prime_power_threshold.le.trans hx)
  have ha : |theta x - x| ≤ |psi x - x| + |psi x - theta x| := by
    convert abs_sub (psi x - x) (psi x - theta x) using 1 <;> congr 1 <;> ring
  rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x))] at ha
  have hb : |theta x - x| < sqrt x * (log x ^ 2 / (8 * Real.pi) + 7) := by
    calc
      _ < sqrt x * log x ^ 2 / (8 * Real.pi) + 7 * sqrt x := by linarith
      _ = _ := by ring
  exact hb.trans (sqrt_envelope hx)

/-- Exact historical radius, including its negative correction, in the original variable. -/
theorem tail_lt_original_radius {x : ℝ} (hx : exp 18 ≤ x) :
    (6 / 7 : ℝ) / (2 * log x ^ 2) + 4 * (6 / 7 : ℝ) / (3 * log x ^ 3) <
      log (1 + 1 / (2 * log x ^ 2)) - 1.02 / ((x - 1) * log x) := by
  have hxpos : 0 < x := (exp_pos 18).trans_le hx
  have hlog : 18 ≤ log x := by
    have := log_le_log (exp_pos 18) hx
    simpa only [log_exp] using this
  simpa only [exp_log hxpos, show (51 : ℝ) / 50 = 1.02 by norm_num] using
    RS1962SevenScalar.tail_lt_original_radius hlog

#print axioms prime_power_threshold
#print axioms exp_eighteen_lt_hundred_million
#print axioms sqrt_envelope
#print axioms theta_envelope_of_psi
#print axioms tail_lt_original_radius
end RS1962SevenEnvelope
