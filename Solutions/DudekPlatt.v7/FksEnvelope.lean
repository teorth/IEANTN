/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import PartialSummation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Inverse logarithmic bounds for the discrepancy of the prime count

Adapted from Rahim Iqbal's `DudekPlatt.v5` solution. For an error in units of
`x / log x ^ 8`, the coefficient is a decreasing function of `v = √(log x)`
on the relevant tail. It suffices to evaluate
`9.22319 * v ^ 17 * exp (-0.84768363 * v)` at rational lower bounds for `v`.
-/

namespace Ramanujan

open Real IEANTN

private lemma polyExp_le (n : ℕ) {c t v : ℝ} (ht : 0 < t) (hn : n ≤ c * t) (htv : t ≤ v) :
    v ^ n * exp (-c * v) ≤ t ^ n * exp (-c * t) := by
  have hv := ht.trans_le htv
  have hlog := log_le_sub_one_of_pos (div_pos hv ht)
  rw [log_div hv.ne' ht.ne'] at hlog
  have h : (n : ℝ) * (log v - log t) ≤ c * (v - t) := calc
    _ ≤ n * (v / t - 1) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ ≤ c * t * (v / t - 1) :=
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr ((one_le_div ht).mpr htv))
    _ = _ := by field_simp
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, log_exp]
  linarith only [h]

private lemma fksEnvelope (h : PsiTail) {U x t C : ℝ}
    (hx : exp U ≤ x) (hU : 3156.9 ≤ U) (ht : 0 < t) (htU : t ^ 2 ≤ U)
    (hk : 17 ≤ 0.84768363 * t)
    (hC : 9.22319 * t ^ 17 * exp (-0.84768363 * t) ≤ C - 10) :
    |primeCounting x - Li x| ≤ C * x / log x ^ 8 := by
  have hx0 := (exp_pos _).trans_le hx
  have hL := (le_log_iff_exp_le hx0).mpr hx
  have hpos : 0 < log x := by linarith
  set v := √(log x)
  have hv : t ≤ v := (le_sqrt' ht).mpr (htU.trans hL)
  have hcoeff : 9.22319 * v ^ 17 * exp (-0.84768363 * v) ≤ C - 10 := by
    refine le_trans ?_ hC
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (polyExp_le 17 ht (by simpa using hk) hv) (by norm_num)
  refine (piTail h ((exp_le_exp.mpr (by linarith : (3156.89 : ℝ) ≤ U)).trans hx)).trans ?_
  calc
    _ = (9.22319 * v ^ 17 * exp (-0.84768363 * v) + 10) * (x / log x ^ 8) := by
      have hv0 := ht.trans_le hv
      rw [show log x = v ^ 2 from (sq_sqrt hpos.le).symm, sqrt_sq hv0.le]
      field_simp
    _ ≤ C * (x / log x ^ 8) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- Split off 47 integer units and use a Taylor lower bound for the remaining exponential. -/
private lemma expCert {a b C : ℝ} (ha : 47 ≤ a) (hC : 0 ≤ C)
    (hb : b ≤ C * (2.7182818283 ^ 47 *
      ∑ i ∈ Finset.range 9, (a - 47) ^ i / (i.factorial : ℝ))) :
    b * exp (-a) ≤ C := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hr := sub_nonneg.mpr ha
  calc
    _ ≤ exp 1 ^ 47 * exp (a - 47) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)
        (sum_le_exp_of_nonneg hr _) (by positivity) (by positivity)
    _ = exp a := by rw [exp_one_pow, ← exp_add]; norm_num

theorem fksUpper (h : PsiTail) {x : ℝ} (hx : exp 3157.9 ≤ x) :
    |primeCounting x - Li x| ≤ 10515385000 * x / log x ^ 8 := by
  refine fksEnvelope h (t := 56.1951955) hx (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [neg_mul]
  exact expCert (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

theorem fksLower (h : PsiTail) {x : ℝ} (hx : exp 3156.9 ≤ x) :
    |primeCounting x - Li x| ≤ 10566517000 * x / log x ^ 8 := by
  refine fksEnvelope h (t := 56.1862972) hx (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [neg_mul]
  exact expCert (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])

end Ramanujan
