/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Real Finset

namespace RS1962Constant

def logSeries {K : Type*} [Field K] (z : K) (m : ℕ) : K :=
  ∑ i ∈ range m, z ^ (2 * i + 1) / (2 * i + 1)

lemma log_bounds_scaled (x : ℝ) (k m : ℕ) (L U : ℝ) (hx : (2 : ℝ) ^ k ≤ x)
    (hL : L ≤ k * (6931471803 / 10000000000) + 2 * logSeries ((x - 2 ^ k) / (x + 2 ^ k)) m)
    (hU : k * (6931471808 / 10000000000) + 2 * (logSeries ((x - 2 ^ k) / (x + 2 ^ k)) m +
      ((x - 2 ^ k) / (x + 2 ^ k)) ^ (2 * m + 1) /
        (1 - ((x - 2 ^ k) / (x + 2 ^ k)) ^ 2)) ≤ U) :
    L ≤ log x ∧ log x ≤ U := by
  have hs : (0 : ℝ) < 2 ^ k := by positivity
  have hx0 : 0 < x := hs.trans_le hx
  let z := (x - 2 ^ k) / (x + 2 ^ k)
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hx) (by positivity)
  have hz1 : z < 1 := by dsimp [z]; apply (div_lt_one (by positivity)).mpr; linarith
  have heq : (1 + z) / (1 - z) = x / 2 ^ k := by
    dsimp [z]
    field_simp
    ring
  have hlo := sum_range_le_log_div hz0 hz1 m
  have hhi := log_div_le_sum_range_add hz0 hz1 m
  rw [heq, log_div hx0.ne' hs.ne', log_pow] at hlo hhi
  have h2lo := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2hi := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  change logSeries z m ≤ _ at hlo
  change _ ≤ logSeries z m + _ at hhi
  constructor <;> dsimp [z] at * <;> linarith

end RS1962Constant
