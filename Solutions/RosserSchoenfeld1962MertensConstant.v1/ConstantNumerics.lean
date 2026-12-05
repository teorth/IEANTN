/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import ConstantAnalysis
import ConstantLogBounds
import ConstantPrimeTable

open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1

namespace RS1962Constant

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

lemma euler_gt_numeric : (5772073 : ℝ) / 10000000 < eulerMascheroniConstant := by
  have hq : (5187377517 : ℚ) / 1000000000 ≤ harmonic 100 := by decide +kernel
  have hh := (Rat.cast_le (K := ℝ)).mpr hq
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh
  have hl := (log_bounds_scaled 100 6 7 4 (460517019 / 100000000)
    (by norm_num) (by norm_num [logSeries, sum_range_succ])
    (by norm_num [logSeries, sum_range_succ])).2
  have hg := gamma_lower_bound 100 (by norm_num)
  norm_num only [Nat.cast_ofNat] at hg
  linarith

def productNumerator : ℕ := ∏ p ∈ primes680, (p - 1)
def productDenominator : ℕ := ∏ p ∈ primes680, p

lemma mem_primes680_prime {p : ℕ} (hp : p ∈ primes680) : p.Prime := by
  rw [← primes680_eq] at hp
  exact (mem_filter.mp hp).2

lemma primeProduct_eq_ratio :
    primeProduct 680 = (productNumerator : ℝ) / productDenominator := by
  unfold primeProduct
  rw [primes680_eq]
  calc
    _ = ∏ p ∈ primes680, (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
      apply prod_congr rfl
      intro p hp
      have hp1 : 1 ≤ p := (mem_primes680_prime hp).pos
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_primes680_prime hp).ne_zero
      rw [Nat.cast_sub hp1, Nat.cast_one]
      field_simp
    _ = (∏ p ∈ primes680, ((p - 1 : ℕ) : ℝ)) / ∏ p ∈ primes680, (p : ℝ) :=
      prod_div_distrib _ _
    _ = (productNumerator : ℝ) / productDenominator := by
      unfold productNumerator productDenominator
      push_cast
      rfl

lemma primeProduct_lower : (85467907101 : ℝ) / 1000000000000 ≤ primeProduct 680 := by
  have hd : 0 < productDenominator := by decide +kernel
  have hc : 85467907101 * productDenominator ≤ 1000000000000 * productNumerator := by
    decide +kernel
  rw [primeProduct_eq_ratio]
  apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hd)).mpr
  exact_mod_cast hc

lemma primeReciprocalSum_lower : (21439923141 : ℝ) / 10000000000 ≤ primeReciprocalSum 680 := by
  have hc : 21439923141 ≤ ∑ p ∈ primes680, (10000000000 / p) := by decide +kernel
  calc
    _ ≤ ((∑ p ∈ primes680, (10000000000 / p) : ℕ) : ℝ) / 10000000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hc) (by norm_num)
    _ = ∑ p ∈ primes680, (((10000000000 / p : ℕ) : ℝ) / 10000000000) := by
      rw [← sum_div]
      push_cast
      rfl
    _ ≤ primeReciprocalSum 680 := by
      unfold primeReciprocalSum
      norm_num only [Nat.floor_ofNat]
      rw [primes680_eq]
      apply sum_le_sum
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primes680_prime hp).pos
      apply (div_le_div_iff₀ (by norm_num) hp0).mpr
      have h := Nat.div_mul_le_self 10000000000 p
      exact_mod_cast h

lemma log_primeProduct_lower : -(245961433 : ℝ) / 100000000 ≤ log (primeProduct 680) := by
  have hl := (log_bounds_scaled (1000000000000 / 85467907101) 3 7 2 (245961433 / 100000000)
    (by norm_num) (by norm_num [logSeries, sum_range_succ])
    (by norm_num [logSeries, sum_range_succ])).2
  have he : log ((85467907101 : ℝ) / 1000000000000) =
      -log (1000000000000 / 85467907101) := by
    rw [← log_inv]
    congr 1
    norm_num
  have hm := log_le_log (by norm_num : (0 : ℝ) < 85467907101 / 1000000000000) primeProduct_lower
  rw [he] at hm
  linarith

lemma seriesConstant_gt_numeric : (653 : ℝ) / 2500 < seriesConstant := by
  have h := seriesConstant_lower 340 (by norm_num)
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at h
  have hg := euler_gt_numeric
  have hp := log_primeProduct_lower
  have hs := primeReciprocalSum_lower
  norm_num at h
  linarith

end RS1962Constant
