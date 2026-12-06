/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import ConstantNumerics
import InverseNumerics
open Real Finset
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1
namespace RSMiddle
open RS1962Constant
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
lemma truncation_upper (hS : correction_summable) :
    seriesConstant ≤ eulerMascheroniConstant+log (primeProduct 680)+primeReciprocalSum 680 := by
  have hs := Summable.sum_le_tsum (range 681)
    (fun n _ => neg_nonneg.mpr (primeCorrection_nonpos n)) hS.neg
  rw [sum_neg_distrib, tsum_neg] at hs
  rw [show 681 = 680+1 from rfl, finite_correction_eq] at hs
  norm_num only [Nat.cast_ofNat] at hs
  unfold seriesConstant
  linarith
lemma product_upper : primeProduct 680 ≤ (85467907102:ℝ)/1000000000000 := by
  have hd : 0 < productDenominator := by decide +kernel
  have hc : 1000000000000*productNumerator ≤ 85467907102*productDenominator := by
    decide +kernel
  rw [primeProduct_eq_ratio]
  apply (div_le_div_iff₀ (by exact_mod_cast hd) (by norm_num)).mpr
  exact_mod_cast hc
lemma reciprocal_upper : primeReciprocalSum 680 ≤ (214399233:ℝ)/100000000 := by
  have hc : (∑ p ∈ primes680, (10000000000/p+1)) ≤ 21439923300 := by decide +kernel
  calc
    primeReciprocalSum 680 ≤ ∑ p ∈ primes680, ((10000000000/p+1:ℕ):ℝ)/10000000000 := by
      simp only [primeReciprocalSum,Nat.floor_ofNat,primes680_eq]
      apply sum_le_sum
      intro p hp
      have hp0 := (mem_primes680_prime hp).pos
      have hpR : (0:ℝ)<p := by exact_mod_cast hp0
      apply (div_le_div_iff₀ hpR (by norm_num)).mpr
      have hb : 10000000000 < (10000000000/p+1)*p :=
        (Nat.div_lt_iff_lt_mul hp0).mp (Nat.lt_succ_self _)
      exact_mod_cast hb.le
    _ = ((∑ p ∈ primes680, (10000000000/p+1):ℕ):ℝ)/10000000000 := by
      rw [← sum_div]; push_cast; rfl
    _ ≤ (214399233:ℝ)/100000000 := by
      have h : ((∑ p ∈ primes680, (10000000000/p+1):ℕ):ℝ) ≤ 21439923300 := by exact_mod_cast hc
      linarith
lemma log_product_upper : log (primeProduct 680) ≤ -(245961432:ℝ)/100000000 := by
  have hl := ZeroInverseSquare.log_lower_scaled (1000000000000/85467907102) 3 7
    (245961432/100000000) (by norm_num)
    (by norm_num [ZeroInverseSquare.logSeries,sum_range_succ])
  have hm := log_le_log (by
    have := primeProduct_lower
    linarith : 0 < primeProduct 680) product_upper
  have he : log ((85467907102:ℝ)/1000000000000) =
      -log ((1000000000000:ℝ)/85467907102) := by
    rw [← log_inv]; congr 1; norm_num
  rw [he] at hm
  linarith
lemma series_constant_lt_2617 (hS : correction_summable) :
    seriesConstant < (2617:ℝ)/10000 := by
  have hu := truncation_upper hS
  linarith [log_product_upper,reciprocal_upper,ZeroInverseSquare.euler_upper_numeric]
#print axioms series_constant_lt_2617
end RSMiddle
