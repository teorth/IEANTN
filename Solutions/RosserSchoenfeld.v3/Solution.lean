/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.MTY.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld.v3.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Solution: `RosserSchoenfeld.v3`

Proves `RosserSchoenfeld.v3.challenge_zero_free_region` from
`ZetaZeroLocations.v1.located_0_1000` and `MTY.v1.classical_zero_free_region`.
-/

namespace RosserSchoenfeldV3Solution

open IEANTN Real

/-- Elementary upper bound `exp x < 21 / 17` at `x = 21 / 100`. -/
private lemma exp_21_div_100_lt : Real.exp (21 / 100 : ℝ) < 21 / 17 := by
  have h := Real.exp_bound (x := (21 / 100 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hle : Real.exp (21 / 100 : ℝ) ≤
      (0 + (21 / 100 : ℝ) ^ 0 / Nat.factorial 0 + (21 / 100 : ℝ) ^ 1 / Nat.factorial 1 +
        (21 / 100 : ℝ) ^ 2 / Nat.factorial 2 + (21 / 100 : ℝ) ^ 3 / Nat.factorial 3) +
        |(21 / 100 : ℝ)| ^ 4 * ((Nat.succ 4 : ℝ) / (Nat.factorial 4 * 4)) := by
    have habs := (abs_sub_le_iff.mp h).1
    linarith
  norm_num [Nat.factorial] at hle
  linarith

/-- For `t ≥ 21`, `2 < 9.645908801 * log (t / 17)`. -/
private lemma two_lt_R_mul_log_div_17 {t : ℝ} (ht : 21 ≤ t) :
    (2 : ℝ) < 9.645908801 * Real.log (t / 17) := by
  have hlog_ge : Real.log (21 / 17 : ℝ) ≤ Real.log (t / 17) :=
    Real.log_le_log (by norm_num) (by linarith)
  have h21_lt : (21 / 100 : ℝ) < Real.log (21 / 17 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_21_div_100_lt
  nlinarith

/-- For `t > 1000`, `5.558691 * log t ≤ 9.645908801 * log (t / 17)`. -/
private lemma mty_denom_le_rs_denom {t : ℝ} (ht : 1000 < t) :
    5.558691 * Real.log t ≤ 9.645908801 * Real.log (t / 17) := by
  have ht_pos : (0 : ℝ) < t := by linarith
  have hdiv : Real.log (t / 17) = Real.log t - Real.log 17 :=
    Real.log_div ht_pos.ne' (by norm_num)
  rw [hdiv]
  have hpow : (17 : ℝ) ^ (12 : ℕ) ≤ (1000 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog_pow : Real.log ((17 : ℝ) ^ (12 : ℕ)) ≤ Real.log ((1000 : ℝ) ^ (5 : ℕ)) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  push_cast at hlog_pow
  have hlog1000_le : Real.log 1000 ≤ Real.log t :=
    Real.log_le_log (by norm_num) ht.le
  have hlog17_pos : (0 : ℝ) < Real.log 17 := Real.log_pos (by norm_num)
  have hlog1000_pos : (0 : ℝ) < Real.log 1000 := Real.log_pos (by norm_num)
  nlinarith

end RosserSchoenfeldV3Solution

open RosserSchoenfeldV3Solution in
theorem RosserSchoenfeld.v3.challenge_zero_free_region
    (zetazerolocations_v1_located_0_1000 : ZetaZeroLocations.v1.located_0_1000)
    (mty_v1_classical_zero_free_region : MTY.v1.classical_zero_free_region) :
    RosserSchoenfeld.v3.zero_free_region := by
  intro σ t ht hσ
  by_cases ht1000 : t ≤ 1000
  · have hdenom : (2 : ℝ) < 9.645908801 * Real.log (t / 17) :=
      two_lt_R_mul_log_div_17 ht
    have hinv : 1 / (9.645908801 * Real.log (t / 17)) < 1 / 2 := by
      rw [one_div_lt_one_div (by linarith) (by norm_num)]
      exact hdenom
    have hσ_gt_half : (1 / 2 : ℝ) < σ := by linarith
    intro hz
    have hs_mem : (σ + t * Complex.I) ∈ IEANTN.zetaZeroesIn Set.univ (Set.Ioc 0 1000) := by
      refine ⟨trivial, ?_, hz⟩
      simp only [Set.mem_Ioc, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero]
      exact ⟨by linarith, ht1000⟩
    have hre := (zetazerolocations_v1_located_0_1000 _ hs_mem).1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero] at hre
    linarith
  · have ht1000' : 1000 < t := lt_of_not_ge ht1000
    have hmty_pos : (0 : ℝ) < 5.558691 * Real.log t :=
      mul_pos (by norm_num) (Real.log_pos (by linarith))
    have hden : 5.558691 * Real.log t ≤ 9.645908801 * Real.log (t / 17) :=
      mty_denom_le_rs_denom ht1000'
    have hinv : 1 / (9.645908801 * Real.log (t / 17)) ≤ 1 / (5.558691 * Real.log t) :=
      one_div_le_one_div_of_le hmty_pos hden
    have hσ_mty : 1 - 1 / (5.558691 * Real.log t) ≤ σ := by linarith
    exact mty_v1_classical_zero_free_region σ t (by linarith) hσ_mty
