/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import SharedCalculus
import IEANTN.Nodes.DudekPlattNumerics.v5.Conclusions
import IEANTN.Nodes.MT.v2.Conclusions
import IEANTN.Nodes.Trudgian2016.v1.Conclusions

/-!
# Solution: `DudekPlattNumerics.v5`

Proves both conclusions of `DudekPlattNumerics.v5` for Issue #63:
1. `DudekPlattNumerics.v5.challenge_pi_two_sided_route_a`: from `Trudgian2016.v1.theorem_1_theta`
   (`R = 6.455`), proves `mₐ = −3101`, `Mₐ = 3341` for all `x > exp(9656.8)`.
2. `DudekPlattNumerics.v5.challenge_pi_two_sided_footnote_9392`: from `MT.v2.corollary_1`
   (`R = 6.315`), proves `mₐ = −3014.55`, `Mₐ = 3254.65` for all `x > exp(9392)`.
-/

namespace DudekPlattNumericsV5Sol

open Real Finset IEANTN DudekPlattShared

/-! ## Route A (`R = 6.455`, `xₐ = exp(9656.8)`) -/

private theorem f_R_A_U_lt : f_R (1291 / 200) (96568 / 10) < 3220 := by
  have hbracket : (96568 / 10 : ℝ) / (1291 / 200) = 1931360 / 1291 := by norm_num
  have hXlo : (38.67839 : ℝ) < Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200)) := by
    rw [hbracket, Real.lt_sqrt (by norm_num)]; norm_num
  have hXhi : Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200)) < 38.6784 := by
    rw [hbracket, Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtXub : Real.sqrt (Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) < 6.2192 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [hXhi]
  have hf : (1.97070234 : ℝ) ≤ (∑ i ∈ range 12, (0.67839 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.97070234 : ℝ) ≤ Real.exp (0.67839 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 38 * 1.97070234 ≤ Real.exp (38.67839 : ℝ) := by
    have h0 := exp_ge_of_split 38 (0.67839 : ℝ) 2.71828182 1.97070234
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    have hnum : ((38 : ℕ) : ℝ) + (0.67839 : ℝ) = (38.67839 : ℝ) := by norm_num
    rwa [hnum] at h0
  have hexp_ub : Real.exp (-Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) ≤
      1 / ((2.71828182 : ℝ) ^ 38 * 1.97070234) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (hsplit.trans (Real.exp_le_exp.mpr hXlo.le))
  unfold f_R
  have step1 : C_trudgian * Real.sqrt (Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.2192 :=
    mul_le_mul C_trudgian_lt.le hsqrtXub.le (Real.sqrt_nonneg _) (by norm_num)
  have step2 : C_trudgian * Real.sqrt (Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) *
      Real.exp (-Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.2192 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.97070234)) :=
    mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by norm_num)
  have step3 : C_trudgian * Real.sqrt (Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) *
      Real.exp (-Real.sqrt ((96568 / 10 : ℝ) / (1291 / 200))) * (96568 / 10 : ℝ) ^ 5 ≤
      (387031 / 1000000 : ℝ) * 6.2192 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.97070234)) *
        (96568 / 10 : ℝ) ^ 5 :=
    mul_le_mul_of_nonneg_right step2 (by positivity)
  have hfin : ((387031 / 1000000 : ℝ) * 6.2192 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.97070234)) *
      (96568 / 10 : ℝ) ^ 5 : ℝ) < 3220 := by norm_num
  linarith [step3, hfin]

private theorem f_R_A_bU_lt : f_R (1291 / 200) ((99 / 100 : ℝ) * (96568 / 10)) < 3750 := by
  have hbracket : ((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200) = 19120464 / 12910 := by norm_num
  have hXlo : (38.48452 : ℝ) < Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200)) := by
    rw [hbracket, Real.lt_sqrt (by norm_num)]; norm_num
  have hXhi : Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200)) < 38.48453 := by
    rw [hbracket, Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtXub : Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) < 6.2036 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [hXhi]
  have hf : (1.62339559 : ℝ) ≤ (∑ i ∈ range 12, (0.48452 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.62339559 : ℝ) ≤ Real.exp (0.48452 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 38 * 1.62339559 ≤ Real.exp (38.48452 : ℝ) := by
    have h0 := exp_ge_of_split 38 (0.48452 : ℝ) 2.71828182 1.62339559
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    have hnum : ((38 : ℕ) : ℝ) + (0.48452 : ℝ) = (38.48452 : ℝ) := by norm_num
    rwa [hnum] at h0
  have hexp_ub : Real.exp (-Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) ≤
      1 / ((2.71828182 : ℝ) ^ 38 * 1.62339559) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (hsplit.trans (Real.exp_le_exp.mpr hXlo.le))
  unfold f_R
  have step1 : C_trudgian * Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.2036 :=
    mul_le_mul C_trudgian_lt.le hsqrtXub.le (Real.sqrt_nonneg _) (by norm_num)
  have step2 : C_trudgian * Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) *
      Real.exp (-Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.2036 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.62339559)) :=
    mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by norm_num)
  have step3 : C_trudgian * Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) *
      Real.exp (-Real.sqrt (((99 / 100 : ℝ) * (96568 / 10)) / (1291 / 200))) *
      ((99 / 100 : ℝ) * (96568 / 10)) ^ 5 ≤
      (387031 / 1000000 : ℝ) * 6.2036 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.62339559)) *
        ((99 / 100 : ℝ) * (96568 / 10)) ^ 5 :=
    mul_le_mul_of_nonneg_right step2 (by positivity)
  have hfin : ((387031 / 1000000 : ℝ) * 6.2036 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.62339559)) *
      ((99 / 100 : ℝ) * (96568 / 10)) ^ 5 : ℝ) < 3750 := by norm_num
  linarith [step3, hfin]

private theorem hD_A {L : ℝ} (hL : 96568 / 10 ≤ L) :
    4 * L ^ 6 * Real.exp (-(1 - (99 / 100 : ℝ)) * L) + 3750 / ((99 / 100 : ℝ) ^ 7 * L) < 1 / 2 := by
  have h1 : L ^ 6 * Real.exp (-(1 / 100 : ℝ) * L) ≤
      (96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 / 100 : ℝ) * (96568 / 10)) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have h2 : Real.exp (-(1 / 100 : ℝ) * (96568 / 10)) ≤ 1 / 2 ^ (96 : ℕ) := by
    calc Real.exp (-(1 / 100 : ℝ) * (96568 / 10))
        ≤ Real.exp (-(96 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (96 : ℕ) := exp_neg_nat_le 96
  have hearly : 4 * L ^ 6 * Real.exp (-(1 - (99 / 100 : ℝ)) * L) ≤
      4 * (96568 / 10 : ℝ) ^ 6 / 2 ^ (96 : ℕ) := by
    have e1 : Real.exp (-(1 - (99 / 100 : ℝ)) * L) = Real.exp (-(1 / 100 : ℝ) * L) := by
      congr 1; ring
    rw [e1]
    calc 4 * L ^ 6 * Real.exp (-(1 / 100 : ℝ) * L)
        = 4 * (L ^ 6 * Real.exp (-(1 / 100 : ℝ) * L)) := by ring
      _ ≤ 4 * ((96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 / 100 : ℝ) * (96568 / 10))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * ((96568 / 10 : ℝ) ^ 6 * (1 / 2 ^ (96 : ℕ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
      _ = 4 * (96568 / 10 : ℝ) ^ 6 / 2 ^ (96 : ℕ) := by ring
  have hlate : 3750 / ((99 / 100 : ℝ) ^ 7 * L) ≤ 3750 / ((99 / 100 : ℝ) ^ 7 * (96568 / 10)) := by
    gcongr
  have hfin : (4 * (96568 / 10 : ℝ) ^ 6 / 2 ^ (96 : ℕ) +
      3750 / ((99 / 100 : ℝ) ^ 7 * (96568 / 10)) : ℝ) < 1 / 2 := by norm_num
  linarith [hearly, hlate, hfin]

private theorem hI7_A {L : ℝ} (hL : 96568 / 10 ≤ L) :
    720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) < 1 / 10 := by
  have h1 : (1 : ℝ) / L ≤ 1 / (96568 / 10) := one_div_le_one_div_of_le (by norm_num) hL
  have h4 : (256 : ℝ) / L ^ 2 ≤ 256 / (96568 / 10) ^ 2 := by gcongr
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith [hlog2_gt]
  have h3 : (1 : ℝ) / Real.log 2 ^ 8 ≤ (3 / 2 : ℝ) ^ 8 := by
    rw [show (1 : ℝ) / Real.log 2 ^ 8 = (1 / Real.log 2) ^ 8 by rw [div_pow]; ring]
    exact pow_le_pow_left₀ (by positivity) inv_log2_lt.le 8
  have hb1 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤
      (96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * (96568 / 10)) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have hb2 : Real.exp (-(1 / 2 : ℝ) * (96568 / 10)) ≤ 1 / 2 ^ (120 : ℕ) := by
    calc Real.exp (-(1 / 2 : ℝ) * (96568 / 10))
        ≤ Real.exp (-(120 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (120 : ℕ) := exp_neg_nat_le 120
  have hb4 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤ (96568 / 10 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by
    calc L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L)
        ≤ (96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * (96568 / 10)) := hb1
      _ ≤ (96568 / 10 : ℝ) ^ 6 * (1 / 2 ^ (120 : ℕ)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = (96568 / 10 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by ring
  have hnegl : L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 ≤ 1 / 10 ^ 9 := by
    have e1 : Real.exp (-L / 2) = Real.exp (-(1 / 2 : ℝ) * L) := by congr 1; ring
    rw [e1, div_eq_mul_one_div]
    have hmul := mul_le_mul hb4 h3 (by positivity) (by positivity)
    have hnum : (((96568 / 10 : ℝ) ^ 6 / 2 ^ (120 : ℕ)) * (3 / 2 : ℝ) ^ 8 : ℝ) < 1 / 10 ^ 9 := by
      norm_num
    linarith
  have heq : 720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) =
      720 * (1 / L) + 720 * 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8) +
      720 * 7 * (256 / L ^ 2) := by ring
  rw [heq]
  have hcalc : (720 : ℝ) * (1 / (96568 / 10)) + 720 * 7 * (1 / 10 ^ 9) +
      720 * 7 * (256 / (96568 / 10) ^ 2) < 1 / 10 := by norm_num
  nlinarith [h1, h4, hnegl, hcalc]

private theorem hA_A {L : ℝ} (hL : 96568 / 10 ≤ L) :
    2 * A * L ^ 6 * Real.exp (-L) < 1 / 1000 := by
  have h1 : L ^ 6 * Real.exp (-(1 : ℝ) * L) ≤
      (96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * (96568 / 10)) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have he : Real.exp (-(1 : ℝ) * L) = Real.exp (-L) := by congr 1; ring
  rw [he] at h1
  have h2 : Real.exp (-(1 : ℝ) * (96568 / 10)) ≤ 1 / 2 ^ (200 : ℕ) := by
    calc Real.exp (-(1 : ℝ) * (96568 / 10))
        ≤ Real.exp (-(200 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (200 : ℕ) := exp_neg_nat_le 200
  have hstep : 2 * A * (L ^ 6 * Real.exp (-L)) ≤
      2 * 1600 * ((96568 / 10 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by
    have hAnn := A_nonneg
    calc 2 * A * (L ^ 6 * Real.exp (-L))
        ≤ 2 * A * ((96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * (96568 / 10))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * 1600 * ((96568 / 10 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * (96568 / 10))) := by
          gcongr; exact A_lt.le
      _ ≤ 2 * 1600 * ((96568 / 10 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by gcongr
  have hfin : (2 * 1600 * ((96568 / 10 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) : ℝ) < 1 / 1000 := by
    norm_num
  nlinarith [hstep, hfin]

/-! ## Route B1 (`R = 6.315`, `xₐ = exp(9392)`) -/

private theorem f_R_B1_U_lt : f_R (1263 / 200) 9392 < 31341 / 10 := by
  have hbracket : (9392 : ℝ) / (1263 / 200) = 1878400 / 1263 := by norm_num
  have hXlo : (38.56491 : ℝ) < Real.sqrt ((9392 : ℝ) / (1263 / 200)) := by
    rw [hbracket, Real.lt_sqrt (by norm_num)]; norm_num
  have hXhi : Real.sqrt ((9392 : ℝ) / (1263 / 200)) < 38.56492 := by
    rw [hbracket, Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtXub : Real.sqrt (Real.sqrt ((9392 : ℝ) / (1263 / 200))) < 6.21007 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [hXhi]
  have hf : (1.75928943 : ℝ) ≤ (∑ i ∈ range 12, (0.56491 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.75928943 : ℝ) ≤ Real.exp (0.56491 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 38 * 1.75928943 ≤ Real.exp (38.56491 : ℝ) := by
    have h0 := exp_ge_of_split 38 (0.56491 : ℝ) 2.71828182 1.75928943
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    have hnum : ((38 : ℕ) : ℝ) + (0.56491 : ℝ) = (38.56491 : ℝ) := by norm_num
    rwa [hnum] at h0
  have hexp_ub : Real.exp (-Real.sqrt ((9392 : ℝ) / (1263 / 200))) ≤
      1 / ((2.71828182 : ℝ) ^ 38 * 1.75928943) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (hsplit.trans (Real.exp_le_exp.mpr hXlo.le))
  unfold f_R
  have step1 : C_trudgian * Real.sqrt (Real.sqrt ((9392 : ℝ) / (1263 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.21007 :=
    mul_le_mul C_trudgian_lt.le hsqrtXub.le (Real.sqrt_nonneg _) (by norm_num)
  have step2 : C_trudgian * Real.sqrt (Real.sqrt ((9392 : ℝ) / (1263 / 200))) *
      Real.exp (-Real.sqrt ((9392 : ℝ) / (1263 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.21007 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.75928943)) :=
    mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by norm_num)
  have step3 : C_trudgian * Real.sqrt (Real.sqrt ((9392 : ℝ) / (1263 / 200))) *
      Real.exp (-Real.sqrt ((9392 : ℝ) / (1263 / 200))) * (9392 : ℝ) ^ 5 ≤
      (387031 / 1000000 : ℝ) * 6.21007 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.75928943)) *
        (9392 : ℝ) ^ 5 :=
    mul_le_mul_of_nonneg_right step2 (by positivity)
  have hfin : ((387031 / 1000000 : ℝ) * 6.21007 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.75928943)) *
      (9392 : ℝ) ^ 5 : ℝ) < 31341 / 10 := by norm_num
  linarith [step3, hfin]

private theorem f_R_B1_bU_lt : f_R (1263 / 200) ((99 / 100 : ℝ) * 9392) < 3620 := by
  have hbracket : ((99 / 100 : ℝ) * 9392) / (1263 / 200) = 1859616 / 1263 := by norm_num
  have hXlo : (38.3716 : ℝ) < Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200)) := by
    rw [hbracket, Real.lt_sqrt (by norm_num)]; norm_num
  have hXhi : Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200)) < 38.37161 := by
    rw [hbracket, Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtXub : Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) < 6.19449 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [hXhi]
  have hf : (1.45005284 : ℝ) ≤ (∑ i ∈ range 12, (0.3716 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.45005284 : ℝ) ≤ Real.exp (0.3716 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 38 * 1.45005284 ≤ Real.exp (38.3716 : ℝ) := by
    have h0 := exp_ge_of_split 38 (0.3716 : ℝ) 2.71828182 1.45005284
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    have hnum : ((38 : ℕ) : ℝ) + (0.3716 : ℝ) = (38.3716 : ℝ) := by norm_num
    rwa [hnum] at h0
  have hexp_ub : Real.exp (-Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) ≤
      1 / ((2.71828182 : ℝ) ^ 38 * 1.45005284) := by
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (hsplit.trans (Real.exp_le_exp.mpr hXlo.le))
  unfold f_R
  have step1 : C_trudgian * Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.19449 :=
    mul_le_mul C_trudgian_lt.le hsqrtXub.le (Real.sqrt_nonneg _) (by norm_num)
  have step2 : C_trudgian * Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) *
      Real.exp (-Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) ≤
      (387031 / 1000000 : ℝ) * 6.19449 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.45005284)) :=
    mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by norm_num)
  have step3 : C_trudgian * Real.sqrt (Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) *
      Real.exp (-Real.sqrt (((99 / 100 : ℝ) * 9392) / (1263 / 200))) *
      ((99 / 100 : ℝ) * 9392) ^ 5 ≤
      (387031 / 1000000 : ℝ) * 6.19449 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.45005284)) *
        ((99 / 100 : ℝ) * 9392) ^ 5 :=
    mul_le_mul_of_nonneg_right step2 (by positivity)
  have hfin : ((387031 / 1000000 : ℝ) * 6.19449 * (1 / ((2.71828182 : ℝ) ^ 38 * 1.45005284)) *
      ((99 / 100 : ℝ) * 9392) ^ 5 : ℝ) < 3620 := by norm_num
  linarith [step3, hfin]

private theorem hD_B1 {L : ℝ} (hL : 9392 ≤ L) :
    4 * L ^ 6 * Real.exp (-(1 - (99 / 100 : ℝ)) * L) + 3620 / ((99 / 100 : ℝ) ^ 7 * L) <
      42 / 100 := by
  have h1 : L ^ 6 * Real.exp (-(1 / 100 : ℝ) * L) ≤
      (9392 : ℝ) ^ 6 * Real.exp (-(1 / 100 : ℝ) * 9392) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have h2 : Real.exp (-(1 / 100 : ℝ) * (9392 : ℝ)) ≤ 1 / 2 ^ (93 : ℕ) := by
    calc Real.exp (-(1 / 100 : ℝ) * (9392 : ℝ))
        ≤ Real.exp (-(93 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (93 : ℕ) := exp_neg_nat_le 93
  have hearly : 4 * L ^ 6 * Real.exp (-(1 - (99 / 100 : ℝ)) * L) ≤
      4 * (9392 : ℝ) ^ 6 / 2 ^ (93 : ℕ) := by
    have e1 : Real.exp (-(1 - (99 / 100 : ℝ)) * L) = Real.exp (-(1 / 100 : ℝ) * L) := by
      congr 1; ring
    rw [e1]
    calc 4 * L ^ 6 * Real.exp (-(1 / 100 : ℝ) * L)
        = 4 * (L ^ 6 * Real.exp (-(1 / 100 : ℝ) * L)) := by ring
      _ ≤ 4 * ((9392 : ℝ) ^ 6 * Real.exp (-(1 / 100 : ℝ) * 9392)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * ((9392 : ℝ) ^ 6 * (1 / 2 ^ (93 : ℕ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
      _ = 4 * (9392 : ℝ) ^ 6 / 2 ^ (93 : ℕ) := by ring
  have hlate : 3620 / ((99 / 100 : ℝ) ^ 7 * L) ≤ 3620 / ((99 / 100 : ℝ) ^ 7 * 9392) := by
    gcongr
  have hfin : (4 * (9392 : ℝ) ^ 6 / 2 ^ (93 : ℕ) +
      3620 / ((99 / 100 : ℝ) ^ 7 * 9392) : ℝ) < 42 / 100 := by norm_num
  linarith [hearly, hlate, hfin]

private theorem hI7_B1 {L : ℝ} (hL : 9392 ≤ L) :
    720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) <
      95 / 1000 := by
  have h1 : (1 : ℝ) / L ≤ 1 / 9392 := one_div_le_one_div_of_le (by norm_num) hL
  have h4 : (256 : ℝ) / L ^ 2 ≤ 256 / 9392 ^ 2 := by gcongr
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith [hlog2_gt]
  have h3 : (1 : ℝ) / Real.log 2 ^ 8 ≤ (3 / 2 : ℝ) ^ 8 := by
    rw [show (1 : ℝ) / Real.log 2 ^ 8 = (1 / Real.log 2) ^ 8 by rw [div_pow]; ring]
    exact pow_le_pow_left₀ (by positivity) inv_log2_lt.le 8
  have hb1 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤
      (9392 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * 9392) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have hb2 : Real.exp (-(1 / 2 : ℝ) * (9392 : ℝ)) ≤ 1 / 2 ^ (120 : ℕ) := by
    calc Real.exp (-(1 / 2 : ℝ) * (9392 : ℝ))
        ≤ Real.exp (-(120 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (120 : ℕ) := exp_neg_nat_le 120
  have hb4 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤ (9392 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by
    calc L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L)
        ≤ (9392 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * 9392) := hb1
      _ ≤ (9392 : ℝ) ^ 6 * (1 / 2 ^ (120 : ℕ)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = (9392 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by ring
  have hnegl : L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 ≤ 1 / 10 ^ 9 := by
    have e1 : Real.exp (-L / 2) = Real.exp (-(1 / 2 : ℝ) * L) := by congr 1; ring
    rw [e1, div_eq_mul_one_div]
    have hmul := mul_le_mul hb4 h3 (by positivity) (by positivity)
    have hnum : (((9392 : ℝ) ^ 6 / 2 ^ (120 : ℕ)) * (3 / 2 : ℝ) ^ 8 : ℝ) < 1 / 10 ^ 9 := by
      norm_num
    linarith
  have heq : 720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) =
      720 * (1 / L) + 720 * 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8) +
      720 * 7 * (256 / L ^ 2) := by ring
  rw [heq]
  have hcalc : (720 : ℝ) * (1 / 9392) + 720 * 7 * (1 / 10 ^ 9) +
      720 * 7 * (256 / 9392 ^ 2) < 95 / 1000 := by norm_num
  nlinarith [h1, h4, hnegl, hcalc]

private theorem hA_B1 {L : ℝ} (hL : 9392 ≤ L) :
    2 * A * L ^ 6 * Real.exp (-L) < 1 / 1000 := by
  have h1 : L ^ 6 * Real.exp (-(1 : ℝ) * L) ≤
      (9392 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 9392) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have he : Real.exp (-(1 : ℝ) * L) = Real.exp (-L) := by congr 1; ring
  rw [he] at h1
  have h2 : Real.exp (-(1 : ℝ) * (9392 : ℝ)) ≤ 1 / 2 ^ (200 : ℕ) := by
    calc Real.exp (-(1 : ℝ) * (9392 : ℝ))
        ≤ Real.exp (-(200 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (200 : ℕ) := exp_neg_nat_le 200
  have hstep : 2 * A * (L ^ 6 * Real.exp (-L)) ≤
      2 * 1600 * ((9392 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by
    have hAnn := A_nonneg
    calc 2 * A * (L ^ 6 * Real.exp (-L))
        ≤ 2 * A * ((9392 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 9392)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * 1600 * ((9392 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 9392)) := by
          gcongr; exact A_lt.le
      _ ≤ 2 * 1600 * ((9392 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by gcongr
  have hfin : (2 * 1600 * ((9392 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) : ℝ) < 1 / 1000 := by
    norm_num
  nlinarith [hstep, hfin]

end DudekPlattNumericsV5Sol

theorem DudekPlattNumerics.v5.challenge_pi_two_sided_route_a
    (trudgian2016_v1_theorem_1_theta : Trudgian2016.v1.theorem_1_theta) :
    DudekPlattNumerics.v5.pi_two_sided_route_a := by
  intro x hx
  have h9656 : (9656.8 : ℝ) = 96568 / 10 := by norm_num
  rw [h9656] at hx
  have hL : (96568 / 10 : ℝ) < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) hx; simpa using this
  have hx149 : (149 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (96568 / 10 : ℝ)]
  have hpoint : |DudekPlattShared.thetaError x| ≤ 3220 * x / Real.log x ^ 5 :=
    DudekPlattShared.theta_bound_of_classical (by norm_num) trudgian2016_v1_theorem_1_theta
      (by norm_num) hx149 hL.le DudekPlattNumericsV5Sol.f_R_A_U_lt.le
  have htail : ∀ t : ℝ, Real.exp ((99 / 100 : ℝ) * Real.log x) ≤ t →
      |DudekPlattShared.thetaError t| ≤ 3750 * t / Real.log t ^ 5 := by
    intro t ht
    have htu : (99 / 100 : ℝ) * (96568 / 10) ≤ Real.log t := by
      have h1 := Real.log_le_log (Real.exp_pos _) ht
      rw [Real.log_exp] at h1
      nlinarith
    have ht149 : (149 : ℝ) ≤ t := by
      have h2 : (149 : ℝ) < Real.exp ((99 / 100 : ℝ) * (96568 / 10)) := by
        linarith [Real.add_one_le_exp ((99 / 100 : ℝ) * (96568 / 10))]
      have h3 : Real.exp ((99 / 100 : ℝ) * (96568 / 10)) ≤
          Real.exp ((99 / 100 : ℝ) * Real.log x) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    exact DudekPlattShared.theta_bound_of_classical (by norm_num) trudgian2016_v1_theorem_1_theta
      (by norm_num) ht149 htu DudekPlattNumericsV5Sol.f_R_A_bU_lt.le
  have hres := DudekPlattShared.pi_two_sided_from_theta_certs
    (U := 96568 / 10) (b := 99 / 100) (aBound := 3220) (K := 3750)
    (D_ub := 1 / 2) (I7_ub := 1 / 10) (A_ub := 1 / 1000) (m_val := -3101) (M_val := 3341)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    hpoint htail (DudekPlattNumericsV5Sol.hD_A hL.le) (DudekPlattNumericsV5Sol.hI7_A hL.le)
    (DudekPlattNumericsV5Sol.hA_A hL.le) (by norm_num) (by norm_num)
  simp only [IEANTN.margin, pow_zero, one_mul]
  have e1 : DudekPlattNumerics.v5.mainTerm x - 3101 * (x / Real.log x ^ (6 : ℕ)) =
      DudekPlattShared.S5 x + (-3101) * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlattNumerics.v5.mainTerm, DudekPlattShared.S5]; ring
  have e2 : DudekPlattNumerics.v5.mainTerm x + 3341 * (x / Real.log x ^ (6 : ℕ)) =
      DudekPlattShared.S5 x + 3341 * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlattNumerics.v5.mainTerm, DudekPlattShared.S5]
  rw [e1, e2]; exact hres

theorem DudekPlattNumerics.v5.challenge_pi_two_sided_footnote_9392
    (mt_v2_corollary_1 : MT.v2.corollary_1) :
    DudekPlattNumerics.v5.pi_two_sided_footnote_9392 := by
  intro x hx
  have hL : (9392 : ℝ) < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) hx; simpa using this
  have hx149 : (149 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (9392 : ℝ)]
  have hpoint : |DudekPlattShared.thetaError x| ≤ (31341 / 10) * x / Real.log x ^ 5 :=
    DudekPlattShared.theta_bound_of_classical (by norm_num) mt_v2_corollary_1
      (by norm_num) hx149 hL.le DudekPlattNumericsV5Sol.f_R_B1_U_lt.le
  have htail : ∀ t : ℝ, Real.exp ((99 / 100 : ℝ) * Real.log x) ≤ t →
      |DudekPlattShared.thetaError t| ≤ 3620 * t / Real.log t ^ 5 := by
    intro t ht
    have htu : (99 / 100 : ℝ) * 9392 ≤ Real.log t := by
      have h1 := Real.log_le_log (Real.exp_pos _) ht
      rw [Real.log_exp] at h1
      nlinarith
    have ht149 : (149 : ℝ) ≤ t := by
      have h2 : (149 : ℝ) < Real.exp ((99 / 100 : ℝ) * 9392) := by
        linarith [Real.add_one_le_exp ((99 / 100 : ℝ) * 9392)]
      have h3 : Real.exp ((99 / 100 : ℝ) * 9392) ≤
          Real.exp ((99 / 100 : ℝ) * Real.log x) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    exact DudekPlattShared.theta_bound_of_classical (by norm_num) mt_v2_corollary_1
      (by norm_num) ht149 htu DudekPlattNumericsV5Sol.f_R_B1_bU_lt.le
  have hres := DudekPlattShared.pi_two_sided_from_theta_certs
    (U := 9392) (b := 99 / 100) (aBound := 31341 / 10) (K := 3620)
    (D_ub := 42 / 100) (I7_ub := 95 / 1000) (A_ub := 1 / 1000)
    (m_val := -60291 / 20) (M_val := 65093 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    hpoint htail (DudekPlattNumericsV5Sol.hD_B1 hL.le) (DudekPlattNumericsV5Sol.hI7_B1 hL.le)
    (DudekPlattNumericsV5Sol.hA_B1 hL.le) (by norm_num) (by norm_num)
  simp only [IEANTN.margin, pow_zero, one_mul]
  have e1 : DudekPlattNumerics.v5.mainTerm x - 3014.55 * (x / Real.log x ^ (6 : ℕ)) =
      DudekPlattShared.S5 x + (-60291 / 20) * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlattNumerics.v5.mainTerm, DudekPlattShared.S5]; ring
  have e2 : DudekPlattNumerics.v5.mainTerm x + 3254.65 * (x / Real.log x ^ (6 : ℕ)) =
      DudekPlattShared.S5 x + (65093 / 20) * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlattNumerics.v5.mainTerm, DudekPlattShared.S5]; ring
  rw [e1, e2]; exact hres
