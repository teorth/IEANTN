/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import SharedCalculus
import IEANTN.Nodes.DudekPlattNumerics.v2.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions

/-!
# Solution: `DudekPlattNumerics.v2`

Proves BOTH `DudekPlattNumerics.v2.challenge_pi_lower_pnt` and
`DudekPlattNumerics.v2.challenge_pi_upper_pnt` directly from `FKS2.v1.corollary_14` alone,
completely eliminating the refuted `BKLNW.v1.thm_1b_table` (Issue #369), `LeanCertTheta.v1`,
`Buthe2016.v1`, `PlattTrudgian.v1`, and `PrimeNumberTheoremAnd`.

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace DudekPlattNumericsV2Sol

open Real Finset IEANTN DudekPlattShared

private theorem hI7_ge3914 {L : ℝ} (hL : 3914 ≤ L) :
    720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) < 1 / 2 := by
  have h1 : (1 : ℝ) / L ≤ 1 / 3914 := one_div_le_one_div_of_le (by norm_num) hL
  have h4 : (256 : ℝ) / L ^ 2 ≤ 256 / 3914 ^ 2 := by gcongr
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith [hlog2_gt]
  have h3 : (1 : ℝ) / Real.log 2 ^ 8 ≤ (3 / 2 : ℝ) ^ 8 := by
    rw [show (1 : ℝ) / Real.log 2 ^ 8 = (1 / Real.log 2) ^ 8 by rw [div_pow]; ring]
    exact pow_le_pow_left₀ (by positivity) inv_log2_lt.le 8
  have hb1 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤
      (3914 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * 3914) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have hb2 : Real.exp (-(1 / 2 : ℝ) * (3914 : ℝ)) ≤ 1 / 2 ^ (120 : ℕ) := by
    calc Real.exp (-(1 / 2 : ℝ) * (3914 : ℝ))
        ≤ Real.exp (-(120 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (120 : ℕ) := exp_neg_nat_le 120
  have hb4 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤ (3914 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by
    calc L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L)
        ≤ (3914 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * 3914) := hb1
      _ ≤ (3914 : ℝ) ^ 6 * (1 / 2 ^ (120 : ℕ)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = (3914 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by ring
  have hnegl : L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 ≤ 1 / 10 ^ 9 := by
    have e1 : Real.exp (-L / 2) = Real.exp (-(1 / 2 : ℝ) * L) := by congr 1; ring
    rw [e1, div_eq_mul_one_div]
    have hmul := mul_le_mul hb4 h3 (by positivity) (by positivity)
    have hnum : (((3914 : ℝ) ^ 6 / 2 ^ (120 : ℕ)) * (3 / 2 : ℝ) ^ 8 : ℝ) < 1 / 10 ^ 9 := by
      norm_num
    linarith
  have heq : 720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) =
      720 * (1 / L) + 720 * 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8) +
      720 * 7 * (256 / L ^ 2) := by ring
  rw [heq]
  have hcalc : (720 : ℝ) * (1 / 3914) + 720 * 7 * (1 / 10 ^ 9) +
      720 * 7 * (256 / 3914 ^ 2) < 1 / 2 := by norm_num
  nlinarith [h1, h4, hnegl, hcalc]

private theorem fks2_cor14_theta_bound (h14 : FKS2.v1.corollary_14)
    {x u0 K : ℝ} (hu0 : 250 ≤ u0) (hx2 : 2 ≤ x) (hxu0 : u0 ≤ Real.log x)
    (hK : (121.0961 : ℝ) * (5.5666305 : ℝ) ^ 5 *
      Real.sqrt (u0 / 5.5666305) ^ 13 * Real.exp (-2 * Real.sqrt (u0 / 5.5666305)) ≤ K) :
    |thetaError x| ≤ K * x / Real.log x ^ 5 := by
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hRpos : (0 : ℝ) < 5.5666305 := by norm_num
  have hb := h14 x hx2
  unfold IEANTN.Eθ IEANTN.admissibleBound at hb
  rw [div_le_iff₀ hx0] at hb
  set v := Real.sqrt (Real.log x / 5.5666305)
  set v0 := Real.sqrt (u0 / 5.5666305)
  have hv0_ge : (13 / 2 : ℝ) ≤ v0 := by
    rw [Real.le_sqrt' (by norm_num : (0 : ℝ) < 13 / 2)]
    rw [le_div_iff₀ hRpos]; linarith
  have hv0_le : v0 ≤ v := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hxu0 hRpos.le)
  have hmono : v ^ 13 * Real.exp (-2 * v) ≤ v0 ^ 13 * Real.exp (-2 * v0) := by
    have hv0pos : 0 < v0 := by linarith
    have hc : ((13 : ℕ) : ℝ) / v0 ≤ (2 : ℝ) := by
      rw [div_le_iff₀ hv0pos]; norm_num; linarith
    exact poly_exp_decreasing 13 hv0pos hc hv0_le
  have hrpow32 : (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) = v ^ 3 := by
    rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have hrpow12 : (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2) = v := (Real.sqrt_eq_rpow _).symm
  have hL_eq : Real.log x = 5.5666305 * v ^ 2 := by
    have hv2 : v ^ 2 = Real.log x / 5.5666305 := Real.sq_sqrt (by positivity)
    rw [hv2]; field_simp
  have hrew : (121.0961 : ℝ) * (Real.log x / 5.5666305) ^ ((3 : ℝ) / 2) *
      Real.exp (-2 * (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2)) * x =
      (121.0961 * 5.5666305 ^ 5 * v ^ 13 * Real.exp (-2 * v)) * x / Real.log x ^ 5 := by
    rw [hrpow32, hrpow12]
    have hv0' : v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    rw [hL_eq]
    field_simp
  have hcoeff : 121.0961 * 5.5666305 ^ 5 * v ^ 13 * Real.exp (-2 * v) ≤ K := by
    have h1 : 121.0961 * 5.5666305 ^ 5 * v ^ 13 * Real.exp (-2 * v) ≤
        121.0961 * 5.5666305 ^ 5 * v0 ^ 13 * Real.exp (-2 * v0) := by
      calc 121.0961 * 5.5666305 ^ 5 * v ^ 13 * Real.exp (-2 * v)
          = (121.0961 * 5.5666305 ^ 5) * (v ^ 13 * Real.exp (-2 * v)) := by ring
        _ ≤ (121.0961 * 5.5666305 ^ 5) * (v0 ^ 13 * Real.exp (-2 * v0)) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 121.0961 * 5.5666305 ^ 5 * v0 ^ 13 * Real.exp (-2 * v0) := by ring
    exact le_trans h1 hK
  have hstep : (121.0961 * 5.5666305 ^ 5 * v ^ 13 * Real.exp (-2 * v)) * x / Real.log x ^ 5 ≤
      K * x / Real.log x ^ 5 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hx0.le) (by positivity)
  unfold thetaError
  linarith [hb, hrew ▸ hstep]

private theorem fks2_cor14_3914_le :
    (121.0961 : ℝ) * (5.5666305 : ℝ) ^ 5 *
      Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 13 *
      Real.exp (-2 * Real.sqrt ((3914 : ℝ) / 5.5666305)) ≤ 20 := by
  have hslo : (26.5163 : ℝ) < Real.sqrt ((3914 : ℝ) / 5.5666305) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : Real.sqrt ((3914 : ℝ) / 5.5666305) < 26.5164 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpow : (5.5666305 : ℝ) ^ 5 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 13 =
      (3914 : ℝ) ^ 5 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 3 := by
    have hsq : Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 2 = (3914 : ℝ) / 5.5666305 :=
      Real.sq_sqrt (by norm_num)
    calc (5.5666305 : ℝ) ^ 5 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 13
        = (5.5666305 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 2) ^ 5 *
            Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 3 := by ring
      _ = (3914 : ℝ) ^ 5 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 3 := by rw [hsq]; ring
  have hf : (1.03313720 : ℝ) ≤ (∑ i ∈ range 12, (0.0326 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.03313720 : ℝ) ≤ Real.exp (0.0326 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 53 * 1.03313720 ≤
      Real.exp (2 * Real.sqrt ((3914 : ℝ) / 5.5666305)) := by
    have h0 := exp_ge_of_split 53 (0.0326 : ℝ) 2.71828182 1.03313720
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    exact h0.trans (Real.exp_le_exp.mpr (by nlinarith [hslo]))
  have hexp_ub : Real.exp (-2 * Real.sqrt ((3914 : ℝ) / 5.5666305)) ≤
      1 / ((2.71828182 : ℝ) ^ 53 * 1.03313720) := by
    rw [show (-2 : ℝ) * Real.sqrt ((3914 : ℝ) / 5.5666305) =
        -(2 * Real.sqrt ((3914 : ℝ) / 5.5666305)) by ring, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hsplit
  have hrew : (121.0961 : ℝ) * (5.5666305 : ℝ) ^ 5 *
      Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 13 =
      121.0961 * ((3914 : ℝ) ^ 5 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 3) := by
    rw [mul_assoc, hpow]
  rw [hrew]
  have hcube : Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 3 ≤ (26.5164 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hshi.le 3
  have step1 : (121.0961 : ℝ) * ((3914 : ℝ) ^ 5 * Real.sqrt ((3914 : ℝ) / 5.5666305) ^ 3) ≤
      121.0961 * ((3914 : ℝ) ^ 5 * (26.5164 : ℝ) ^ 3) := by gcongr
  have step2 := mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by positivity)
  have hfin : ((121.0961 : ℝ) * ((3914 : ℝ) ^ 5 * (26.5164 : ℝ) ^ 3) *
      (1 / ((2.71828182 : ℝ) ^ 53 * 1.03313720)) : ℝ) ≤ 20 := by norm_num
  linarith [step2, hfin]

private theorem fks2_cor14_3914_b_le :
    (121.0961 : ℝ) * (5.5666305 : ℝ) ^ 5 *
      Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 13 *
      Real.exp (-2 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305)) ≤ 40 := by
  have hslo : (26.1156 : ℝ) < Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) < 26.1157 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpow : (5.5666305 : ℝ) ^ 5 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 13 =
      ((97 / 100 : ℝ) * 3914) ^ 5 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 3 := by
    have hsq : Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 2 =
        ((97 / 100 : ℝ) * 3914) / 5.5666305 := Real.sq_sqrt (by norm_num)
    calc (5.5666305 : ℝ) ^ 5 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 13
        = (5.5666305 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 2) ^ 5 *
            Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 3 := by ring
      _ = ((97 / 100 : ℝ) * 3914) ^ 5 *
            Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 3 := by rw [hsq]; ring
  have hf : (1.26011123 : ℝ) ≤ (∑ i ∈ range 12, (0.2312 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.26011123 : ℝ) ≤ Real.exp (0.2312 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 52 * 1.26011123 ≤
      Real.exp (2 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305)) := by
    have h0 := exp_ge_of_split 52 (0.2312 : ℝ) 2.71828182 1.26011123
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    exact h0.trans (Real.exp_le_exp.mpr (by nlinarith [hslo]))
  have hexp_ub : Real.exp (-2 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305)) ≤
      1 / ((2.71828182 : ℝ) ^ 52 * 1.26011123) := by
    rw [show (-2 : ℝ) * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) =
        -(2 * Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305)) by ring, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hsplit
  have hrew : (121.0961 : ℝ) * (5.5666305 : ℝ) ^ 5 *
      Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 13 =
      121.0961 * (((97 / 100 : ℝ) * 3914) ^ 5 *
        Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 3) := by
    rw [mul_assoc, hpow]
  rw [hrew]
  have hcube : Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 3 ≤ (26.1157 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hshi.le 3
  have step1 : (121.0961 : ℝ) * (((97 / 100 : ℝ) * 3914) ^ 5 *
      Real.sqrt (((97 / 100 : ℝ) * 3914) / 5.5666305) ^ 3) ≤
      121.0961 * (((97 / 100 : ℝ) * 3914) ^ 5 * (26.1157 : ℝ) ^ 3) := by gcongr
  have step2 := mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by positivity)
  have hfin : ((121.0961 : ℝ) * (((97 / 100 : ℝ) * 3914) ^ 5 * (26.1157 : ℝ) ^ 3) *
      (1 / ((2.71828182 : ℝ) ^ 52 * 1.26011123)) : ℝ) ≤ 40 := by norm_num
  linarith [step2, hfin]

private theorem hD_cor14 {L : ℝ} (hL : 3914 ≤ L) :
    4 * L ^ 6 * Real.exp (-(1 - (97 / 100 : ℝ)) * L) + 40 / ((97 / 100 : ℝ) ^ 7 * L) < 1 / 2 := by
  have h1 : L ^ 6 * Real.exp (-(3 / 100 : ℝ) * L) ≤
      (3914 : ℝ) ^ 6 * Real.exp (-(3 / 100 : ℝ) * 3914) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have h2 : Real.exp (-(3 / 100 : ℝ) * (3914 : ℝ)) ≤ 1 / 2 ^ (117 : ℕ) := by
    calc Real.exp (-(3 / 100 : ℝ) * (3914 : ℝ))
        ≤ Real.exp (-(117 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (117 : ℕ) := exp_neg_nat_le 117
  have hearly : 4 * L ^ 6 * Real.exp (-(1 - (97 / 100 : ℝ)) * L) ≤
      4 * (3914 : ℝ) ^ 6 / 2 ^ (117 : ℕ) := by
    have e1 : Real.exp (-(1 - (97 / 100 : ℝ)) * L) = Real.exp (-(3 / 100 : ℝ) * L) := by
      congr 1; ring
    rw [e1]
    calc 4 * L ^ 6 * Real.exp (-(3 / 100 : ℝ) * L)
        = 4 * (L ^ 6 * Real.exp (-(3 / 100 : ℝ) * L)) := by ring
      _ ≤ 4 * ((3914 : ℝ) ^ 6 * Real.exp (-(3 / 100 : ℝ) * 3914)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 4 * ((3914 : ℝ) ^ 6 * (1 / 2 ^ (117 : ℕ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) (by norm_num)
      _ = 4 * (3914 : ℝ) ^ 6 / 2 ^ (117 : ℕ) := by ring
  have hlate : 40 / ((97 / 100 : ℝ) ^ 7 * L) ≤ 40 / ((97 / 100 : ℝ) ^ 7 * 3914) := by gcongr
  have hfin : (4 * (3914 : ℝ) ^ 6 / 2 ^ (117 : ℕ) +
      40 / ((97 / 100 : ℝ) ^ 7 * 3914) : ℝ) < 1 / 2 := by norm_num
  linarith [hearly, hlate, hfin]

private theorem hA_ge3914 {L : ℝ} (hL : 3914 ≤ L) :
    2 * A * L ^ 6 * Real.exp (-L) < 1 / 1000 := by
  have h1 : L ^ 6 * Real.exp (-(1 : ℝ) * L) ≤
      (3914 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 3914) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have he : Real.exp (-(1 : ℝ) * L) = Real.exp (-L) := by congr 1; ring
  rw [he] at h1
  have h2 : Real.exp (-(1 : ℝ) * (3914 : ℝ)) ≤ 1 / 2 ^ (200 : ℕ) := by
    calc Real.exp (-(1 : ℝ) * (3914 : ℝ))
        ≤ Real.exp (-(200 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (200 : ℕ) := exp_neg_nat_le 200
  have hstep : 2 * A * (L ^ 6 * Real.exp (-L)) ≤
      2 * 1600 * ((3914 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by
    have hAnn := A_nonneg
    calc 2 * A * (L ^ 6 * Real.exp (-L))
        ≤ 2 * A * ((3914 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 3914)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * 1600 * ((3914 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 3914)) := by
          gcongr; exact A_lt.le
      _ ≤ 2 * 1600 * ((3914 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by gcongr
  have hfin : (2 * 1600 * ((3914 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) : ℝ) < 1 / 1000 := by
    norm_num
  nlinarith [hstep, hfin]

private theorem pi_two_sided_3914_of_cor14 (h14 : FKS2.v1.corollary_14) :
    ∀ x : ℝ, Real.exp 3914 < x →
      S5 x + (-1194) * (x / Real.log x ^ (6 : ℕ)) < primeCounting x ∧
        primeCounting x < S5 x + 1426 * (x / Real.log x ^ (6 : ℕ)) := by
  intro x hx
  have hL : (3914 : ℝ) < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) hx; simpa using this
  have hx2 : (2 : ℝ) ≤ x := by linarith [Real.add_one_le_exp (3914 : ℝ)]
  have hpoint : |thetaError x| ≤ 20 * x / Real.log x ^ 5 :=
    fks2_cor14_theta_bound h14 (by norm_num) hx2 hL.le fks2_cor14_3914_le
  have htail : ∀ t : ℝ, Real.exp ((97 / 100 : ℝ) * Real.log x) ≤ t →
      |thetaError t| ≤ 40 * t / Real.log t ^ 5 := by
    intro t ht
    have htu : (97 / 100 : ℝ) * 3914 ≤ Real.log t := by
      have h1 := Real.log_le_log (Real.exp_pos _) ht
      rw [Real.log_exp] at h1
      nlinarith
    have ht2 : (2 : ℝ) ≤ t := by
      have h2 : (2 : ℝ) < Real.exp ((97 / 100 : ℝ) * 3914) := by
        linarith [Real.add_one_le_exp ((97 / 100 : ℝ) * 3914)]
      have h3 : Real.exp ((97 / 100 : ℝ) * 3914) ≤
          Real.exp ((97 / 100 : ℝ) * Real.log x) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    exact fks2_cor14_theta_bound h14 (by norm_num) ht2 htu fks2_cor14_3914_b_le
  exact pi_two_sided_from_theta_certs
    (U := 3914) (b := 97 / 100) (aBound := 20) (K := 40)
    (D_ub := 1 / 2) (I7_ub := 1 / 2) (A_ub := 1 / 1000) (m_val := -1194) (M_val := 1426)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx (by norm_num)
    hpoint htail (hD_cor14 hL.le) (hI7_ge3914 hL.le) (hA_ge3914 hL.le)
    (by norm_num) (by norm_num)

end DudekPlattNumericsV2Sol

theorem DudekPlattNumerics.v2.challenge_pi_lower_pnt
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14) :
    DudekPlattNumerics.v2.pi_lower_pnt := by
  intro x hx
  simp only [IEANTN.margin, pow_zero, one_mul]
  have e : DudekPlattNumerics.v2.mainTerm x - 1194 * (x / Real.log x ^ (6 : ℕ)) =
      DudekPlattShared.S5 x + (-1194) * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlattNumerics.v2.mainTerm, DudekPlattShared.S5]; ring
  rw [e]
  exact (DudekPlattNumericsV2Sol.pi_two_sided_3914_of_cor14 fks2_v1_corollary_14 x hx).1

theorem DudekPlattNumerics.v2.challenge_pi_upper_pnt
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14) :
    DudekPlattNumerics.v2.pi_upper_pnt := by
  intro x hx
  have hx' : Real.exp 3914 < x := lt_trans (Real.exp_lt_exp.mpr (by norm_num)) hx
  simp only [IEANTN.margin, pow_zero, one_mul]
  have e : DudekPlattNumerics.v2.mainTerm x + 1426 * (x / Real.log x ^ (6 : ℕ)) =
      DudekPlattShared.S5 x + 1426 * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlattNumerics.v2.mainTerm, DudekPlattShared.S5]
  rw [e]
  exact (DudekPlattNumericsV2Sol.pi_two_sided_3914_of_cor14 fks2_v1_corollary_14 x hx').2
