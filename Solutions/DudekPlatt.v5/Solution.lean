/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import LiExpansion
import IEANTN.Nodes.DudekPlatt.v3.Conclusions
import IEANTN.Nodes.DudekPlatt.v5.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions

/-!
# Solution: `DudekPlatt.v5`

Proves `DudekPlatt.v5.challenge_ramanujan_inequality_3159` — Ramanujan's inequality for all
`x > exp(3159)` — from `DudekPlatt.v3.criterion` and `FKS2.v1.corollary_22` alone.

Both imports are already `lean-comparator` verified in `IEANTN`. Expanding `IEANTN.Li x` by six
integrations by parts (`LiExpansion.pi_two_sided_from_Li_certs`) converts `FKS2.v1.corollary_22`
into the two-sided estimate `mₐ = -935`, `Mₐ = 1175` for all `x > exp(3158)`, which clears
`DudekPlatt.v3.criterion`'s repaired threshold condition at `log x = 3159` with more than `5.4`
log-units of slack.
-/

namespace DudekPlattV5Sol

open Real Finset IEANTN DudekPlattV5Li DudekPlatt.v3

private theorem fks2_cor22_err_bound (h22 : FKS2.v1.corollary_22)
    {x U errBound : ℝ} (hU : 256 ≤ U) (hx : Real.exp U < x)
    (hg : (9.2211 : ℝ) * Real.sqrt U ^ 13 * Real.exp (-0.84768363 * Real.sqrt U) ≤ errBound) :
    |IEANTN.primeCounting x - IEANTN.Li x| ≤ errBound * x / Real.log x ^ 6 := by
  have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
  have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp U]
  have hL : U < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) hx; simpa using this
  have hUpos : 0 < U := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hb := h22 x hx2
  unfold IEANTN.Eπ IEANTN.admissibleBound at hb
  simp only [div_one] at hb
  have hdiv_pos : 0 < x / Real.log x := div_pos hx0 hLpos
  rw [div_le_iff₀ hdiv_pos] at hb
  set v := Real.sqrt (Real.log x)
  set v0 := Real.sqrt U
  have hv0_ge : (16 : ℝ) ≤ v0 := by
    rw [Real.le_sqrt' (by norm_num : (0 : ℝ) < 16)]; linarith
  have hv0_le : v0 ≤ v := Real.sqrt_le_sqrt hL.le
  have hmono : v ^ 13 * Real.exp (-0.84768363 * v) ≤
      v0 ^ 13 * Real.exp (-0.84768363 * v0) := by
    have hv0pos : 0 < v0 := by linarith
    have hc : ((13 : ℕ) : ℝ) / v0 ≤ (0.84768363 : ℝ) := by
      rw [div_le_iff₀ hv0pos]; norm_num; linarith
    exact poly_exp_decreasing 13 hv0pos hc hv0_le
  have hrpow32 : Real.log x ^ ((3 : ℝ) / 2) = v ^ 3 := by
    rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
      Real.rpow_mul hLpos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have hrpow12 : Real.log x ^ ((1 : ℝ) / 2) = v := (Real.sqrt_eq_rpow _).symm
  have hL_eq : Real.log x = v ^ 2 := (Real.sq_sqrt hLpos.le).symm
  have hrew : (9.2211 : ℝ) * Real.log x ^ ((3 : ℝ) / 2) *
      Real.exp (-0.84768363 * Real.log x ^ ((1 : ℝ) / 2)) * (x / Real.log x) =
      (9.2211 * v ^ 13 * Real.exp (-0.84768363 * v)) * x / Real.log x ^ 6 := by
    rw [hrpow32, hrpow12]
    have hv0' : v ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hLpos)
    have hL0' : Real.log x ≠ 0 := ne_of_gt hLpos
    rw [hL_eq]; field_simp
  have hcoeff : 9.2211 * v ^ 13 * Real.exp (-0.84768363 * v) ≤ errBound := by
    have h1 : 9.2211 * v ^ 13 * Real.exp (-0.84768363 * v) ≤
        9.2211 * v0 ^ 13 * Real.exp (-0.84768363 * v0) := by
      calc 9.2211 * v ^ 13 * Real.exp (-0.84768363 * v)
          = 9.2211 * (v ^ 13 * Real.exp (-0.84768363 * v)) := by ring
        _ ≤ 9.2211 * (v0 ^ 13 * Real.exp (-0.84768363 * v0)) :=
            mul_le_mul_of_nonneg_left hmono (by norm_num)
        _ = 9.2211 * v0 ^ 13 * Real.exp (-0.84768363 * v0) := by ring
    exact le_trans h1 hg
  have hstep : (9.2211 * v ^ 13 * Real.exp (-0.84768363 * v)) * x / Real.log x ^ 6 ≤
      errBound * x / Real.log x ^ 6 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hx0.le) (by positivity)
  linarith [hb, hrew ▸ hstep]

private theorem hI7_ge3158 {L : ℝ} (hL : 3158 ≤ L) :
    720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) < 1 / 2 := by
  have h1 : (1 : ℝ) / L ≤ 1 / 3158 := one_div_le_one_div_of_le (by norm_num) hL
  have h4 : (256 : ℝ) / L ^ 2 ≤ 256 / 3158 ^ 2 := by gcongr
  have hl0 : (0 : ℝ) < Real.log 2 := by linarith [hlog2_gt]
  have h3 : (1 : ℝ) / Real.log 2 ^ 8 ≤ (3 / 2 : ℝ) ^ 8 := by
    rw [show (1 : ℝ) / Real.log 2 ^ 8 = (1 / Real.log 2) ^ 8 by rw [div_pow]; ring]
    exact pow_le_pow_left₀ (by positivity) inv_log2_lt.le 8
  have hb1 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤
      (3158 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * 3158) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have hb2 : Real.exp (-(1 / 2 : ℝ) * (3158 : ℝ)) ≤ 1 / 2 ^ (120 : ℕ) := by
    calc Real.exp (-(1 / 2 : ℝ) * (3158 : ℝ))
        ≤ Real.exp (-(120 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (120 : ℕ) := exp_neg_nat_le 120
  have hb4 : L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L) ≤ (3158 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by
    calc L ^ 6 * Real.exp (-(1 / 2 : ℝ) * L)
        ≤ (3158 : ℝ) ^ 6 * Real.exp (-(1 / 2 : ℝ) * 3158) := hb1
      _ ≤ (3158 : ℝ) ^ 6 * (1 / 2 ^ (120 : ℕ)) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = (3158 : ℝ) ^ 6 / 2 ^ (120 : ℕ) := by ring
  have hnegl : L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 ≤ 1 / 10 ^ 9 := by
    have e1 : Real.exp (-L / 2) = Real.exp (-(1 / 2 : ℝ) * L) := by congr 1; ring
    rw [e1, div_eq_mul_one_div]
    have hmul := mul_le_mul hb4 h3 (by positivity) (by positivity)
    have hnum : (((3158 : ℝ) ^ 6 / 2 ^ (120 : ℕ)) * (3 / 2 : ℝ) ^ 8 : ℝ) < 1 / 10 ^ 9 := by
      norm_num
    linarith
  have heq : 720 * (1 / L + 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8 + 256 / L ^ 2)) =
      720 * (1 / L) + 720 * 7 * (L ^ 6 * Real.exp (-L / 2) / Real.log 2 ^ 8) +
      720 * 7 * (256 / L ^ 2) := by ring
  rw [heq]
  have hcalc : (720 : ℝ) * (1 / 3158) + 720 * 7 * (1 / 10 ^ 9) +
      720 * 7 * (256 / 3158 ^ 2) < 1 / 2 := by norm_num
  nlinarith [h1, h4, hnegl, hcalc]

private theorem hA'_ge3158 {L : ℝ} (hL : 3158 ≤ L) :
    2 * A' * L ^ 6 * Real.exp (-L) < 1 / 1000 := by
  have h1 : L ^ 6 * Real.exp (-(1 : ℝ) * L) ≤
      (3158 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 3158) :=
    poly_exp_decreasing 6 (by norm_num) (by norm_num) hL
  have he : Real.exp (-(1 : ℝ) * L) = Real.exp (-L) := by congr 1; ring
  rw [he] at h1
  have h2 : Real.exp (-(1 : ℝ) * (3158 : ℝ)) ≤ 1 / 2 ^ (200 : ℕ) := by
    calc Real.exp (-(1 : ℝ) * (3158 : ℝ))
        ≤ Real.exp (-(200 : ℕ) : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ 1 / 2 ^ (200 : ℕ) := exp_neg_nat_le 200
  have hstep : 2 * A' * (L ^ 6 * Real.exp (-L)) ≤
      2 * 1602 * ((3158 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by
    have hAnn := A'_nonneg
    calc 2 * A' * (L ^ 6 * Real.exp (-L))
        ≤ 2 * A' * ((3158 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 3158)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 2 * 1602 * ((3158 : ℝ) ^ 6 * Real.exp (-(1 : ℝ) * 3158)) := by
          gcongr; exact A'_lt.le
      _ ≤ 2 * 1602 * ((3158 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) := by gcongr
  have hfin : (2 * 1602 * ((3158 : ℝ) ^ 6 * (1 / 2 ^ (200 : ℕ))) : ℝ) < 1 / 1000 := by
    norm_num
  nlinarith [hstep, hfin]

private theorem g_fks2_3158_le :
    (9.2211 : ℝ) * Real.sqrt 3158 ^ 13 * Real.exp (-0.84768363 * Real.sqrt 3158) ≤ 1054 := by
  have hslo : (56.196 : ℝ) < Real.sqrt 3158 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hshi : Real.sqrt 3158 < 56.1961 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpow : Real.sqrt 3158 ^ 13 = (3158 : ℝ) ^ 6 * Real.sqrt 3158 := by
    have hsq : Real.sqrt 3158 ^ 2 = 3158 := Real.sq_sqrt (by norm_num)
    calc Real.sqrt 3158 ^ 13 = (Real.sqrt 3158 ^ 2) ^ 6 * Real.sqrt 3158 := by ring
      _ = (3158 : ℝ) ^ 6 * Real.sqrt 3158 := by rw [hsq]
  have hf : (1.88972062 : ℝ) ≤ (∑ i ∈ range 12, (0.636429 : ℝ) ^ i / (i.factorial : ℝ)) := by
    norm_num [Finset.sum_range_succ]
  have hf1 : (1.88972062 : ℝ) ≤ Real.exp (0.636429 : ℝ) :=
    le_trans hf (Real.sum_le_exp_of_nonneg (by norm_num) 12)
  have hsplit : (2.71828182 : ℝ) ^ 47 * 1.88972062 ≤ Real.exp (0.84768363 * Real.sqrt 3158) := by
    have h0 := exp_ge_of_split 47 (0.636429 : ℝ) 2.71828182 1.88972062
      (by norm_num) exp_one_ge_d8 (by norm_num) hf1
    exact h0.trans (Real.exp_le_exp.mpr (by nlinarith [hslo]))
  have hexp_ub : Real.exp (-0.84768363 * Real.sqrt 3158) ≤
      1 / ((2.71828182 : ℝ) ^ 47 * 1.88972062) := by
    rw [show (-0.84768363 : ℝ) * Real.sqrt 3158 = -(0.84768363 * Real.sqrt 3158) by ring,
      Real.exp_neg, one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hsplit
  rw [hpow]
  have step1 : (9.2211 : ℝ) * (3158 ^ 6 * Real.sqrt 3158) ≤ 9.2211 * (3158 ^ 6 * 56.1961) := by
    gcongr
  have step2 : (9.2211 : ℝ) * ((3158 : ℝ) ^ 6 * Real.sqrt 3158) *
      Real.exp (-0.84768363 * Real.sqrt 3158) ≤
      9.2211 * ((3158 : ℝ) ^ 6 * 56.1961) * (1 / ((2.71828182 : ℝ) ^ 47 * 1.88972062)) :=
    mul_le_mul step1 hexp_ub (Real.exp_pos _).le (by positivity)
  have hfin : ((9.2211 : ℝ) * ((3158 : ℝ) ^ 6 * 56.1961) *
      (1 / ((2.71828182 : ℝ) ^ 47 * 1.88972062)) : ℝ) ≤ 1054 := by norm_num
  linarith [step2, hfin]

private theorem pi_two_sided_3158 (h22 : FKS2.v1.corollary_22) :
    ∀ x : ℝ, Real.exp 3158 < x →
      DudekPlatt.v3.mainTerm x + (-935) * x / Real.log x ^ (6 : ℕ) < primeCounting x ∧
        primeCounting x < DudekPlatt.v3.mainTerm x + 1175 * x / Real.log x ^ (6 : ℕ) := by
  intro x hx
  have hL : (3158 : ℝ) < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos _) hx; simpa using this
  have herr := fks2_cor22_err_bound h22 (by norm_num) hx g_fks2_3158_le
  have hres := pi_two_sided_from_Li_certs (U := 3158) (errBound := 1054)
    (I7_ub := 1 / 2) (A'_ub := 1 / 1000) (m_val := -935) (M_val := 1175)
    (by norm_num) hx herr (hI7_ge3158 hL.le) (hA'_ge3158 hL.le) (by norm_num) (by norm_num)
  have e1 : DudekPlatt.v3.mainTerm x + (-935) * x / Real.log x ^ (6 : ℕ) =
      S5 x + (-935) * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlatt.v3.mainTerm, S5]; ring
  have e2 : DudekPlatt.v3.mainTerm x + 1175 * x / Real.log x ^ (6 : ℕ) =
      S5 x + 1175 * (x / Real.log x ^ (6 : ℕ)) := by
    simp only [DudekPlatt.v3.mainTerm, S5]; ring
  rw [e1, e2]; exact hres

private lemma threshold_3159 (x : ℝ) (hx : Real.exp 3159 < x) :
    εUpper 1175 x - εLower (-935) (Real.exp 3158) x < Real.log x := by
  have hL : (3159 : ℝ) < Real.log x := by
    have := Real.log_lt_log (by positivity) hx; simpa using this
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hxa : Real.log (Real.exp 3158) = 3158 := Real.log_exp _
  rw [show εLower (-935) (Real.exp 3158) x = εNeg (-935) (Real.exp 3158) x from by simp [εLower]]
  simp only [εUpper, εNeg, hxa]
  have key : ∀ c : ℝ, ∀ k : ℕ, 0 ≤ c → c / Real.log x ^ k ≤ c / 3159 ^ k := by
    intro c k hc
    exact div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ (by norm_num) hL.le k)
  have h1 : (2 * 1175 + 132 : ℝ) / Real.log x ≤ (2 * 1175 + 132) / 3159 := by
    simpa using key (2 * 1175 + 132) 1 (by norm_num)
  have h2 : (4 * 1175 + 288 : ℝ) / Real.log x ^ 2 ≤ (4 * 1175 + 288) / 3159 ^ 2 :=
    key _ 2 (by norm_num)
  have h3 : (12 * 1175 + 576 : ℝ) / Real.log x ^ 3 ≤ (12 * 1175 + 576) / 3159 ^ 3 :=
    key _ 3 (by norm_num)
  have h4 : (48 * 1175 : ℝ) / Real.log x ^ 4 ≤ (48 * 1175) / 3159 ^ 4 :=
    key _ 4 (by norm_num)
  have h5 : ((1175 : ℝ) ^ 2) / Real.log x ^ 5 ≤ ((1175 : ℝ) ^ 2) / 3159 ^ 5 :=
    key _ 5 (by norm_num)
  have n1 : (0 : ℝ) ≤ 364 / Real.log x := by positivity
  have n2 : (0 : ℝ) ≤ 381 / Real.log x ^ 2 := by positivity
  have n3 : (0 : ℝ) ≤ 238 / Real.log x ^ 3 := by positivity
  have n4 : (0 : ℝ) ≤ 97 / Real.log x ^ 4 := by positivity
  have n5 : (0 : ℝ) ≤ 30 / Real.log x ^ 5 := by positivity
  have n6 : (0 : ℝ) ≤ 8 / Real.log x ^ 6 := by positivity
  have hc : ((1 : ℝ) + 1 / 3158) ^ 6 * (-935) ≥ -936.8 := by norm_num
  linarith [hL, h1, h2, h3, h4, h5, n1, n2, n3, n4, n5, n6, hc]

end DudekPlattV5Sol

theorem DudekPlatt.v5.challenge_ramanujan_inequality_3159
    (dudekplatt_v3_criterion : DudekPlatt.v3.criterion)
    (fks2_v1_corollary_22 : FKS2.v1.corollary_22) :
    DudekPlatt.v5.ramanujan_inequality_3159 := by
  intro x hx
  have hxa1 : (1 : ℝ) < Real.exp 3158 := by linarith [Real.add_one_le_exp (3158 : ℝ)]
  have hexa : Real.exp 1 * Real.exp 3158 = Real.exp 3159 := by rw [← Real.exp_add]; norm_num
  have hnum := DudekPlattV5Sol.pi_two_sided_3158 fks2_v1_corollary_22
  refine dudekplatt_v3_criterion (-935) 1175 (Real.exp 3158) (Real.exp 3159) hxa1
    (fun y hy => (hnum y hy).1)
    (fun y hy => by
      rw [hexa] at hy
      exact (hnum y (lt_trans (Real.exp_lt_exp.mpr (by norm_num)) hy)).2)
    (le_of_eq hexa) DudekPlattV5Sol.threshold_3159 x hx
