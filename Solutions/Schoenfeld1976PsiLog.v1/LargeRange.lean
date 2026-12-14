/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions
import LogBounds

/-!
# Large-range analytic bounds for `Schoenfeld1976PsiLog.v1`

Covers all `x ≥ 200950` (lower bound) and `x ≥ 195070` (upper bound) from:
- `[195070, e^20]`: `ButheNumerics.v1.eq_6_2`;
- `[e^20, e^40]`: `BKLNW.v2.table8_psi_bound_above` (row `b = 20`);
- `[e^40, e^25000]`: `BKLNW.v2.table8_psi_bound_above` (row `b = 40`);
- `[e^25000, ∞)`: `FKS.v3.psi_classical_bound`.
-/

namespace Schoenfeld1976PsiLog.LargeRange

open IEANTN Real Schoenfeld1976PsiLog.LogBounds

private theorem exp_20_le_5e10 : Real.exp 20 ≤ 5 * (10 : ℝ) ^ (10 : ℕ) := by
  have he : Real.exp 1 ≤ (28 : ℝ) / 10 := by linarith [Real.exp_one_lt_d9]
  have h20 : (Real.exp 1) ^ (20 : ℕ) ≤ ((28 : ℝ) / 10) ^ (20 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he 20
  rw [← Real.exp_nat_mul] at h20
  norm_num at h20
  linarith

private theorem table8_row20_mem :
    ((20 : ℕ), (4.26760e-5 : ℝ)) ∈ BKLNW.v1.table8 := by
  simp [BKLNW.v1.table8]

private theorem table8_row40_mem :
    ((40 : ℕ), (1.93378e-8 : ℝ)) ∈ BKLNW.v1.table8 := by
  simp [BKLNW.v1.table8]

/-- For `c ≤ 0.81` and `195000 ≤ y ≤ x`, `0.0220646 * √y - c * log y ≤ 0.0220646 * √x - c * log x`. -/
private theorem sqrt_sub_c_log_mono {c y x : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 0.81)
    (hy : 195000 ≤ y) (hyx : y ≤ x) :
    0.0220646 * Real.sqrt y - c * Real.log y ≤ 0.0220646 * Real.sqrt x - c * Real.log x := by
  have hypos : (0 : ℝ) < y := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hsqy_pos : (0 : ℝ) < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hsqx_pos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsq_le : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
  have hsqy_440 : (440 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hypos.le]; linarith
  have hlog_step : Real.log x - Real.log y ≤ 2 * (Real.sqrt x - Real.sqrt y) / Real.sqrt y := by
    have hlog_ratio : Real.log x - Real.log y = 2 * Real.log (Real.sqrt x / Real.sqrt y) := by
      rw [← Real.log_div hxpos.ne' hypos.ne', ← Real.sqrt_div hxpos.le y,
        Real.log_sqrt (div_nonneg hxpos.le hypos.le)]
      ring
    have hle1 : Real.log (Real.sqrt x / Real.sqrt y) ≤ Real.sqrt x / Real.sqrt y - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hsqx_pos hsqy_pos)
    have hsub : Real.sqrt x / Real.sqrt y - 1 = (Real.sqrt x - Real.sqrt y) / Real.sqrt y := by
      field_simp [hsqy_pos.ne']
    rw [hsub] at hle1
    rw [hlog_ratio]
    have h2 : 2 * ((Real.sqrt x - Real.sqrt y) / Real.sqrt y) =
        2 * (Real.sqrt x - Real.sqrt y) / Real.sqrt y := by ring
    linarith
  have hdiff_nn : 0 ≤ Real.sqrt x - Real.sqrt y := by linarith
  have hcoeff : 2 * c / Real.sqrt y ≤ 0.0220646 := by
    rw [div_le_iff₀ hsqy_pos]
    linarith
  have hprod : c * (Real.log x - Real.log y) ≤ 0.0220646 * (Real.sqrt x - Real.sqrt y) :=
    calc c * (Real.log x - Real.log y)
        ≤ c * (2 * (Real.sqrt x - Real.sqrt y) / Real.sqrt y) :=
          mul_le_mul_of_nonneg_left hlog_step hc0
      _ = (2 * c / Real.sqrt y) * (Real.sqrt x - Real.sqrt y) := by ring
      _ ≤ 0.0220646 * (Real.sqrt x - Real.sqrt y) :=
          mul_le_mul_of_nonneg_right hcoeff hdiff_nn
  linarith

/-- `0.81 * √x < 0.0220646 * x / log x` for all `x ≥ 200950`. -/
private theorem eq62_lower_beats {x : ℝ} (hx : (200950 : ℝ) ≤ x) :
    0.81 * Real.sqrt x < 0.0220646 * x / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsqpos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog200950 : Real.log (200950 : ℝ) ≤ (logUbScaled 17 200950 : ℝ) / (SCALE : ℝ) := by
    exact_mod_cast log_le_logUbScaled (k := 17) (n := 200950) (by norm_num)
  have hlog_val : (logUbScaled 17 200950 : ℝ) / (SCALE : ℝ) ≤ 12.21082 := by
    have hnat : logUbScaled 17 200950 ≤ 12210820 := by decide
    have hr : (logUbScaled 17 200950 : ℝ) ≤ 12210820 := by exact_mod_cast hnat
    have hsc : (SCALE : ℝ) = 1000000 := by norm_num [SCALE]
    rw [hsc]
    linarith
  have hsq_at : (448.274 : ℝ) ≤ Real.sqrt 200950 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hval0 : (0 : ℝ) < 0.0220646 * Real.sqrt 200950 - 0.81 * Real.log 200950 := by
    linarith
  have hmono := sqrt_sub_c_log_mono (c := 0.81) (by norm_num) le_rfl (by norm_num) hx
  have hpos : (0 : ℝ) < 0.0220646 * Real.sqrt x - 0.81 * Real.log x := lt_of_lt_of_le hval0 hmono
  rw [lt_div_iff₀ hLpos]
  have hmul := mul_lt_mul_of_pos_right
    (show 0.81 * Real.log x < 0.0220646 * Real.sqrt x by linarith) hsqpos
  rw [mul_assoc (0.0220646 : ℝ), Real.mul_self_sqrt hxpos.le] at hmul
  linarith

/-- `0.80 * √x < 0.0220646 * x / log x` for all `x ≥ 195070`. -/
private theorem eq62_upper_beats {x : ℝ} (hx : (195070 : ℝ) ≤ x) :
    0.8 * Real.sqrt x < 0.0220646 * x / Real.log x := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hsqpos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hlog195070 : Real.log (195070 : ℝ) ≤ (logUbScaled 17 195070 : ℝ) / (SCALE : ℝ) := by
    exact_mod_cast log_le_logUbScaled (k := 17) (n := 195070) (by norm_num)
  have hlog_val : (logUbScaled 17 195070 : ℝ) / (SCALE : ℝ) ≤ 12.18112 := by
    have hnat : logUbScaled 17 195070 ≤ 12181120 := by decide
    have hr : (logUbScaled 17 195070 : ℝ) ≤ 12181120 := by exact_mod_cast hnat
    have hsc : (SCALE : ℝ) = 1000000 := by norm_num [SCALE]
    rw [hsc]
    linarith
  have hsq_at : (441.667 : ℝ) ≤ Real.sqrt 195070 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hval0 : (0 : ℝ) < 0.0220646 * Real.sqrt 195070 - 0.8 * Real.log 195070 := by
    linarith
  have hmono := sqrt_sub_c_log_mono (c := 0.8) (by norm_num) (by norm_num) (by norm_num) hx
  have hpos : (0 : ℝ) < 0.0220646 * Real.sqrt x - 0.8 * Real.log x := lt_of_lt_of_le hval0 hmono
  rw [lt_div_iff₀ hLpos]
  have hmul := mul_lt_mul_of_pos_right
    (show 0.8 * Real.log x < 0.0220646 * Real.sqrt x by linarith) hsqpos
  rw [mul_assoc (0.0220646 : ℝ), Real.mul_self_sqrt hxpos.le] at hmul
  linarith

/-- Tail regime `x ≥ exp 25000` from `FKS.v3.psi_classical_bound`. -/
private theorem tail_regime_psi
    (hfks : FKS.v3.psi_classical_bound)
    {x : ℝ} (hx : Real.exp 25000 ≤ x) :
    |Chebyshev.psi x - x| < 0.0220646 * x / Real.log x := by
  have hx2 : (2 : ℝ) ≤ x := by
    have : (2 : ℝ) ≤ Real.exp 25000 := by linarith [Real.add_one_le_exp (25000 : ℝ)]
    linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hL : (25000 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 25000]
    exact Real.log_le_log (Real.exp_pos 25000) hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  set R : ℝ := 5.5666305
  have hRpos : (0 : ℝ) < R := by norm_num [R]
  set u : ℝ := Real.sqrt (Real.log x / R)
  have hu2 : u ^ 2 = Real.log x / R := Real.sq_sqrt (by positivity)
  have hu_ge : (67 : ℝ) ≤ u := by
    rw [show u = Real.sqrt (Real.log x / R) from rfl,
      Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hRpos]
    norm_num [R]
    linarith
  have hupos : (0 : ℝ) < u := by linarith
  have hL_eq : Real.log x = R * u ^ 2 := by
    rw [hu2]
    field_simp [hRpos.ne']
  have h32 : (Real.log x / R) ^ ((3 : ℝ) / 2) = u ^ 3 := by
    have hnn : (0 : ℝ) ≤ Real.log x / R := by positivity
    rw [show u = (Real.log x / R) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]
    norm_num
  have h12 : (Real.log x / R) ^ ((1 : ℝ) / 2) = u := (Real.sqrt_eq_rpow _).symm
  have hbound : Eψ x ≤ 121.096 * u ^ 3 * Real.exp (-2 * u) := by
    have h0 := hfks x hx2
    unfold admissibleBound at h0
    rw [h32, h12] at h0
    linarith
  have hpow10 : (2 * u) ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp (2 * u) :=
    Real.pow_div_factorial_le_exp (2 * u) (by positivity) 10
  have hfac10 : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hfac10] at hpow10
  have hu5 : (67 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu_ge 5
  have hu10 : (67 : ℝ) ^ 5 * u ^ 5 ≤ u ^ 10 := by
    have : u ^ 10 = u ^ 5 * u ^ 5 := by ring
    nlinarith [pow_pos hupos 5]
  have hexp_gt : 121.096 * R * u ^ 5 < 0.0220646 * Real.exp (2 * u) := by
    have h2u10 : (2 * u) ^ 10 = 1024 * u ^ 10 := by ring
    rw [h2u10] at hpow10
    have hupos5 : (0 : ℝ) < u ^ 5 := pow_pos hupos 5
    norm_num [R] at hu10 ⊢
    nlinarith
  have hE2u : (0 : ℝ) < Real.exp (-2 * u) := Real.exp_pos _
  have hmul : 121.096 * R * u ^ 5 * Real.exp (-2 * u)
      < 0.0220646 * (Real.exp (2 * u) * Real.exp (-2 * u)) := by
    have h := mul_lt_mul_of_pos_right hexp_gt hE2u
    linarith
  have hcancel : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [hcancel, mul_one] at hmul
  have hE : Eψ x < 0.0220646 / Real.log x := by
    rw [lt_div_iff₀ hLpos]
    calc Eψ x * Real.log x
        ≤ (121.096 * u ^ 3 * Real.exp (-2 * u)) * Real.log x :=
          mul_le_mul_of_nonneg_right hbound hLpos.le
      _ = 121.096 * R * u ^ 5 * Real.exp (-2 * u) := by rw [hL_eq]; ring
      _ < 0.0220646 := hmul
  unfold Eψ at hE
  rw [div_lt_div_iff₀ hxpos hLpos] at hE
  rw [lt_div_iff₀ hLpos]
  linarith

/-- Combined bound for `x ≥ exp 20` from `BKLNW.v2.table8_psi_bound_above` and
`FKS.v3.psi_classical_bound`. -/
theorem abs_psi_sub_lt_of_ge_exp20
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    (hfks : FKS.v3.psi_classical_bound)
    {x : ℝ} (hx : Real.exp 20 ≤ x) :
    |Chebyshev.psi x - x| < 0.0220646 * x / Real.log x := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 20) hx
  have hLge : (20 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  by_cases h40 : x ≤ Real.exp 40
  · have h25 : x ≤ Real.exp 25000 := le_trans h40 (Real.exp_le_exp.mpr (by norm_num))
    have h := htable8 ((20 : ℕ), (4.26760e-5 : ℝ)) table8_row20_mem x (by simpa using hx) h25
    have hL40 : Real.log x ≤ 40 := by
      rw [← Real.log_exp 40]; exact Real.log_le_log hxpos h40
    rw [lt_div_iff₀ hLpos]
    nlinarith
  · replace h40 : Real.exp 40 ≤ x := (not_le.mp h40).le
    by_cases h25 : x ≤ Real.exp 25000
    · have h := htable8 ((40 : ℕ), (1.93378e-8 : ℝ)) table8_row40_mem x (by simpa using h40) h25
      have hL25 : Real.log x ≤ 25000 := by
        rw [← Real.log_exp 25000]; exact Real.log_le_log hxpos h25
      rw [lt_div_iff₀ hLpos]
      nlinarith
    · exact tail_regime_psi hfks (not_le.mp h25).le

/-- Lower bound `-(0.0220646 * x / log x) < ψ(x) - x` for all `x ≥ 200950`. -/
theorem lower_of_ge_200950
    (heq62 : ButheNumerics.v1.eq_6_2)
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    (hfks : FKS.v3.psi_classical_bound)
    {x : ℝ} (hx : (200950 : ℝ) ≤ x) :
    -(0.0220646 * x / Real.log x) < Chebyshev.psi x - x := by
  by_cases h20 : x ≤ Real.exp 20
  · have h62 := (heq62 x (by linarith) (le_trans h20 exp_20_le_5e10)).2
    have hsqpos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    rw [div_le_iff₀ hsqpos] at h62
    have hbeat := eq62_lower_beats hx
    linarith
  · have habs := abs_psi_sub_lt_of_ge_exp20 htable8 hfks (not_le.mp h20).le
    exact (abs_lt.mp habs).1

/-- Upper bound `ψ(x) - x < 0.0220646 * x / log x` for all `x ≥ 195070`. -/
theorem upper_of_ge_195070
    (heq62 : ButheNumerics.v1.eq_6_2)
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    (hfks : FKS.v3.psi_classical_bound)
    {x : ℝ} (hx : (195070 : ℝ) ≤ x) :
    Chebyshev.psi x - x < 0.0220646 * x / Real.log x := by
  by_cases h20 : x ≤ Real.exp 20
  · have h62 := (heq62 x (by linarith) (le_trans h20 exp_20_le_5e10)).1
    have hsqpos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    rw [le_div_iff₀ hsqpos] at h62
    have hbeat := eq62_upper_beats hx
    linarith
  · have habs := abs_psi_sub_lt_of_ge_exp20 htable8 hfks (not_le.mp h20).le
    exact (abs_lt.mp habs).2

end Schoenfeld1976PsiLog.LargeRange
