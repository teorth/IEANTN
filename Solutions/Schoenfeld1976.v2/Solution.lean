/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Chebyshev
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions
import IEANTN.Nodes.Schoenfeld1976.v2.Conclusions

/-!
# Proof of `Schoenfeld1976.v2`

Proves Schoenfeld (1976) Theorem 7*, equations `(5.6a*)` (`theta_log_upper_5_6a`) and `(5.6b*)`
(`psi_theta_log_5_6b`) across three explicit regimes:
- Low range `(1, 10¹⁹]` / `[e²², 10¹⁹]`: `Buthe.v1.theorem_2_psi`, `Buthe.v1.theorem_2_theta_lower`,
  and `Buthe.v4.theorem_2_theta`;
- Middle range `(10¹⁹, e²⁵⁰⁰⁰]`: `BKLNW.v2.table8_psi_bound_above` (row `b = 40`) and
  `BKLNW.v2.corollary_5_1` (at `b = 30`);
- Tail range `(e²⁵⁰⁰⁰, ∞)`: `FKS.v3.psi_classical_bound` and `FKS2.v1.corollary_14`.
-/

namespace Schoenfeld1976.v2.Dev

open IEANTN Real

/-! ### Part 1: Elementary exponential and threshold bounds -/

private theorem exp_22_gt_1427 : (1427 : ℝ) < Real.exp 22 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h22 : (2 : ℝ) ^ (22 : ℕ) ≤ (Real.exp 1) ^ (22 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h2 22
  rw [← Real.exp_nat_mul] at h22
  norm_num at h22
  linarith

private theorem exp_40_le_ten_pow_19 : Real.exp 40 ≤ (10 : ℝ) ^ (19 : ℕ) := by
  have he : Real.exp 1 ≤ (28 : ℝ) / 10 := by linarith [Real.exp_one_lt_d9]
  have h40 : (Real.exp 1) ^ (40 : ℕ) ≤ ((28 : ℝ) / 10) ^ (40 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he 40
  rw [← Real.exp_nat_mul] at h40
  norm_num at h40
  linarith

private theorem one_le_log_ten : (1 : ℝ) ≤ Real.log 10 := by
  rw [show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

private theorem table8_row40_mem :
    ((40 : ℕ), (1.93378e-8 : ℝ)) ∈ BKLNW.v1.table8 := by
  simp [BKLNW.v1.table8]

/-! ### Part 2: Low regime `[e²², 10¹⁹]` -/

private theorem sqrt_regime_bound {x : ℝ} (hx : Real.exp 22 ≤ x) :
    1.94 * Real.sqrt x < 0.0077629 * x / Real.log x := by
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 22) hx
  have hL : (22 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 22]
    exact Real.log_le_log (Real.exp_pos 22) hx
  have hLpos : (0 : ℝ) < Real.log x := by linarith
  set t : ℝ := Real.log x / 2 with ht_def
  have ht : (11 : ℝ) ≤ t := by linarith [ht_def]
  have htpos : (0 : ℝ) < t := by linarith
  have hsqx : Real.sqrt x = Real.exp t := by
    rw [Real.sqrt_eq_iff_eq_sq hxpos.le (Real.exp_pos t).le, sq, ← Real.exp_add,
      show t + t = Real.log x by ring, Real.exp_log hxpos]
  have hx_eq : x = Real.exp t * Real.exp t := by
    rw [← Real.exp_add, show t + t = Real.log x by ring, Real.exp_log hxpos]
  have hpow9 : t ^ 9 / (Nat.factorial 9 : ℝ) ≤ Real.exp t :=
    Real.pow_div_factorial_le_exp t htpos.le 9
  have hfac9 : (Nat.factorial 9 : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hfac9] at hpow9
  have ht8 : (11 : ℝ) ^ 8 ≤ t ^ 8 := pow_le_pow_left₀ (by norm_num) ht 8
  have ht9 : (11 : ℝ) ^ 8 * t ≤ t ^ 9 := by
    have : t ^ 9 = t ^ 8 * t := by ring
    nlinarith
  have hexp_gt : 3.88 * t < 0.0077629 * Real.exp t := by
    norm_num at ht9
    nlinarith
  have hEt : (0 : ℝ) < Real.exp t := Real.exp_pos t
  have hL2t : Real.log x = 2 * t := by ring
  rw [lt_div_iff₀ hLpos, hL2t, hsqx, hx_eq]
  have hmul : 3.88 * t * Real.exp t < 0.0077629 * Real.exp t * Real.exp t :=
    mul_lt_mul_of_pos_right hexp_gt hEt
  linarith

/-! ### Part 3: Middle regime `(10¹⁹, e²⁵⁰⁰⁰]` -/

private theorem bklnw_f_le {y : ℝ} (hy : 1 ≤ y) :
    BKLNW.v2.f y ≤ (⌊Real.log y / Real.log 2⌋₊ : ℝ) := by
  unfold BKLNW.v2.f
  have hterm : ∀ k ∈ Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊,
      y ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤ 1 := by
    intro k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hnonpos : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ 0 := by
      have : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hk3
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hy hnonpos
  calc ∑ k ∈ Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊, y ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
      ≤ ∑ _k ∈ Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊, (1 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊).card : ℝ) := by simp
    _ ≤ (⌊Real.log y / Real.log 2⌋₊ : ℝ) := by
        exact_mod_cast (show (Finset.Icc 3 ⌊Real.log y / Real.log 2⌋₊).card ≤
          ⌊Real.log y / Real.log 2⌋₊ by
            rw [Nat.card_Icc]; omega)

private theorem bklnw_a2_30_le : BKLNW.v2.a₂ 30 ≤ 50 := by
  unfold BKLNW.v2.a₂
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hdiv : (30 : ℝ) / Real.log 2 < 44 := by
    rw [div_lt_iff₀ hlog2_pos]
    linarith
  have hfloor : ⌊(30 : ℝ) / Real.log 2⌋₊ ≤ 44 :=
    Nat.le_of_lt ((Nat.floor_lt (by positivity)).mpr hdiv)
  have hf1 : BKLNW.v2.f (Real.exp 30) ≤ 44 := by
    have h1 : (1 : ℝ) ≤ Real.exp 30 := by linarith [Real.add_one_le_exp (30 : ℝ)]
    have hb := bklnw_f_le h1
    rw [Real.log_exp] at hb
    exact le_trans hb (by exact_mod_cast hfloor)
  have hf2 : BKLNW.v2.f ((2 : ℝ) ^ (⌊(30 : ℝ) / Real.log 2⌋₊ + 1)) ≤ 45 := by
    set n : ℕ := ⌊(30 : ℝ) / Real.log 2⌋₊ + 1
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hb := bklnw_f_le h1
    have hlogpow : Real.log ((2 : ℝ) ^ n) / Real.log 2 = (n : ℝ) := by
      rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    rw [hlogpow, Nat.floor_natCast] at hb
    have hn45 : n ≤ 45 := by omega
    exact le_trans hb (by exact_mod_cast hn45)
  have hmax : max (BKLNW.v2.f (Real.exp 30))
      (BKLNW.v2.f ((2 : ℝ) ^ (⌊(30 : ℝ) / Real.log 2⌋₊ + 1))) ≤ 45 :=
    max_le (by linarith) hf2
  nlinarith

private theorem mid_regime_psi_bound
    (htable8 : BKLNW.v2.table8_psi_bound_above)
    {x : ℝ} (h19 : (10 : ℝ) ^ (19 : ℕ) < x) (h25 : x ≤ Real.exp 25000) :
    |Chebyshev.psi x - x| ≤ 1.93378e-8 * x := by
  have h40 : Real.exp 40 ≤ x := le_trans exp_40_le_ten_pow_19 h19.le
  have h := htable8 ((40 : ℕ), (1.93378e-8 : ℝ)) table8_row40_mem x (by simpa using h40) h25
  simpa using h

private theorem mid_regime_psi_sub_theta_bound
    (hcor51 : BKLNW.v2.corollary_5_1)
    {x : ℝ} (h19 : (10 : ℝ) ^ (19 : ℕ) < x) :
    Chebyshev.psi x - Chebyshev.theta x < 6e-8 * x := by
  have hxpos : (0 : ℝ) < x := lt_trans (by positivity) h19
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    linarith
  have h30 : Real.exp 30 ≤ x :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : (30 : ℝ) ≤ 40))
      (le_trans exp_40_le_ten_pow_19 h19.le)
  have h30_ub : (30 : ℝ) ≤ 38 * Real.log 10 := by linarith [one_le_log_ten]
  have hdiff := hcor51 30 (by norm_num) h30_ub x h30
  have hsq : x ^ ((1 : ℝ) / 2) ≤ x / (10 : ℝ) ^ (9 : ℕ) := by
    rw [← Real.sqrt_eq_rpow, le_div_iff₀ (by positivity)]
    have h18 : ((10 : ℝ) ^ (9 : ℕ)) ^ 2 ≤ x := by
      have : ((10 : ℝ) ^ (9 : ℕ)) ^ 2 ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
      linarith
    have hsq1 : (10 : ℝ) ^ (9 : ℕ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) hxpos.le]
      exact h18
    have hmul := mul_le_mul_of_nonneg_left hsq1 (Real.sqrt_nonneg x)
    rwa [Real.mul_self_sqrt hxpos.le] at hmul
  have hcube : x ^ ((1 : ℝ) / 3) ≤ x ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have ha2 : BKLNW.v2.a₂ 30 ≤ 50 := bklnw_a2_30_le
  have hcube_nonneg : (0 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hxpos.le _
  have hterm2 : BKLNW.v2.a₂ 30 * x ^ ((1 : ℝ) / 3) ≤ 50 * (x / (10 : ℝ) ^ (9 : ℕ)) :=
    calc BKLNW.v2.a₂ 30 * x ^ ((1 : ℝ) / 3)
        ≤ 50 * x ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_right ha2 hcube_nonneg
      _ ≤ 50 * x ^ ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hcube (by norm_num)
      _ ≤ 50 * (x / (10 : ℝ) ^ (9 : ℕ)) := mul_le_mul_of_nonneg_left hsq (by norm_num)
  have h109 : (10 : ℝ) ^ (9 : ℕ) = 1e9 := by norm_num
  rw [h109] at hsq hterm2
  linarith

/-! ### Part 4: Tail regime `(e²⁵⁰⁰⁰, ∞)` -/

private theorem tail_regime_classical {E : ℝ → ℝ} {A : ℝ}
    (hA : A ≤ 121.0961)
    (hE : HasClassicalBound E A (3 / 2) 2 5.5666305 2)
    {x : ℝ} (hx : Real.exp 25000 ≤ x) :
    E x < 0.0077629 / Real.log x := by
  have hx2 : (2 : ℝ) ≤ x := by
    have : (2 : ℝ) ≤ Real.exp 25000 := by linarith [Real.add_one_le_exp (25000 : ℝ)]
    linarith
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
  have h12 : (Real.log x / R) ^ ((1 : ℝ) / 2) = u :=
    (Real.sqrt_eq_rpow _).symm
  have hbound : E x ≤ 121.0961 * u ^ 3 * Real.exp (-2 * u) := by
    have h0 := hE x hx2
    unfold admissibleBound at h0
    rw [h32, h12] at h0
    have hfac : (0 : ℝ) ≤ u ^ 3 * Real.exp (-2 * u) := by positivity
    have hmono : A * (u ^ 3 * Real.exp (-2 * u)) ≤ 121.0961 * (u ^ 3 * Real.exp (-2 * u)) :=
      mul_le_mul_of_nonneg_right hA hfac
    linarith
  have hpow10 : (2 * u) ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp (2 * u) :=
    Real.pow_div_factorial_le_exp (2 * u) (by positivity) 10
  have hfac10 : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
  rw [hfac10] at hpow10
  have hu5 : (67 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu_ge 5
  have hu10 : (67 : ℝ) ^ 5 * u ^ 5 ≤ u ^ 10 := by
    have : u ^ 10 = u ^ 5 * u ^ 5 := by ring
    nlinarith [pow_pos hupos 5]
  have hexp_gt : 121.0961 * R * u ^ 5 < 0.0077629 * Real.exp (2 * u) := by
    have h2u10 : (2 * u) ^ 10 = 1024 * u ^ 10 := by ring
    rw [h2u10] at hpow10
    have hupos5 : (0 : ℝ) < u ^ 5 := pow_pos hupos 5
    norm_num [R] at hu10 ⊢
    nlinarith
  have hE2u : (0 : ℝ) < Real.exp (-2 * u) := Real.exp_pos _
  have hmul : 121.0961 * R * u ^ 5 * Real.exp (-2 * u)
      < 0.0077629 * (Real.exp (2 * u) * Real.exp (-2 * u)) := by
    have h := mul_lt_mul_of_pos_right hexp_gt hE2u
    linarith
  have hcancel : Real.exp (2 * u) * Real.exp (-2 * u) = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [hcancel, mul_one] at hmul
  rw [lt_div_iff₀ hLpos]
  calc E x * Real.log x
      ≤ (121.0961 * u ^ 3 * Real.exp (-2 * u)) * Real.log x :=
        mul_le_mul_of_nonneg_right hbound hLpos.le
    _ = 121.0961 * R * u ^ 5 * Real.exp (-2 * u) := by
        rw [hL_eq]; ring
    _ < 0.0077629 := hmul

end Schoenfeld1976.v2.Dev

open Schoenfeld1976.v2.Dev IEANTN Real

theorem Schoenfeld1976.v2.challenge_theta_log_upper_5_6a
    (buthe_v1_theorem_2_theta_lower : Buthe.v1.theorem_2_theta_lower)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14) :
    Schoenfeld1976.v2.theta_log_upper_5_6a := by
  intro _ x hx1
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := Real.log_pos hx1
  by_cases h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · have hlow := buthe_v1_theorem_2_theta_lower x hx1.le h19
    have hsqpos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hrhs : (0 : ℝ) < 0.0201384 * x / Real.log x := by positivity
    linarith
  · replace h19 : (10 : ℝ) ^ (19 : ℕ) < x := not_le.mp h19
    by_cases h25 : x ≤ Real.exp 25000
    · have hpsi := mid_regime_psi_bound bklnw_v2_table8_psi_bound_above h19 h25
      have hle : Chebyshev.theta x - x ≤ 1.93378e-8 * x := by
        have htp := Chebyshev.theta_le_psi x
        have hup := (abs_le.mp hpsi).2
        linarith
      have hLle : Real.log x ≤ 25000 := by
        rw [← Real.log_exp 25000]
        exact Real.log_le_log hxpos h25
      rw [lt_div_iff₀ hLpos]
      nlinarith
    · replace h25 : Real.exp 25000 < x := not_le.mp h25
      have htail := tail_regime_classical (le_refl _) fks2_v1_corollary_14 h25.le
      unfold Eθ at htail
      rw [div_lt_div_iff₀ hxpos hLpos] at htail
      have hup : Chebyshev.theta x - x ≤ |Chebyshev.theta x - x| := le_abs_self _
      rw [lt_div_iff₀ hLpos]
      nlinarith

theorem Schoenfeld1976.v2.challenge_psi_theta_log_5_6b
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi)
    (buthe_v1_theorem_2_theta_lower : Buthe.v1.theorem_2_theta_lower)
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta)
    (bklnw_v2_table8_psi_bound_above : BKLNW.v2.table8_psi_bound_above)
    (bklnw_v2_corollary_5_1 : BKLNW.v2.corollary_5_1)
    (fks_v3_psi_classical_bound : FKS.v3.psi_classical_bound)
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14) :
    Schoenfeld1976.v2.psi_theta_log_5_6b := by
  intro _ x hx22
  have hx1427 : (1427 : ℝ) < x := lt_of_lt_of_le exp_22_gt_1427 hx22
  have hxpos : (0 : ℝ) < x := by linarith
  have hLpos : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  by_cases h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · have hsqrt_lt := sqrt_regime_bound hx22
    have hpsi_b := buthe_v1_theorem_2_psi x (by linarith) h19
    rw [abs_sub_comm] at hpsi_b
    have hth_lo := buthe_v1_theorem_2_theta_lower x (by linarith) h19
    have hth_hi := buthe_v4_theorem_2_theta x hx1427 h19
    have hsq_pos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hth_abs : |Chebyshev.theta x - x| ≤ 1.94 * Real.sqrt x := by
      rw [abs_le]
      constructor <;> linarith
    constructor
    · linarith
    · linarith
  · replace h19 : (10 : ℝ) ^ (19 : ℕ) < x := not_le.mp h19
    by_cases h25 : x ≤ Real.exp 25000
    · have hpsi := mid_regime_psi_bound bklnw_v2_table8_psi_bound_above h19 h25
      have hdiff := mid_regime_psi_sub_theta_bound bklnw_v2_corollary_5_1 h19
      have htp := Chebyshev.theta_le_psi x
      have hth_abs : |Chebyshev.theta x - x| < (1.93378e-8 + 6e-8) * x := by
        have habs := abs_le.mp hpsi
        rw [abs_lt]
        constructor <;> linarith
      have hLle : Real.log x ≤ 25000 := by
        rw [← Real.log_exp 25000]
        exact Real.log_le_log hxpos h25
      constructor
      · rw [lt_div_iff₀ hLpos]
        nlinarith
      · rw [lt_div_iff₀ hLpos]
        nlinarith
    · replace h25 : Real.exp 25000 < x := not_le.mp h25
      have hpsi_t := tail_regime_classical (by norm_num) fks_v3_psi_classical_bound h25.le
      have hth_t := tail_regime_classical (le_refl _) fks2_v1_corollary_14 h25.le
      unfold Eψ at hpsi_t
      unfold Eθ at hth_t
      rw [div_lt_div_iff₀ hxpos hLpos] at hpsi_t hth_t
      constructor
      · rw [lt_div_iff₀ hLpos]; linarith
      · rw [lt_div_iff₀ hLpos]; linarith
