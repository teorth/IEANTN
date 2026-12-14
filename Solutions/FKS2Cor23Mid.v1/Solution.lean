/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import SmallGrid
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.CH2.v1.Conclusions
import IEANTN.Nodes.FKS2.v1.Conclusions
import IEANTN.Nodes.FKS2.v2.Conclusions
import IEANTN.Nodes.FKS2Cor23Mid.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Solution to `FKS2Cor23Mid.v1`

Proves `FKS2Cor23Mid.v1.challenge_corollary_23_mid_range`:
`∀ x ∈ Set.Icc (Real.exp 6) (Real.exp 20000), Eπ x ≤ margin 0 * admissibleBound 0.826 0.25 1 5.5666305 x`.

The proof splits `[e⁶, e²⁰⁰⁰⁰]` into three regimes:
1. `[e⁶, e^{8.5}]`: verified directly by kernel-checked `Nat` arithmetic in `SmallGrid.lean`.
2. `[e^{8.5}, e^{11.5}]`: `FKS2.v2.theorem_3` applied with `A = 0.45`, `B = 3/2`, `C = 1.6`,
   `R = 5.5666305`, `x₀ = e⁷`, `x₁ = e^{8.5}`, giving `μ_asymp ≤ 0.58`.
3. `[e^{11.5}, e^{20000}]`: `FKS2.v2.theorem_3` applied with `A = 0.18`, `B = 3/2`, `C = 1.6`,
   `R = 5.5666305`, `x₀ = e^{8.5}`, `x₁ = e^{11.5}`, giving `μ_asymp ≤ 0.22`, followed by an
   elementary `n = 8` Taylor-series two-square dominance proof valid for all `x ≥ e^{11.5}`.

The classical `Eθ` bounds feeding both `FKS2.v2.theorem_3` calls combine:
- `Buthe.v1.theorem_2_psi` + `BKLNW.v2.corollary_5_1` (`b = 7`, `a₂ 7 ≤ 4`) on `[x₀, 10¹⁹]`,
- `CH2.v1.corollary_1_3_psi` + `BKLNW.v2.corollary_5_1` (`b = 40`, `a₂ 40 ≤ 60`) on `[10¹⁹, e¹⁶⁰⁰]`,
- `FKS2.v1.corollary_14` on `[e¹⁶⁰⁰, ∞)`.
-/

namespace FKS2Cor23MidSol

open Real IEANTN
open scoped Chebyshev

/-! ### Elementary exponential & algebraic helpers -/

private lemma exp_ge_taylor5 {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_ge_pow_mul_taylor5 (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (2.7182818283 : ℝ) ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24)
      ≤ Real.exp ((n : ℝ) + r) := by
  have hn : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [Real.exp_add, hn]
  have he : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have hpow : (2.7182818283 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) he n
  have ht : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := exp_ge_taylor5 hr
  have htnn : 0 ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by positivity
  exact mul_le_mul hpow ht htnn (pow_nonneg (Real.exp_pos 1).le n)

private lemma exp_le_pow_of_nat (n : ℕ) : Real.exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n

private lemma exp_le_taylor5_of_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 * (6 / 5 / 120) := by
  have hbd := Real.exp_bound (x := r) (n := 5) (by rw [abs_of_nonneg hr0]; exact hr1) (by norm_num)
  have hle := (abs_sub_le_iff.mp hbd).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hle
  simp only [Nat.factorial] at hle
  rw [abs_of_nonneg hr0] at hle
  norm_num at hle
  linarith

private lemma exp_neg_le_of_ge {a c : ℝ} (hc : 0 < c) (hge : c ≤ Real.exp a) :
    Real.exp (-a) ≤ 1 / c := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hc hge

private lemma exp_neg_ge_of_le' {a c : ℝ} (hle : Real.exp a ≤ c) :
    1 / c ≤ Real.exp (-a) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos a) hle

private lemma exp_43_le_ten_pow_19 : Real.exp 43 ≤ (10 : ℝ) ^ (19 : ℕ) := by
  have h := exp_le_pow_of_nat 43
  have hnum : (2.7182818286 : ℝ) ^ 43 ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
  exact (by simpa using h : Real.exp 43 ≤ (2.7182818286 : ℝ) ^ 43).trans hnum

private lemma two_le_log_ten : (2 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 10)]
  have h := exp_le_pow_of_nat 2
  have hnum : (2.7182818286 : ℝ) ^ 2 ≤ (10 : ℝ) := by norm_num
  exact (by simpa using h : Real.exp 2 ≤ (2.7182818286 : ℝ) ^ 2).trans hnum

private lemma eleven_lt_exp_7 : (11 : ℝ) < Real.exp 7 := by
  have h := exp_ge_pow_mul_taylor5 7 (r := 0) (by norm_num)
  norm_num at h
  linarith

private lemma rpow_neg_half_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 : ℝ) / 2) = Real.exp (-(Real.log x / 2)) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

private lemma rpow_neg_two_thirds_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(2 : ℝ) / 3) = Real.exp (-(2 * Real.log x / 3)) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

private lemma rpow_three_halves_eq {y : ℝ} (hy : 0 ≤ y) :
    y ^ ((3 : ℝ) / 2) = (Real.sqrt y) ^ 3 := by
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  rw [show (3 : ℝ) / 2 = (1 / 2) * (3 : ℕ) by norm_num, Real.rpow_mul hy,
    ← Real.sqrt_eq_rpow, Real.rpow_natCast]

private lemma admissibleBound_B32 (A C R x : ℝ) (hR : 0 < R) (hx : 1 ≤ x) :
    admissibleBound A (3 / 2) C R x =
      A * (Real.sqrt (Real.log x / R)) ^ 3 * Real.exp (-C * Real.sqrt (Real.log x / R)) := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hw : 0 ≤ Real.log x / R := div_nonneg hlog hR.le
  unfold admissibleBound
  rw [rpow_three_halves_eq hw, ← Real.sqrt_eq_rpow]

/-! ### Explicit upper bounds on `BKLNW.v2.a₂ 7` and `BKLNW.v2.a₂ 40` -/

private lemma bklnw_f_le_of_ge_exp7 {z : ℝ} (hz : Real.exp 7 ≤ z)
    (hfl : ⌊Real.log z / Real.log 2⌋₊ ≤ 11) :
    BKLNW.v2.f z ≤ 3.88 := by
  have hzpos : 0 < z := lt_of_lt_of_le (Real.exp_pos 7) hz
  have hlogz : (7 : ℝ) ≤ Real.log z := by
    rw [← Real.log_exp 7]; exact Real.log_le_log (Real.exp_pos 7) hz
  have hz1 : (1 : ℝ) ≤ z := by
    have : (1 : ℝ) ≤ Real.exp 7 := Real.one_le_exp (by norm_num)
    exact this.trans hz
  unfold BKLNW.v2.f
  have hsub : Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊ ⊆ Finset.Icc 3 11 :=
    Finset.Icc_subset_Icc_right hfl
  have hsum_le :
      ∑ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
        ≤ ∑ k ∈ Finset.Icc (3 : ℕ) 11, z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg hzpos.le _
  have hterm : ∀ k ∈ Finset.Icc (3 : ℕ) 11,
      z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤
        if k = 3 then (1 : ℝ)
        else if k = 4 then 0.56
        else if k = 5 then 0.40
        else 0.32 := by
    intro k hk
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_le : ∀ {e : ℝ}, e ≤ 0 → z ^ e ≤ Real.exp (7 * e) := by
      intro e he
      rw [Real.rpow_def_of_pos hzpos]
      exact Real.exp_le_exp.mpr (by nlinarith)
    by_cases h3 : k = 3
    · subst h3; norm_num
    · by_cases h4 : k = 4
      · subst h4
        simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
        have h1 : z ^ ((1 : ℝ) / (4 : ℕ) - 1 / 3) ≤ Real.exp (-(7 / 12 : ℝ)) := by
          have := hpow_le (e := (1 : ℝ) / (4 : ℕ) - 1 / 3) (by norm_num)
          convert this using 2; norm_num
        have h2 : (1 : ℝ) / 0.56 ≤ Real.exp (7 / 12 : ℝ) := by
          have ht := exp_ge_taylor5 (r := (7 : ℝ) / 12) (by norm_num)
          norm_num at ht ⊢; linarith
        exact h1.trans (by
          have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.56) h2
          norm_num at this ⊢; linarith)
      · by_cases h5 : k = 5
        · subst h5
          simp only [show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]
          have h1 : z ^ ((1 : ℝ) / (5 : ℕ) - 1 / 3) ≤ Real.exp (-(14 / 15 : ℝ)) := by
            have := hpow_le (e := (1 : ℝ) / (5 : ℕ) - 1 / 3) (by norm_num)
            convert this using 2; norm_num
          have h2 : (1 : ℝ) / 0.40 ≤ Real.exp (14 / 15 : ℝ) := by
            have ht := exp_ge_taylor5 (r := (14 : ℝ) / 15) (by norm_num)
            norm_num at ht ⊢; linarith
          exact h1.trans (by
            have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.40) h2
            norm_num at this ⊢; linarith)
        · have hk6 : 6 ≤ k := by omega
          simp only [h3, h4, h5, ↓reduceIte]
          have he : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ -(1 / 6 : ℝ) := by
            have hk6' : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
            have hinv : (1 : ℝ) / (k : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hk6'
            linarith
          have h1 : z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤ z ^ (-(1 / 6 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hz1 he
          have h2 : z ^ (-(1 / 6 : ℝ)) ≤ Real.exp (-(7 / 6 : ℝ)) := by
            have := hpow_le (e := -(1 / 6 : ℝ)) (by norm_num)
            convert this using 2; ring
          have h3' : (1 : ℝ) / 0.32 ≤ Real.exp (7 / 6 : ℝ) := by
            have ht := exp_ge_taylor5 (r := (7 : ℝ) / 6) (by norm_num)
            norm_num at ht ⊢; linarith
          exact (h1.trans h2).trans (by
            have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.32) h3'
            norm_num at this ⊢; linarith)
  have hsum2 := Finset.sum_le_sum hterm
  have hval : (∑ k ∈ Finset.Icc 3 11,
      if k = 3 then (1 : ℝ) else if k = 4 then 0.56 else if k = 5 then 0.40 else 0.32) = 3.88 := by
    norm_num [Finset.sum_Icc_succ_top]
  linarith

private lemma bklnw_a2_7_le : BKLNW.v2.a₂ 7 ≤ 4 := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hfl7 : ⌊(7 : ℝ) / Real.log 2⌋₊ ≤ 10 := by
    have hlt : (7 : ℝ) / Real.log 2 < 11 := by
      rw [div_lt_iff₀ hlog2_pos]; linarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt))
  have hf1 : BKLNW.v2.f (Real.exp 7) ≤ 3.88 := by
    refine bklnw_f_le_of_ge_exp7 le_rfl ?_
    rw [Real.log_exp]
    omega
  have hf2 : BKLNW.v2.f ((2 : ℝ) ^ (⌊(7 : ℝ) / Real.log 2⌋₊ + 1)) ≤ 3.88 := by
    have hge : Real.exp 7 ≤ (2 : ℝ) ^ (⌊(7 : ℝ) / Real.log 2⌋₊ + 1) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (⌊(7 : ℝ) / Real.log 2⌋₊ + 1))]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_pow]
      have hlt := Nat.lt_floor_add_one ((7 : ℝ) / Real.log 2)
      have hmul := (div_lt_iff₀ hlog2_pos).mp hlt
      push_cast
      linarith
    refine bklnw_f_le_of_ge_exp7 hge ?_
    rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne', Nat.floor_natCast]
    omega
  unfold BKLNW.v2.a₂
  have hmax : max (BKLNW.v2.f (Real.exp 7)) (BKLNW.v2.f ((2 : ℝ) ^ (⌊(7 : ℝ) / Real.log 2⌋₊ + 1))) ≤ 3.88 :=
    max_le hf1 hf2
  nlinarith

private lemma bklnw_f_le_nat_bound {z : ℝ} (hz : 1 ≤ z) {N : ℕ}
    (hfl : ⌊Real.log z / Real.log 2⌋₊ ≤ N) :
    BKLNW.v2.f z ≤ (N : ℝ) := by
  unfold BKLNW.v2.f
  have h1 : ∀ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊,
      z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤ 1 := by
    intro k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have he : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ 0 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hz he
  have hsum : (∑ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3))
      ≤ ∑ _k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, (1 : ℝ) := Finset.sum_le_sum h1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at hsum
  have hle : (⌊Real.log z / Real.log 2⌋₊ + 1 - 3 : ℕ) ≤ N := by omega
  have hle' : ((⌊Real.log z / Real.log 2⌋₊ + 1 - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
  linarith

private lemma bklnw_a2_40_le : BKLNW.v2.a₂ 40 ≤ 60 := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hfl40 : ⌊(40 : ℝ) / Real.log 2⌋₊ ≤ 57 := by
    have hlt : (40 : ℝ) / Real.log 2 < 58 := by
      rw [div_lt_iff₀ hlog2_pos]; linarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr (by exact_mod_cast hlt))
  have hf1 : BKLNW.v2.f (Real.exp 40) ≤ 58 := by
    have h := bklnw_f_le_nat_bound (z := Real.exp 40) (N := 58) (Real.one_le_exp (by norm_num))
      (by rw [Real.log_exp]; omega)
    norm_num at h; exact h
  have hf2 : BKLNW.v2.f ((2 : ℝ) ^ (⌊(40 : ℝ) / Real.log 2⌋₊ + 1)) ≤ 58 := by
    have h := bklnw_f_le_nat_bound (z := (2 : ℝ) ^ (⌊(40 : ℝ) / Real.log 2⌋₊ + 1)) (N := 58)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      (by rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne', Nat.floor_natCast]; omega)
    norm_num at h; exact h
  unfold BKLNW.v2.a₂
  have hmax : max (BKLNW.v2.f (Real.exp 40)) (BKLNW.v2.f ((2 : ℝ) ^ (⌊(40 : ℝ) / Real.log 2⌋₊ + 1))) ≤ 58 :=
    max_le hf1 hf2
  nlinarith

/-! ### Sharper elementary Dawson upper bound `D₊(v) ≤ 36 e^{-v²} + 4/(7v)` for `v ≥ 2` -/

private lemma continuous_exp_sq : Continuous fun t : ℝ => Real.exp (t ^ 2) :=
  Real.continuous_exp.comp (continuous_pow 2)

private lemma integral_exp_sq_0_2_le : (∫ t in (0 : ℝ)..(2 : ℝ), Real.exp (t ^ 2)) ≤ 36 := by
  have hsp1 : (∫ t in (0 : ℝ)..(2 : ℝ), Real.exp (t ^ 2)) =
      (∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (t ^ 2)) + ∫ t in (1 : ℝ)..(2 : ℝ), Real.exp (t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_exp_sq.intervalIntegrable _ _) (continuous_exp_sq.intervalIntegrable _ _)).symm
  have hsp2 : (∫ t in (1 : ℝ)..(2 : ℝ), Real.exp (t ^ 2)) =
      (∫ t in (1 : ℝ)..(1.5 : ℝ), Real.exp (t ^ 2)) + ∫ t in (1.5 : ℝ)..(2 : ℝ), Real.exp (t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_exp_sq.intervalIntegrable _ _) (continuous_exp_sq.intervalIntegrable _ _)).symm
  have h1 : (∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (t ^ 2)) ≤ Real.exp 1 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (continuous_exp_sq.intervalIntegrable _ _)
      ((continuous_const (y := Real.exp 1)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    simpa using h
  have h2 : (∫ t in (1 : ℝ)..(1.5 : ℝ), Real.exp (t ^ 2)) ≤ 0.5 * Real.exp 2.25 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 1.5)
      (continuous_exp_sq.intervalIntegrable _ _)
      ((continuous_const (y := Real.exp 2.25)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have h3 : (∫ t in (1.5 : ℝ)..(2 : ℝ), Real.exp (t ^ 2)) ≤ 0.5 * Real.exp 4 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (1.5 : ℝ) ≤ 2)
      (continuous_exp_sq.intervalIntegrable _ _)
      ((continuous_const (y := Real.exp 4)).intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 2.72 ^ 2 := by
    have := exp_le_pow_of_nat 2; norm_num at this ⊢; linarith
  have he4 : Real.exp 4 ≤ 2.72 ^ 4 := by
    have := exp_le_pow_of_nat 4; norm_num at this ⊢; linarith
  have he025 : Real.exp 0.25 ≤ 1.29 := by
    have := exp_le_taylor5_of_unit (r := (0.25 : ℝ)) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have he225 : Real.exp 2.25 ≤ 2.72 ^ 2 * 1.29 := by
    rw [show (2.25 : ℝ) = 2 + 0.25 by norm_num, Real.exp_add]
    exact mul_le_mul he2 he025 (Real.exp_pos _).le (by norm_num)
  rw [hsp1, hsp2]
  nlinarith

private lemma integral_exp_sq_tail_le {v : ℝ} (hv : 2 ≤ v) :
    (∫ t in (2 : ℝ)..v, Real.exp (t ^ 2)) ≤ 4 * Real.exp (v ^ 2) / (7 * v) := by
  have hvpos : (0 : ℝ) < v := by linarith
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) v,
      HasDerivAt (fun s : ℝ => Real.exp (s ^ 2) / (2 * s))
        (Real.exp (t ^ 2) * (1 - 1 / (2 * t ^ 2))) t := by
    intro t ht
    rw [Set.uIcc_of_le hv] at ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hE : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2)) (Real.exp (t ^ 2) * (2 * t)) t := hsq.exp
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine (hE.div hlin (by positivity)).congr_deriv ?_
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (t ^ 2) * (1 - 1 / (2 * t ^ 2))) (Set.uIcc 2 v) := by
    rw [Set.uIcc_of_le hv]
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have hne2 : (2 : ℝ) * t ^ 2 ≠ 0 := by positivity
    exact ((continuous_exp_sq.continuousAt).mul
      (continuousAt_const.sub (continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_id).pow 2)) hne2))).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hpt : ∀ t ∈ Set.Icc (2 : ℝ) v,
      Real.exp (t ^ 2) ≤ 8 / 7 * (Real.exp (t ^ 2) * (1 - 1 / (2 * t ^ 2))) := by
    intro t ht
    have ht2 : (2 : ℝ) ≤ t := ht.1
    have hb : (7 : ℝ) / 8 ≤ 1 - 1 / (2 * t ^ 2) := by
      have h4 : (4 : ℝ) ≤ t ^ 2 := by nlinarith
      have : 1 / (2 * t ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    nlinarith [Real.exp_pos (t ^ 2), hb]
  have hmono : (∫ t in (2 : ℝ)..v, Real.exp (t ^ 2))
      ≤ ∫ t in (2 : ℝ)..v, 8 / 7 * (Real.exp (t ^ 2) * (1 - 1 / (2 * t ^ 2))) :=
    intervalIntegral.integral_mono_on hv (continuous_exp_sq.intervalIntegrable _ _)
      ((continuousOn_const.mul hcont).intervalIntegrable) hpt
  rw [intervalIntegral.integral_const_mul, hFTC] at hmono
  have hF2 : (0 : ℝ) ≤ Real.exp ((2 : ℝ) ^ 2) / (2 * 2) := by positivity
  have hid : 8 / 7 * (Real.exp (v ^ 2) / (2 * v)) = 4 * Real.exp (v ^ 2) / (7 * v) := by
    field_simp; ring
  linarith [hmono, hF2, hid]

private lemma dawson_le_36 {v : ℝ} (hv : 2 ≤ v) :
    FKS2.v2.dawson v ≤ 36 * Real.exp (-v ^ 2) + 4 / (7 * v) := by
  have hvpos : (0 : ℝ) < v := by linarith
  have hsplit : (∫ t in (0 : ℝ)..v, Real.exp (t ^ 2)) =
      (∫ t in (0 : ℝ)..(2 : ℝ), Real.exp (t ^ 2)) + ∫ t in (2 : ℝ)..v, Real.exp (t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (continuous_exp_sq.intervalIntegrable _ _) (continuous_exp_sq.intervalIntegrable _ _)).symm
  have hexp : (0 : ℝ) < Real.exp (-v ^ 2) := Real.exp_pos _
  unfold FKS2.v2.dawson
  rw [hsplit, mul_add]
  have h1 : Real.exp (-v ^ 2) * (∫ t in (0 : ℝ)..(2 : ℝ), Real.exp (t ^ 2))
      ≤ 36 * Real.exp (-v ^ 2) := by
    have := mul_le_mul_of_nonneg_left integral_exp_sq_0_2_le hexp.le
    linarith
  have h2 : Real.exp (-v ^ 2) * (∫ t in (2 : ℝ)..v, Real.exp (t ^ 2)) ≤ 4 / (7 * v) := by
    have htail := mul_le_mul_of_nonneg_left (integral_exp_sq_tail_le hv) hexp.le
    have hcancel : Real.exp (-v ^ 2) * Real.exp (v ^ 2) = 1 := by rw [← Real.exp_add]; simp
    have hc : Real.exp (-v ^ 2) * (4 * Real.exp (v ^ 2) / (7 * v)) = 4 / (7 * v) := by
      rw [show Real.exp (-v ^ 2) * (4 * Real.exp (v ^ 2) / (7 * v))
          = (Real.exp (-v ^ 2) * Real.exp (v ^ 2)) * (4 / (7 * v)) by ring, hcancel, one_mul]
    linarith
  linarith

/-! ### Master `Eθ` bounds across `[e⁷, ∞)` and `[e^{8.5}, ∞)` -/

private lemma etheta_le_buthe_bklnw
    (hbuthe : Buthe.v1.theorem_2_psi) (hbk : BKLNW.v2.corollary_5_1)
    {x : ℝ} (hlo : Real.exp 7 ≤ x) (hhi : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Eθ x ≤ 1.95 * x ^ (-(1 : ℝ) / 2) + 4 * x ^ (-(2 : ℝ) / 3) := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 7) hlo
  have h11 : 11 < x := lt_of_lt_of_le eleven_lt_exp_7 hlo
  have hpsi : |x - Chebyshev.psi x| ≤ 0.94 * Real.sqrt x := hbuthe x h11 hhi
  have h7hi : (7 : ℝ) ≤ 38 * Real.log 10 := by linarith [two_le_log_ten]
  have hpt : Chebyshev.psi x - Chebyshev.theta x <
      (1 + 1.93378e-8) * x ^ ((1 : ℝ) / 2) + BKLNW.v2.a₂ 7 * x ^ ((1 : ℝ) / 3) :=
    hbk 7 le_rfl h7hi x hlo
  have hth_le : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hdiff_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := sub_nonneg.mpr hth_le
  have hdiff_le : Chebyshev.psi x - Chebyshev.theta x ≤
      1.01 * x ^ ((1 : ℝ) / 2) + 4 * x ^ ((1 : ℝ) / 3) := by
    have ha := bklnw_a2_7_le
    have hpow2 : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hxpos.le _
    have hpow3 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have hsq : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  have htri : |Chebyshev.theta x - x| ≤ 1.95 * x ^ ((1 : ℝ) / 2) + 4 * x ^ ((1 : ℝ) / 3) := by
    have heq : Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by
      ring
    have habs1 : |Chebyshev.psi x - x| ≤ 0.94 * x ^ ((1 : ℝ) / 2) := by
      rw [abs_sub_comm, ← hsq]; exact hpsi
    have habs2 : |Chebyshev.psi x - Chebyshev.theta x| ≤ 1.01 * x ^ ((1 : ℝ) / 2) + 4 * x ^ ((1 : ℝ) / 3) := by
      rw [abs_of_nonneg hdiff_nn]; exact hdiff_le
    calc |Chebyshev.theta x - x|
        = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by rw [heq]
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ ≤ 1.95 * x ^ ((1 : ℝ) / 2) + 4 * x ^ ((1 : ℝ) / 3) := by linarith
  have hdiv : |Chebyshev.theta x - x| / x ≤
      (1.95 * x ^ ((1 : ℝ) / 2) + 4 * x ^ ((1 : ℝ) / 3)) / x :=
    div_le_div_of_nonneg_right htri hxpos.le
  have hr1 : x ^ ((1 : ℝ) / 2) / x = x ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = (1 : ℝ) / 2 - 1 by norm_num, Real.rpow_sub hxpos, Real.rpow_one]
  have hr2 : x ^ ((1 : ℝ) / 3) / x = x ^ (-(2 : ℝ) / 3) := by
    rw [show (-(2 : ℝ) / 3) = (1 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub hxpos, Real.rpow_one]
  unfold Eθ
  calc |Chebyshev.theta x - x| / x
      ≤ (1.95 * x ^ ((1 : ℝ) / 2) + 4 * x ^ ((1 : ℝ) / 3)) / x := hdiv
    _ = 1.95 * (x ^ ((1 : ℝ) / 2) / x) + 4 * (x ^ ((1 : ℝ) / 3) / x) := by ring
    _ = 1.95 * x ^ (-(1 : ℝ) / 2) + 4 * x ^ (-(2 : ℝ) / 3) := by rw [hr1, hr2]

private lemma etheta_le_ch2_bklnw
    (hch2 : CH2.v1.corollary_1_3_psi) (hbk : BKLNW.v2.corollary_5_1)
    {x : ℝ} (hlo : (10 : ℝ) ^ (19 : ℕ) ≤ x) :
    Eθ x ≤ 4 / (3 * (10 : ℝ) ^ (12 : ℕ)) +
      114.68 * x ^ (-(1 : ℝ) / 2) + 60 * x ^ (-(2 : ℝ) / 3) := by
  have hxpos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    exact this.trans hlo
  have hx40 : Real.exp 40 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (40 : ℝ) ≤ 43)).trans (exp_43_le_ten_pow_19.trans hlo)
  have hpsi : |Chebyshev.psi x - x| ≤
      Real.pi / (3 * (10 : ℝ) ^ (12 : ℕ)) * x + 113.67 * Real.sqrt x := hch2 x hx1
  have hpsi' : |Chebyshev.psi x - x| ≤
      4 / (3 * (10 : ℝ) ^ (12 : ℕ)) * x + 113.67 * x ^ ((1 : ℝ) / 2) := by
    have hpi : Real.pi / (3 * (10 : ℝ) ^ (12 : ℕ)) * x ≤ 4 / (3 * (10 : ℝ) ^ (12 : ℕ)) * x := by
      have hp4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      gcongr
    rw [Real.sqrt_eq_rpow] at hpsi
    linarith
  have h40hi : (40 : ℝ) ≤ 38 * Real.log 10 := by linarith [two_le_log_ten]
  have hpt : Chebyshev.psi x - Chebyshev.theta x <
      (1 + 1.93378e-8) * x ^ ((1 : ℝ) / 2) + BKLNW.v2.a₂ 40 * x ^ ((1 : ℝ) / 3) :=
    hbk 40 (by norm_num) h40hi x hx40
  have hdiff_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hdiff_le : Chebyshev.psi x - Chebyshev.theta x ≤
      1.01 * x ^ ((1 : ℝ) / 2) + 60 * x ^ ((1 : ℝ) / 3) := by
    have ha := bklnw_a2_40_le
    have hpow2 : 0 ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hxpos.le _
    have hpow3 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hxpos.le _
    nlinarith
  have htri : |Chebyshev.theta x - x| ≤
      4 / (3 * (10 : ℝ) ^ (12 : ℕ)) * x + 114.68 * x ^ ((1 : ℝ) / 2) + 60 * x ^ ((1 : ℝ) / 3) := by
    have heq : Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by
      ring
    calc |Chebyshev.theta x - x|
        = |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)| := by rw [heq]
      _ ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ = |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
            rw [abs_of_nonneg hdiff_nn]
      _ ≤ 4 / (3 * (10 : ℝ) ^ (12 : ℕ)) * x + 114.68 * x ^ ((1 : ℝ) / 2) +
            60 * x ^ ((1 : ℝ) / 3) := by linarith
  have hdiv := div_le_div_of_nonneg_right htri hxpos.le
  have hr1 : x ^ ((1 : ℝ) / 2) / x = x ^ (-(1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = (1 : ℝ) / 2 - 1 by norm_num, Real.rpow_sub hxpos, Real.rpow_one]
  have hr2 : x ^ ((1 : ℝ) / 3) / x = x ^ (-(2 : ℝ) / 3) := by
    rw [show (-(2 : ℝ) / 3) = (1 : ℝ) / 3 - 1 by norm_num, Real.rpow_sub hxpos, Real.rpow_one]
  unfold Eθ
  calc |Chebyshev.theta x - x| / x
      ≤ (4 / (3 * (10 : ℝ) ^ (12 : ℕ)) * x + 114.68 * x ^ ((1 : ℝ) / 2) +
          60 * x ^ ((1 : ℝ) / 3)) / x := hdiv
    _ = 4 / (3 * (10 : ℝ) ^ (12 : ℕ)) * (x / x) + 114.68 * (x ^ ((1 : ℝ) / 2) / x) +
          60 * (x ^ ((1 : ℝ) / 3) / x) := by ring
    _ = 4 / (3 * (10 : ℝ) ^ (12 : ℕ)) + 114.68 * x ^ (-(1 : ℝ) / 2) +
          60 * x ^ (-(2 : ℝ) / 3) := by rw [div_self hxpos.ne', mul_one, hr1, hr2]

/-- On `[10¹⁹, e¹⁶⁰⁰]`, `CH2` + `BKLNW` easily sits below `admissibleBound 0.18 (3/2) 1.6 R x`. -/
private lemma etheta_classical_mid
    (hch2 : CH2.v1.corollary_1_3_psi) (hbk : BKLNW.v2.corollary_5_1)
    {x : ℝ} (hlo : (10 : ℝ) ^ (19 : ℕ) ≤ x) (hhi : x ≤ Real.exp 1600) :
    Eθ x ≤ admissibleBound 0.18 (3 / 2) 1.6 5.5666305 x := by
  have hxpos : 0 < x := by positivity
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (19 : ℕ) := by norm_num
    exact this.trans hlo
  have hlog43 : (43 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 43]
    exact Real.log_le_log (Real.exp_pos 43) (exp_43_le_ten_pow_19.trans hlo)
  have hlog1600 : Real.log x ≤ 1600 := by
    rw [← Real.log_exp 1600]
    exact Real.log_le_log hxpos hhi
  have hbase := etheta_le_ch2_bklnw hch2 hbk hlo
  rw [rpow_neg_half_eq hxpos, rpow_neg_two_thirds_eq hxpos] at hbase
  rw [admissibleBound_B32 0.18 1.6 5.5666305 x (by norm_num) hx1]
  set u := Real.sqrt (Real.log x / 5.5666305)
  by_cases h55 : Real.log x ≤ 55
  · -- Sub-box `[10¹⁹, e⁵⁵]`: `Eθ ≤ 1.4e-12 + 114.68 e^{-21.5} + 60 e^{-28.6} ≤ 1e-7`,
    -- while `0.18 * u³ * e^{-1.6 u} ≥ 0.18 * 2.77³ * e^{-6} ≥ 0.009`.
    have hexp21 : (2 : ℝ) ^ 30 ≤ Real.exp (Real.log x / 2) := by
      have h1 : Real.exp 21 ≤ Real.exp (Real.log x / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 := exp_ge_pow_mul_taylor5 21 (r := 0) (by norm_num)
      norm_num at h2 ⊢; linarith
    have hexp28 : (2 : ℝ) ^ 30 ≤ Real.exp (2 * Real.log x / 3) := by
      have h1 : Real.exp 21 ≤ Real.exp (2 * Real.log x / 3) := Real.exp_le_exp.mpr (by linarith)
      have h2 := exp_ge_pow_mul_taylor5 21 (r := 0) (by norm_num)
      norm_num at h2 ⊢; linarith
    have he1 := exp_neg_le_of_ge (by positivity : (0 : ℝ) < (2 : ℝ) ^ 30) hexp21
    have he2 := exp_neg_le_of_ge (by positivity : (0 : ℝ) < (2 : ℝ) ^ 30) hexp28
    have hu_lo : (2.77 : ℝ) ≤ u := by
      have h := Real.sqrt_le_sqrt (show (2.77 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
        rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.77)] at h
    have hu_hi : u ≤ 3.15 := by
      have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ (3.15 : ℝ) ^ 2 by
        rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.15)] at h
    have hexp_lo : 1 / (2.7182818286 : ℝ) ^ 6 ≤ Real.exp (-1.6 * u) := by
      have hle : Real.exp (1.6 * u) ≤ (2.7182818286 : ℝ) ^ 6 :=
        (Real.exp_le_exp.mpr (by linarith : 1.6 * u ≤ (6 : ℕ))).trans (exp_le_pow_of_nat 6)
      have h1 := exp_neg_ge_of_le' hle
      convert h1 using 2; ring
    have hu3 : (2.77 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
    have hlow : (0.005 : ℝ) ≤ 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by
      have hmul : 0.18 * (2.77 : ℝ) ^ 3 * (1 / (2.7182818286 : ℝ) ^ 6)
          ≤ 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by
        gcongr
      norm_num at hmul ⊢; linarith
    have hup : Eθ x ≤ 0.005 := by
      norm_num at he1 he2 hbase
      linarith
    linarith
  · have h55' : (55 : ℝ) ≤ Real.log x := le_of_not_ge h55
    by_cases h70 : Real.log x ≤ 70
    · -- Sub-box `[e⁵⁵, e⁷⁰]`: `Eθ ≤ 1.4e-12 + 114.68 e^{-27.5} + 60 e^{-36} ≤ 1e-9`,
      -- while `0.18 * u³ * e^{-1.6 u} ≥ 0.18 * 3.14³ * e^{-6} ≥ 0.01`.
      have hexp27 : (8 : ℝ) * 10 ^ 11 ≤ Real.exp (Real.log x / 2) := by
        have h1 : Real.exp ((27 : ℕ) + 0.5) ≤ Real.exp (Real.log x / 2) :=
          Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_ge_pow_mul_taylor5 27 (r := 0.5) (by norm_num)
        have h2' : (8 : ℝ) * 10 ^ 11 ≤ Real.exp ((27 : ℕ) + 0.5) := by
          have hnum : (8 : ℝ) * 10 ^ 11 ≤
              (2.7182818283 : ℝ) ^ 27 * (1 + 0.5 + 0.5 ^ 2 / 2 + 0.5 ^ 3 / 6 + 0.5 ^ 4 / 24) := by
            norm_num
          exact hnum.trans h2
        exact h2'.trans h1
      have hexp36 : (8 : ℝ) * 10 ^ 11 ≤ Real.exp (2 * Real.log x / 3) := by
        have h1 : Real.exp ((27 : ℕ) + 0.5) ≤ Real.exp (2 * Real.log x / 3) :=
          Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_ge_pow_mul_taylor5 27 (r := 0.5) (by norm_num)
        have h2' : (8 : ℝ) * 10 ^ 11 ≤ Real.exp ((27 : ℕ) + 0.5) := by
          have hnum : (8 : ℝ) * 10 ^ 11 ≤
              (2.7182818283 : ℝ) ^ 27 * (1 + 0.5 + 0.5 ^ 2 / 2 + 0.5 ^ 3 / 6 + 0.5 ^ 4 / 24) := by
            norm_num
          exact hnum.trans h2
        exact h2'.trans h1
      have he1 := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 8 * 10 ^ 11) hexp27
      have he2 := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 8 * 10 ^ 11) hexp36
      have hu_lo : (3.14 : ℝ) ≤ u := by
        have h := Real.sqrt_le_sqrt (show (3.14 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
          rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.14)] at h
      have hu_hi : u ≤ 3.55 := by
        have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ (3.55 : ℝ) ^ 2 by
          rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.55)] at h
      have hexp_lo : 1 / (2.7182818286 : ℝ) ^ 6 ≤ Real.exp (-1.6 * u) := by
        have hle : Real.exp (1.6 * u) ≤ (2.7182818286 : ℝ) ^ 6 :=
          (Real.exp_le_exp.mpr (by linarith : 1.6 * u ≤ (6 : ℕ))).trans (exp_le_pow_of_nat 6)
        have h1 := exp_neg_ge_of_le' hle
        convert h1 using 2; ring
      have hu3 : (3.14 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
      have hlow : (0.01 : ℝ) ≤ 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by
        have hmul : 0.18 * (3.14 : ℝ) ^ 3 * (1 / (2.7182818286 : ℝ) ^ 6)
            ≤ 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by
          gcongr
        norm_num at hmul ⊢; linarith
      have hup : Eθ x ≤ 0.01 := by
        norm_num at he1 he2 hbase
        linarith
      linarith
    · -- Sub-box `[e⁷⁰, e¹⁶⁰⁰]`: `Eθ ≤ 4/(3e12) + 114.68/(1.5e15) + 60/(1.5e15) ≤ 1.5e-12`,
      -- while `0.18 * u³ * e^{-1.6 u} ≥ 0.18 * 3.54³ / e²⁸ ≥ 5.5e-12`.
      have h70' : (70 : ℝ) ≤ Real.log x := le_of_not_ge h70
      have hexp35 : (1.5 : ℝ) * 10 ^ 15 ≤ Real.exp (Real.log x / 2) := by
        have h1 : Real.exp ((35 : ℕ) + 0) ≤ Real.exp (Real.log x / 2) :=
          Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_ge_pow_mul_taylor5 35 (r := 0) (by norm_num)
        have h2' : (1.5 : ℝ) * 10 ^ 15 ≤ Real.exp ((35 : ℕ) + 0) := by
          have hnum : (1.5 : ℝ) * 10 ^ 15 ≤
              (2.7182818283 : ℝ) ^ 35 * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6 + 0 ^ 4 / 24) := by
            norm_num
          exact hnum.trans h2
        exact h2'.trans h1
      have hexp46 : (1.5 : ℝ) * 10 ^ 15 ≤ Real.exp (2 * Real.log x / 3) := by
        have h1 : Real.exp ((35 : ℕ) + 0) ≤ Real.exp (2 * Real.log x / 3) :=
          Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_ge_pow_mul_taylor5 35 (r := 0) (by norm_num)
        have h2' : (1.5 : ℝ) * 10 ^ 15 ≤ Real.exp ((35 : ℕ) + 0) := by
          have hnum : (1.5 : ℝ) * 10 ^ 15 ≤
              (2.7182818283 : ℝ) ^ 35 * (1 + 0 + 0 ^ 2 / 2 + 0 ^ 3 / 6 + 0 ^ 4 / 24) := by
            norm_num
          exact hnum.trans h2
        exact h2'.trans h1
      have he1 := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1.5 * 10 ^ 15) hexp35
      have he2 := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1.5 * 10 ^ 15) hexp46
      have hu_lo : (3.54 : ℝ) ≤ u := by
        have h := Real.sqrt_le_sqrt (show (3.54 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
          rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.54)] at h
      have hu_hi : u ≤ 17 := by
        have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ (17 : ℝ) ^ 2 by
          rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)] at h
      have hexp_lo : 1 / (2.7182818286 : ℝ) ^ 28 ≤ Real.exp (-1.6 * u) := by
        have hle : Real.exp (1.6 * u) ≤ (2.7182818286 : ℝ) ^ 28 :=
          (Real.exp_le_exp.mpr (by linarith : 1.6 * u ≤ (28 : ℕ))).trans (exp_le_pow_of_nat 28)
        have h1 := exp_neg_ge_of_le' hle
        convert h1 using 2; ring
      have hu3 : (3.54 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
      have hlow : (5e-12 : ℝ) ≤ 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by
        have hmul : 0.18 * (3.54 : ℝ) ^ 3 * (1 / (2.7182818286 : ℝ) ^ 28)
            ≤ 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by
          gcongr
        norm_num at hmul ⊢; linarith
      have hup : Eθ x ≤ 5e-12 := by
        norm_num at he1 he2 hbase
        linarith
      linarith

/-- On `[e¹⁶⁰⁰, ∞)`, `FKS2.v1.corollary_14` dominates `admissibleBound 0.18 (3/2) 1.6 R x`. -/
private lemma etheta_classical_tail
    (hcor14 : FKS2.v1.corollary_14) {x : ℝ} (hlo : Real.exp 1600 ≤ x) :
    Eθ x ≤ admissibleBound 0.18 (3 / 2) 1.6 5.5666305 x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1600) hlo
  have hx2 : (2 : ℝ) ≤ x := by
    have h2 : (2 : ℝ) ≤ Real.exp 1600 := by
      have := Real.add_one_le_exp (1600 : ℝ); linarith
    exact h2.trans hlo
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlog : (1600 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 1600]; exact Real.log_le_log (Real.exp_pos 1600) hlo
  have h14 := hcor14 x hx2
  rw [admissibleBound_B32 121.0961 2 5.5666305 x (by norm_num) hx1] at h14
  rw [admissibleBound_B32 0.18 1.6 5.5666305 x (by norm_num) hx1]
  set u := Real.sqrt (Real.log x / 5.5666305)
  have hu_lo : (16.95 : ℝ) ≤ u := by
    have h := Real.sqrt_le_sqrt (show (16.95 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
      rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16.95)] at h
  have hexp678 : (800 : ℝ) ≤ Real.exp (0.4 * u) := by
    have h1 : Real.exp ((6 : ℕ) + 0.78) ≤ Real.exp (0.4 * u) :=
      Real.exp_le_exp.mpr (by norm_num; linarith)
    have h2 := exp_ge_pow_mul_taylor5 6 (r := 0.78) (by norm_num)
    have hnum : (800 : ℝ) ≤
        (2.7182818283 : ℝ) ^ 6 * (1 + 0.78 + 0.78 ^ 2 / 2 + 0.78 ^ 3 / 6 + 0.78 ^ 4 / 24) := by
      norm_num
    exact (hnum.trans h2).trans h1
  have hratio : 121.0961 * Real.exp (-2 * u) ≤ 0.18 * Real.exp (-1.6 * u) := by
    have hsplit : Real.exp (-1.6 * u) = Real.exp (-2 * u) * Real.exp (0.4 * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos _
    nlinarith
  have hu3_nn : 0 ≤ u ^ 3 := by positivity
  calc Eθ x
      ≤ 121.0961 * u ^ 3 * Real.exp (-2 * u) := h14
    _ = u ^ 3 * (121.0961 * Real.exp (-2 * u)) := by ring
    _ ≤ u ^ 3 * (0.18 * Real.exp (-1.6 * u)) := mul_le_mul_of_nonneg_left hratio hu3_nn
    _ = 0.18 * u ^ 3 * Real.exp (-1.6 * u) := by ring

/-- Monotonicity helper on `[e^{b₀}, 10¹⁹]` for `b₀ ≥ 7`. -/
private lemma etheta_low_range_mono {b₀ A : ℝ} (hb₀ : 7 ≤ b₀)
    (hbuthe : Buthe.v1.theorem_2_psi) (hbk : BKLNW.v2.corollary_5_1)
    (hstart : 1.95 * Real.exp (-(b₀ / 2) + 1.6 * Real.sqrt (b₀ / 5.5666305)) +
      4 * Real.exp (-(2 * b₀ / 3) + 1.6 * Real.sqrt (b₀ / 5.5666305))
        ≤ A * (Real.sqrt (b₀ / 5.5666305)) ^ 3)
    {x : ℝ} (hlo : Real.exp b₀ ≤ x) (hhi : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Eθ x ≤ admissibleBound A (3 / 2) 1.6 5.5666305 x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos b₀) hlo
  have hlo7 : Real.exp 7 ≤ x := (Real.exp_le_exp.mpr hb₀).trans hlo
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 7)).trans hlo7
  have hlog : b₀ ≤ Real.log x := by
    rw [← Real.log_exp b₀]; exact Real.log_le_log (Real.exp_pos b₀) hlo
  have hbase := etheta_le_buthe_bklnw hbuthe hbk hlo7 hhi
  rw [rpow_neg_half_eq hxpos, rpow_neg_two_thirds_eq hxpos] at hbase
  rw [admissibleBound_B32 A 1.6 5.5666305 x (by norm_num) hx1]
  set u := Real.sqrt (Real.log x / 5.5666305)
  set u₀ := Real.sqrt (b₀ / 5.5666305)
  have hu₀_ge1 : (1 : ℝ) ≤ u₀ := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ b₀ / 5.5666305 by
      rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1)] at h
  have hu_ge : u₀ ≤ u := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog (by norm_num))
  have hlog_eq : Real.log x = 5.5666305 * u ^ 2 := by
    have hsq : u ^ 2 = Real.log x / 5.5666305 :=
      Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))
    field_simp at hsq
    linarith
  have hb₀_eq : b₀ = 5.5666305 * u₀ ^ 2 := by
    have hsq : u₀ ^ 2 = b₀ / 5.5666305 :=
      Real.sq_sqrt (div_nonneg (by linarith) (by norm_num))
    field_simp at hsq
    linarith
  have hexp1 : -(Real.log x / 2) + 1.6 * u ≤ -(b₀ / 2) + 1.6 * u₀ := by
    rw [hlog_eq, hb₀_eq]
    nlinarith [hu₀_ge1, hu_ge]
  have hexp2 : -(2 * Real.log x / 3) + 1.6 * u ≤ -(2 * b₀ / 3) + 1.6 * u₀ := by
    rw [hlog_eq, hb₀_eq]
    nlinarith [hu₀_ge1, hu_ge]
  have hprod : 1.95 * Real.exp (-(Real.log x / 2) + 1.6 * u) +
      4 * Real.exp (-(2 * Real.log x / 3) + 1.6 * u) ≤ A * u ^ 3 := by
    have hle1 := Real.exp_le_exp.mpr hexp1
    have hle2 := Real.exp_le_exp.mpr hexp2
    have hu3 : u₀ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by linarith) hu_ge 3
    have hAnn : 0 ≤ A := by
      have hpos : 0 < 1.95 * Real.exp (-(b₀ / 2) + 1.6 * u₀) +
          4 * Real.exp (-(2 * b₀ / 3) + 1.6 * u₀) := by positivity
      have hu₀3 : 0 < u₀ ^ 3 := by positivity
      nlinarith
    have hA : A * u₀ ^ 3 ≤ A * u ^ 3 := mul_le_mul_of_nonneg_left hu3 hAnn
    linarith
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-1.6 * u)).le
  have h1 : Real.exp (-(Real.log x / 2) + 1.6 * u) * Real.exp (-1.6 * u)
      = Real.exp (-(Real.log x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(2 * Real.log x / 3) + 1.6 * u) * Real.exp (-1.6 * u)
      = Real.exp (-(2 * Real.log x / 3)) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith [show (1.95 * Real.exp (-(Real.log x / 2) + 1.6 * u) +
      4 * Real.exp (-(2 * Real.log x / 3) + 1.6 * u)) * Real.exp (-1.6 * u) =
      1.95 * Real.exp (-(Real.log x / 2)) + 4 * Real.exp (-(2 * Real.log x / 3)) by
        rw [add_mul, mul_assoc, mul_assoc, h1, h2]]

private lemma etheta_classical_b7
    (hcor14 : FKS2.v1.corollary_14) (hch2 : CH2.v1.corollary_1_3_psi)
    (hbk : BKLNW.v2.corollary_5_1) (hbuthe : Buthe.v1.theorem_2_psi) :
    HasClassicalBound Eθ 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 7) := by
  intro x hx
  by_cases h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · refine etheta_low_range_mono le_rfl hbuthe hbk ?_ hx h19
    set u₀ := Real.sqrt (7 / 5.5666305)
    have hu_lo : (1.121 : ℝ) ≤ u₀ := by
      have h := Real.sqrt_le_sqrt (show (1.121 : ℝ) ^ 2 ≤ 7 / 5.5666305 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.121)] at h
    have hu_hi : u₀ ≤ 1.122 := by
      have h := Real.sqrt_le_sqrt (show (7 : ℝ) / 5.5666305 ≤ 1.122 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.122)] at h
    have he1 : Real.exp (-(7 / 2) + 1.6 * u₀) ≤ 0.182 := by
      have h1 : Real.exp (-(7 / 2) + 1.6 * u₀) ≤ Real.exp (-1.7048) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 : ℝ) / 0.182 ≤ Real.exp 1.7048 := by
        have ht := exp_ge_pow_mul_taylor5 1 (r := 0.7048) (by norm_num)
        norm_num at ht ⊢; linarith
      exact h1.trans (by
        have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.182) h2
        norm_num at this ⊢; linarith)
    have he2 : Real.exp (-(2 * 7 / 3) + 1.6 * u₀) ≤ 0.058 := by
      have h1 : Real.exp (-(2 * 7 / 3) + 1.6 * u₀) ≤ Real.exp (-2.8714) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 : ℝ) / 0.058 ≤ Real.exp 2.8714 := by
        have ht := exp_ge_pow_mul_taylor5 2 (r := 0.8714) (by norm_num)
        norm_num at ht ⊢; linarith
      exact h1.trans (by
        have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.058) h2
        norm_num at this ⊢; linarith)
    have hu3 : (1.121 : ℝ) ^ 3 ≤ u₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
    norm_num at hu3 ⊢
    linarith
  · have h19' : (10 : ℝ) ^ (19 : ℕ) ≤ x := le_of_not_ge h19
    have h018 : Eθ x ≤ admissibleBound 0.18 (3 / 2) 1.6 5.5666305 x := by
      by_cases h1600 : x ≤ Real.exp 1600
      · exact etheta_classical_mid hch2 hbk h19' h1600
      · exact etheta_classical_tail hcor14 (le_of_not_ge h1600)
    have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 7)).trans hx
    rw [admissibleBound_B32 0.18 1.6 5.5666305 x (by norm_num) hx1] at h018
    rw [admissibleBound_B32 0.45 1.6 5.5666305 x (by norm_num) hx1]
    have hnn : 0 ≤ (Real.sqrt (Real.log x / 5.5666305)) ^ 3 *
        Real.exp (-1.6 * Real.sqrt (Real.log x / 5.5666305)) := by positivity
    nlinarith

private lemma etheta_classical_b85
    (hcor14 : FKS2.v1.corollary_14) (hch2 : CH2.v1.corollary_1_3_psi)
    (hbk : BKLNW.v2.corollary_5_1) (hbuthe : Buthe.v1.theorem_2_psi) :
    HasClassicalBound Eθ 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) := by
  intro x hx
  by_cases h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)
  · refine etheta_low_range_mono (by norm_num : (7 : ℝ) ≤ 8.5) hbuthe hbk ?_ hx h19
    set u₀ := Real.sqrt (8.5 / 5.5666305)
    have hu_lo : (1.235 : ℝ) ≤ u₀ := by
      have h := Real.sqrt_le_sqrt (show (1.235 : ℝ) ^ 2 ≤ 8.5 / 5.5666305 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.235)] at h
    have hu_hi : u₀ ≤ 1.236 := by
      have h := Real.sqrt_le_sqrt (show (8.5 : ℝ) / 5.5666305 ≤ 1.236 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.236)] at h
    have he1 : Real.exp (-(8.5 / 2) + 1.6 * u₀) ≤ 0.105 := by
      have h1 : Real.exp (-(8.5 / 2) + 1.6 * u₀) ≤ Real.exp (-2.2724) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 : ℝ) / 0.105 ≤ Real.exp 2.2724 := by
        have ht := exp_ge_pow_mul_taylor5 2 (r := 0.2724) (by norm_num)
        norm_num at ht ⊢; linarith
      exact h1.trans (by
        have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.105) h2
        norm_num at this ⊢; linarith)
    have he2 : Real.exp (-(2 * 8.5 / 3) + 1.6 * u₀) ≤ 0.026 := by
      have h1 : Real.exp (-(2 * 8.5 / 3) + 1.6 * u₀) ≤ Real.exp (-3.689) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 : ℝ) / 0.026 ≤ Real.exp 3.689 := by
        have ht := exp_ge_pow_mul_taylor5 3 (r := 0.689) (by norm_num)
        norm_num at ht ⊢; linarith
      exact h1.trans (by
        have := exp_neg_le_of_ge (by norm_num : (0 : ℝ) < 1 / 0.026) h2
        norm_num at this ⊢; linarith)
    have hu3 : (1.235 : ℝ) ^ 3 ≤ u₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
    norm_num at hu3 ⊢
    linarith
  · have h19' : (10 : ℝ) ^ (19 : ℕ) ≤ x := le_of_not_ge h19
    by_cases h1600 : x ≤ Real.exp 1600
    · exact etheta_classical_mid hch2 hbk h19' h1600
    · exact etheta_classical_tail hcor14 (le_of_not_ge h1600)

/-! ### Point bounds `Eθ(e⁷) ≤ 0.098` and `Eθ(e^{8.5}) ≤ 0.042` -/

private lemma etheta_exp_7_le
    (hbuthe : Buthe.v1.theorem_2_psi) (hbk : BKLNW.v2.corollary_5_1) :
    Eθ (Real.exp 7) ≤ 0.098 := by
  have h19 : Real.exp 7 ≤ (10 : ℝ) ^ (19 : ℕ) :=
    (Real.exp_le_exp.mpr (by norm_num : (7 : ℝ) ≤ 43)).trans exp_43_le_ten_pow_19
  have h := etheta_le_buthe_bklnw hbuthe hbk le_rfl h19
  rw [rpow_neg_half_eq (Real.exp_pos 7), rpow_neg_two_thirds_eq (Real.exp_pos 7),
    Real.log_exp] at h
  have he1 : Real.exp (-(7 / 2 : ℝ)) ≤ 1 / 33 := by
    have hg : (33 : ℝ) ≤ Real.exp (7 / 2 : ℝ) := by
      have ht := exp_ge_pow_mul_taylor5 3 (r := 0.5) (by norm_num)
      norm_num at ht ⊢; linarith
    exact exp_neg_le_of_ge (by norm_num) hg
  have he2 : Real.exp (-(2 * 7 / 3 : ℝ)) ≤ 1 / 105 := by
    have hg : (105 : ℝ) ≤ Real.exp (2 * 7 / 3 : ℝ) := by
      have ht := exp_ge_pow_mul_taylor5 4 (r := 2 / 3) (by norm_num)
      norm_num at ht ⊢; linarith
    exact exp_neg_le_of_ge (by norm_num) hg
  linarith

private lemma etheta_exp_85_le
    (hbuthe : Buthe.v1.theorem_2_psi) (hbk : BKLNW.v2.corollary_5_1) :
    Eθ (Real.exp 8.5) ≤ 0.042 := by
  have h7 : Real.exp 7 ≤ Real.exp 8.5 := Real.exp_le_exp.mpr (by norm_num)
  have h19 : Real.exp 8.5 ≤ (10 : ℝ) ^ (19 : ℕ) :=
    (Real.exp_le_exp.mpr (by norm_num : (8.5 : ℝ) ≤ 43)).trans exp_43_le_ten_pow_19
  have h := etheta_le_buthe_bklnw hbuthe hbk h7 h19
  rw [rpow_neg_half_eq (Real.exp_pos 8.5), rpow_neg_two_thirds_eq (Real.exp_pos 8.5),
    Real.log_exp] at h
  have he1 : Real.exp (-(8.5 / 2 : ℝ)) ≤ 1 / 69.9 := by
    have hg : (69.9 : ℝ) ≤ Real.exp (8.5 / 2 : ℝ) := by
      have ht := exp_ge_pow_mul_taylor5 4 (r := 0.25) (by norm_num)
      norm_num at ht ⊢; linarith
    exact exp_neg_le_of_ge (by norm_num) hg
  have he2 : Real.exp (-(2 * 8.5 / 3 : ℝ)) ≤ 1 / 287 := by
    have hg : (287 : ℝ) ≤ Real.exp (2 * 8.5 / 3 : ℝ) := by
      have ht := exp_ge_pow_mul_taylor5 5 (r := 2 / 3) (by norm_num)
      norm_num at ht ⊢; linarith
    exact exp_neg_le_of_ge (by norm_num) hg
  linarith

/-! ### Explicit `muAsymp` bounds for Call 1 and Call 2 -/

private lemma sqrt_R_bounds :
    (2.359 : ℝ) ≤ Real.sqrt 5.5666305 ∧ Real.sqrt 5.5666305 ≤ 2.360 := by
  constructor
  · have h := Real.sqrt_le_sqrt (show (2.359 : ℝ) ^ 2 ≤ 5.5666305 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.359)] at h
  · have h := Real.sqrt_le_sqrt (show (5.5666305 : ℝ) ≤ 2.360 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.360)] at h

private lemma shift_C_bounds :
    1.6 / (2 * Real.sqrt 5.5666305) ≤ 0.340 := by
  have hlo := sqrt_R_bounds.1
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma muAsymp_call1_le
    (hbuthe : Buthe.v1.theorem_2_psi) (hbk : BKLNW.v2.corollary_5_1) :
    FKS2.v2.muAsymp 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 7) (Real.exp 8.5) ≤ 0.58 := by
  unfold FKS2.v2.muAsymp
  rw [Real.log_exp, Real.log_exp]
  -- Boundary term: `|(π - Li)/(x₀/log x₀) - (θ - x₀)/x₀| ≤ Eπ(e⁷) + Eθ(e⁷) ≤ 0.061 + 0.098 = 0.159`
  have hbdry : |(primeCounting (Real.exp 7) - Li (Real.exp 7)) / (Real.exp 7 / 7) -
      (Chebyshev.theta (Real.exp 7) - Real.exp 7) / Real.exp 7| ≤ 0.159 := by
    have hpi : |(primeCounting (Real.exp 7) - Li (Real.exp 7)) / (Real.exp 7 / 7)| ≤ 0.061 := by
      have h := epi_exp_7_le
      unfold Eπ at h
      rw [Real.log_exp] at h
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.exp 7 / 7)]
      exact h
    have hth : |(Chebyshev.theta (Real.exp 7) - Real.exp 7) / Real.exp 7| ≤ 0.098 := by
      have h := etheta_exp_7_le hbuthe hbk
      unfold Eθ at h
      rw [abs_div, abs_of_pos (Real.exp_pos 7)]
      exact h
    exact (abs_sub _ _).trans (by linarith)
  -- Lower bound `admissibleBound 0.45 (3/2) 1.6 5.5666305 (exp 8.5) ≥ 0.114`
  have hadm : (0.114 : ℝ) ≤ admissibleBound 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) := by
    rw [admissibleBound_B32 0.45 1.6 5.5666305 (Real.exp 8.5) (by norm_num)
      (Real.one_le_exp (by norm_num)), Real.log_exp]
    set u1 := Real.sqrt (8.5 / 5.5666305)
    have hu_lo : (1.235 : ℝ) ≤ u1 := by
      have h := Real.sqrt_le_sqrt (show (1.235 : ℝ) ^ 2 ≤ 8.5 / 5.5666305 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.235)] at h
    have hu_hi : u1 ≤ 1.236 := by
      have h := Real.sqrt_le_sqrt (show (8.5 : ℝ) / 5.5666305 ≤ 1.236 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.236)] at h
    have hexp : 1 / (7.39 : ℝ) ≤ Real.exp (-1.6 * u1) := by
      have hle : Real.exp (1.6 * u1) ≤ 7.39 := by
        have h1 : Real.exp (1.6 * u1) ≤ Real.exp (2 : ℕ) := Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_le_pow_of_nat 2
        norm_num at h2 ⊢; linarith
      have h1 := exp_neg_ge_of_le' hle
      convert h1 using 2; ring
    have hu3 : (1.235 : ℝ) ^ 3 ≤ u1 ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
    have hmul : 0.45 * (1.235 : ℝ) ^ 3 * (1 / 7.39) ≤ 0.45 * u1 ^ 3 * Real.exp (-1.6 * u1) := by
      gcongr
    norm_num at hmul ⊢; linarith
  -- First summand `≤ 0.39`
  have ht1 : (Real.exp 7 * 8.5) / (admissibleBound 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) *
      Real.exp 8.5 * 7) *
      |(primeCounting (Real.exp 7) - Li (Real.exp 7)) / (Real.exp 7 / 7) -
        (Chebyshev.theta (Real.exp 7) - Real.exp 7) / Real.exp 7| ≤ 0.39 := by
    have hexp_rat : Real.exp 7 / Real.exp 8.5 = Real.exp (-1.5) := by
      rw [← Real.exp_sub]; norm_num
    have hexp15 : Real.exp (-1.5) ≤ 1 / 4.48 := by
      have hg : (4.48 : ℝ) ≤ Real.exp 1.5 := by
        have ht := exp_ge_pow_mul_taylor5 1 (r := 0.5) (by norm_num)
        norm_num at ht ⊢; linarith
      exact exp_neg_le_of_ge (by norm_num) hg
    have hfac_eq : (Real.exp 7 * 8.5) /
        (admissibleBound 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) * Real.exp 8.5 * 7) =
        (8.5 / 7) * Real.exp (-1.5) / admissibleBound 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) := by
      rw [← hexp_rat]; field_simp
    rw [hfac_eq]
    have hfac_le : (8.5 / 7) * Real.exp (-1.5) /
        admissibleBound 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) ≤ (8.5 / 7) * (1 / 4.48) / 0.114 := by
      gcongr
    have hprod : (8.5 / 7) * Real.exp (-1.5) /
        admissibleBound 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) *
        |(primeCounting (Real.exp 7) - Li (Real.exp 7)) / (Real.exp 7 / 7) -
          (Chebyshev.theta (Real.exp 7) - Real.exp 7) / Real.exp 7|
        ≤ ((8.5 / 7) * (1 / 4.48) / 0.114) * 0.159 := by
      gcongr
    norm_num at hprod ⊢; linarith
  -- Second summand `≤ 0.19`
  have ht2 : 2 * FKS2.v2.dawson (Real.sqrt 8.5 - 1.6 / (2 * Real.sqrt 5.5666305)) /
      Real.sqrt 8.5 ≤ 0.19 := by
    have hs85 : (2.915 : ℝ) ≤ Real.sqrt 8.5 := by
      have h := Real.sqrt_le_sqrt (show (2.915 : ℝ) ^ 2 ≤ 8.5 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.915)] at h
    set v1 := Real.sqrt 8.5 - 1.6 / (2 * Real.sqrt 5.5666305)
    have hv1 : (2.575 : ℝ) ≤ v1 := by dsimp only [v1]; linarith [shift_C_bounds]
    have hdaw := dawson_le_36 (by linarith : (2 : ℝ) ≤ v1)
    have hexpv : Real.exp (-v1 ^ 2) ≤ 1 / 750 := by
      have hsq : (6.630625 : ℝ) ≤ v1 ^ 2 := by nlinarith
      have hg : (750 : ℝ) ≤ Real.exp (v1 ^ 2) := by
        have h1 : Real.exp ((6 : ℕ) + 0.6306) ≤ Real.exp (v1 ^ 2) :=
          Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_ge_pow_mul_taylor5 6 (r := 0.6306) (by norm_num)
        have hnum : (750 : ℝ) ≤
            (2.7182818283 : ℝ) ^ 6 * (1 + 0.6306 + 0.6306 ^ 2 / 2 + 0.6306 ^ 3 / 6 + 0.6306 ^ 4 / 24) := by
          norm_num
        exact (hnum.trans h2).trans h1
      exact exp_neg_le_of_ge (by norm_num) hg
    have hinv : 4 / (7 * v1) ≤ 4 / (7 * 2.575) := by gcongr
    have hdaw_num : FKS2.v2.dawson v1 ≤ 36 * (1 / 750) + 4 / (7 * 2.575) := by linarith
    have hdiv : 2 * FKS2.v2.dawson v1 / Real.sqrt 8.5 ≤
        2 * (36 * (1 / 750) + 4 / (7 * 2.575)) / 2.915 := by
      have hd_nn : 0 ≤ FKS2.v2.dawson v1 := by
        unfold FKS2.v2.dawson
        exact mul_nonneg (Real.exp_pos _).le
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le)
      gcongr
    norm_num at hdiv ⊢; linarith
  linarith

private lemma muAsymp_call2_le
    (hbuthe : Buthe.v1.theorem_2_psi) (hbk : BKLNW.v2.corollary_5_1) :
    FKS2.v2.muAsymp 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) (Real.exp 11.5) ≤ 0.22 := by
  unfold FKS2.v2.muAsymp
  rw [Real.log_exp, Real.log_exp]
  -- Boundary term: `≤ Eπ(e^{8.5}) + Eθ(e^{8.5}) ≤ 0.040 + 0.042 = 0.082`
  have hbdry : |(primeCounting (Real.exp 8.5) - Li (Real.exp 8.5)) / (Real.exp 8.5 / 8.5) -
      (Chebyshev.theta (Real.exp 8.5) - Real.exp 8.5) / Real.exp 8.5| ≤ 0.082 := by
    have hpi : |(primeCounting (Real.exp 8.5) - Li (Real.exp 8.5)) / (Real.exp 8.5 / 8.5)| ≤ 0.040 := by
      have h := epi_exp_85_le
      unfold Eπ at h
      rw [Real.log_exp] at h
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.exp 8.5 / 8.5)]
      exact h
    have hth : |(Chebyshev.theta (Real.exp 8.5) - Real.exp 8.5) / Real.exp 8.5| ≤ 0.042 := by
      have h := etheta_exp_85_le hbuthe hbk
      unfold Eθ at h
      rw [abs_div, abs_of_pos (Real.exp_pos 8.5)]
      exact h
    exact (abs_sub _ _).trans (by linarith)
  -- Lower bound `admissibleBound 0.18 (3/2) 1.6 5.5666305 (exp 11.5) ≥ 0.053`
  have hadm : (0.053 : ℝ) ≤ admissibleBound 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 11.5) := by
    rw [admissibleBound_B32 0.18 1.6 5.5666305 (Real.exp 11.5) (by norm_num)
      (Real.one_le_exp (by norm_num)), Real.log_exp]
    set u2 := Real.sqrt (11.5 / 5.5666305)
    have hu_lo : (1.437 : ℝ) ≤ u2 := by
      have h := Real.sqrt_le_sqrt (show (1.437 : ℝ) ^ 2 ≤ 11.5 / 5.5666305 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.437)] at h
    have hu_hi : u2 ≤ 1.438 := by
      have h := Real.sqrt_le_sqrt (show (11.5 : ℝ) / 5.5666305 ≤ 1.438 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.438)] at h
    have hexp : 1 / (10 : ℝ) ≤ Real.exp (-1.6 * u2) := by
      have hle : Real.exp (1.6 * u2) ≤ 10 := by
        have h1 : Real.exp (1.6 * u2) ≤ Real.exp (2 + 0.3008) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 2 ≤ (2.7182818286 : ℝ) ^ 2 := by
          simpa using exp_le_pow_of_nat 2
        have h3 : Real.exp 0.3008 ≤ 1.352 := by
          have ht := exp_le_taylor5_of_unit (r := (0.3008 : ℝ)) (by norm_num) (by norm_num)
          norm_num at ht ⊢; linarith
        have h4 : Real.exp (2 + 0.3008) ≤ (2.7182818286 : ℝ) ^ 2 * 1.352 := by
          rw [Real.exp_add]
          exact mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)
        norm_num at h4 ⊢; linarith
      have h1 := exp_neg_ge_of_le' hle
      convert h1 using 2; ring
    have hu3 : (1.437 : ℝ) ^ 3 ≤ u2 ^ 3 := pow_le_pow_left₀ (by norm_num) hu_lo 3
    have hmul : 0.18 * (1.437 : ℝ) ^ 3 * (1 / 10) ≤ 0.18 * u2 ^ 3 * Real.exp (-1.6 * u2) := by
      gcongr
    norm_num at hmul ⊢; linarith
  -- First summand `≤ 0.106`
  have ht1 : (Real.exp 8.5 * 11.5) / (admissibleBound 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 11.5) *
      Real.exp 11.5 * 8.5) *
      |(primeCounting (Real.exp 8.5) - Li (Real.exp 8.5)) / (Real.exp 8.5 / 8.5) -
        (Chebyshev.theta (Real.exp 8.5) - Real.exp 8.5) / Real.exp 8.5| ≤ 0.106 := by
    have hexp_rat : Real.exp 8.5 / Real.exp 11.5 = Real.exp (-3) := by
      rw [← Real.exp_sub]; norm_num
    have hexp3 : Real.exp (-3) ≤ 1 / 20.08 := by
      have hg : (20.08 : ℝ) ≤ Real.exp 3 := by
        have ht := exp_ge_pow_mul_taylor5 3 (r := 0) (by norm_num)
        norm_num at ht ⊢; linarith
      exact exp_neg_le_of_ge (by norm_num) hg
    have hfac_eq : (Real.exp 8.5 * 11.5) /
        (admissibleBound 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 11.5) * Real.exp 11.5 * 8.5) =
        (11.5 / 8.5) * Real.exp (-3) / admissibleBound 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 11.5) := by
      rw [← hexp_rat]; field_simp
    rw [hfac_eq]
    have hfac_le : (11.5 / 8.5) * Real.exp (-3) /
        admissibleBound 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 11.5) ≤
        (11.5 / 8.5) * (1 / 20.08) / 0.053 := by
      gcongr
    have hprod : (11.5 / 8.5) * Real.exp (-3) /
        admissibleBound 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 11.5) *
        |(primeCounting (Real.exp 8.5) - Li (Real.exp 8.5)) / (Real.exp 8.5 / 8.5) -
          (Chebyshev.theta (Real.exp 8.5) - Real.exp 8.5) / Real.exp 8.5|
        ≤ ((11.5 / 8.5) * (1 / 20.08) / 0.053) * 0.082 := by
      gcongr
    norm_num at hprod ⊢; linarith
  -- Second summand `≤ 0.114`
  have ht2 : 2 * FKS2.v2.dawson (Real.sqrt 11.5 - 1.6 / (2 * Real.sqrt 5.5666305)) /
      Real.sqrt 11.5 ≤ 0.114 := by
    have hs115 : (3.391 : ℝ) ≤ Real.sqrt 11.5 := by
      have h := Real.sqrt_le_sqrt (show (3.391 : ℝ) ^ 2 ≤ 11.5 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.391)] at h
    set v2 := Real.sqrt 11.5 - 1.6 / (2 * Real.sqrt 5.5666305)
    have hv2 : (3.051 : ℝ) ≤ v2 := by dsimp only [v2]; linarith [shift_C_bounds]
    have hdaw := dawson_le_36 (by linarith : (2 : ℝ) ≤ v2)
    have hexpv : Real.exp (-v2 ^ 2) ≤ 1 / 10000 := by
      have hsq : (9.3086 : ℝ) ≤ v2 ^ 2 := by nlinarith
      have hg : (10000 : ℝ) ≤ Real.exp (v2 ^ 2) := by
        have h1 : Real.exp ((9 : ℕ) + 0.3086) ≤ Real.exp (v2 ^ 2) :=
          Real.exp_le_exp.mpr (by norm_num; linarith)
        have h2 := exp_ge_pow_mul_taylor5 9 (r := 0.3086) (by norm_num)
        have hnum : (10000 : ℝ) ≤
            (2.7182818283 : ℝ) ^ 9 * (1 + 0.3086 + 0.3086 ^ 2 / 2 + 0.3086 ^ 3 / 6 + 0.3086 ^ 4 / 24) := by
          norm_num
        exact (hnum.trans h2).trans h1
      exact exp_neg_le_of_ge (by norm_num) hg
    have hinv : 4 / (7 * v2) ≤ 4 / (7 * 3.051) := by gcongr
    have hdaw_num : FKS2.v2.dawson v2 ≤ 36 * (1 / 10000) + 4 / (7 * 3.051) := by linarith
    have hdiv : 2 * FKS2.v2.dawson v2 / Real.sqrt 11.5 ≤
        2 * (36 * (1 / 10000) + 4 / (7 * 3.051)) / 3.391 := by
      have hd_nn : 0 ≤ FKS2.v2.dawson v2 := by
        unfold FKS2.v2.dawson
        exact mul_nonneg (Real.exp_pos _).le
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le)
      gcongr
    norm_num at hdiv ⊢; linarith
  linarith

/-! ### Dominance of Regimes 2 and 3 over Table 6 row 2 -/

private lemma admissibleBound_row2_rewrite {x : ℝ} (hx : 1 ≤ x) :
    admissibleBound 0.826 0.25 1 5.5666305 x =
      0.826 * Real.sqrt (Real.sqrt (Real.log x / 5.5666305)) *
        Real.exp (-1 * Real.sqrt (Real.log x / 5.5666305)) := by
  have hw0 : 0 ≤ Real.log x / 5.5666305 := div_nonneg (Real.log_nonneg hx) (by norm_num)
  unfold admissibleBound
  rw [show (0.25 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.rpow_mul hw0,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

private lemma regime2_le_row2 {x : ℝ} (hlo : Real.exp 8.5 ≤ x) (hhi : x ≤ Real.exp 11.5) :
    1.58 * admissibleBound 0.45 (3 / 2) 1.6 5.5666305 x ≤
      admissibleBound 0.826 0.25 1 5.5666305 x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8.5) hlo
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 8.5)).trans hlo
  have hlog_lo : (8.5 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 8.5]; exact Real.log_le_log (Real.exp_pos 8.5) hlo
  have hlog_hi : Real.log x ≤ 11.5 := by
    rw [← Real.log_exp 11.5]; exact Real.log_le_log hxpos hhi
  rw [admissibleBound_B32 0.45 1.6 5.5666305 x (by norm_num) hx1, admissibleBound_row2_rewrite hx1]
  set u := Real.sqrt (Real.log x / 5.5666305)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hu3_eq : u ^ 3 = Real.sqrt u * (u ^ 2 * Real.sqrt u) := by
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    calc u ^ 3 = u ^ 2 * u := by ring
      _ = u ^ 2 * (Real.sqrt u * Real.sqrt u) := by rw [hsq]
      _ = Real.sqrt u * (u ^ 2 * Real.sqrt u) := by ring
  have hexp_eq : Real.exp (-1 * u) = Real.exp (-1.6 * u) * Real.exp (0.6 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkey : 1.58 * 0.45 * (u ^ 2 * Real.sqrt u) ≤ 0.826 * Real.exp (0.6 * u) := by
    by_cases h10 : Real.log x ≤ 10
    · have hu_lo : (1.235 : ℝ) ≤ u := by
        have h := Real.sqrt_le_sqrt (show (1.235 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
          rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.235)] at h
      have hu_hi : u ≤ 1.341 := by
        have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ 1.341 ^ 2 by
          rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.341)] at h
      have hsu_hi : Real.sqrt u ≤ 1.159 := by
        have h := Real.sqrt_le_sqrt (show u ≤ 1.159 ^ 2 by norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.159)] at h
      have hexp : (2.09 : ℝ) ≤ Real.exp (0.6 * u) := by
        have h1 : Real.exp 0.741 ≤ Real.exp (0.6 * u) := Real.exp_le_exp.mpr (by linarith)
        have h2 := exp_ge_taylor5 (r := (0.741 : ℝ)) (by norm_num)
        norm_num at h2 ⊢; linarith
      have hu2 : u ^ 2 ≤ 1.341 ^ 2 := by nlinarith
      have hprod : u ^ 2 * Real.sqrt u ≤ 1.341 ^ 2 * 1.159 :=
        mul_le_mul hu2 hsu_hi hsu_pos.le (by norm_num)
      norm_num at hprod ⊢; linarith
    · have h10' : (10 : ℝ) ≤ Real.log x := le_of_not_ge h10
      have hu_lo : (1.340 : ℝ) ≤ u := by
        have h := Real.sqrt_le_sqrt (show (1.340 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
          rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.340)] at h
      have hu_hi : u ≤ 1.438 := by
        have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ 1.438 ^ 2 by
          rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.438)] at h
      have hsu_hi : Real.sqrt u ≤ 1.2 := by
        have h := Real.sqrt_le_sqrt (show u ≤ 1.2 ^ 2 by norm_num; linarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.2)] at h
      have hexp : (2.23 : ℝ) ≤ Real.exp (0.6 * u) := by
        have h1 : Real.exp 0.804 ≤ Real.exp (0.6 * u) := Real.exp_le_exp.mpr (by linarith)
        have h2 := exp_ge_taylor5 (r := (0.804 : ℝ)) (by norm_num)
        norm_num at h2 ⊢; linarith
      have hu2 : u ^ 2 ≤ 1.438 ^ 2 := by nlinarith
      have hprod : u ^ 2 * Real.sqrt u ≤ 1.438 ^ 2 * 1.2 :=
        mul_le_mul hu2 hsu_hi hsu_pos.le (by norm_num)
      norm_num at hprod ⊢; linarith
  have hfac_nn : 0 ≤ Real.sqrt u * Real.exp (-1.6 * u) := by positivity
  calc 1.58 * (0.45 * u ^ 3 * Real.exp (-1.6 * u))
      = (Real.sqrt u * Real.exp (-1.6 * u)) * (1.58 * 0.45 * (u ^ 2 * Real.sqrt u)) := by
          rw [hu3_eq]; ring
    _ ≤ (Real.sqrt u * Real.exp (-1.6 * u)) * (0.826 * Real.exp (0.6 * u)) :=
          mul_le_mul_of_nonneg_left hkey hfac_nn
    _ = 0.826 * Real.sqrt u * (Real.exp (-1.6 * u) * Real.exp (0.6 * u)) := by ring
    _ = 0.826 * Real.sqrt u * Real.exp (-1 * u) := by rw [← hexp_eq]

/-- Universal Taylor two-square bound: `(1.22 * 0.18 / 0.826)² * u⁵ ≤ exp (1.2 * u)` for all `u ≥ 0`. -/
private lemma poly5_le_exp_12 {u : ℝ} (hu : 0 ≤ u) :
    (0.08 : ℝ) * u ^ 5 ≤ Real.exp (1.2 * u) := by
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 1.2 * u by positivity) 8
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  simp only [Nat.factorial] at hsum
  have hsq1 : 0 ≤ u ^ 4 * (0.293 - 0.064 * u) ^ 2 := by positivity
  have hsq2 : 0 ≤ u ^ 3 * (0.536 - 0.0266 * u ^ 2) ^ 2 := by positivity
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have hu4 : 0 ≤ u ^ 4 := by positivity
  have hu5 : 0 ≤ u ^ 5 := by positivity
  have hu6 : 0 ≤ u ^ 6 := by positivity
  have hu7 : 0 ≤ u ^ 7 := by positivity
  have h12 : 0 ≤ 1 + 1.2 * u + (1.2 * u) ^ 2 / 2 := by positivity
  have hpoly : (0.08 : ℝ) * u ^ 5 ≤
      (1.2 * u) ^ 3 / 6 + (1.2 * u) ^ 4 / 24 + (1.2 * u) ^ 5 / 120 +
      (1.2 * u) ^ 6 / 720 + (1.2 * u) ^ 7 / 5040 := by
    nlinarith [hsq1, hsq2, hu3, hu4, hu5, hu6, hu7]
  norm_num at hsum
  linarith

private lemma regime3_le_row2 {x : ℝ} (hlo : Real.exp 11.5 ≤ x) :
    1.22 * admissibleBound 0.18 (3 / 2) 1.6 5.5666305 x ≤
      admissibleBound 0.826 0.25 1 5.5666305 x := by
  have hx1 : (1 : ℝ) ≤ x := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 11.5)).trans hlo
  have hlog : (11.5 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 11.5]; exact Real.log_le_log (Real.exp_pos 11.5) hlo
  rw [admissibleBound_B32 0.18 1.6 5.5666305 x (by norm_num) hx1, admissibleBound_row2_rewrite hx1]
  set u := Real.sqrt (Real.log x / 5.5666305)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))
  have hsu_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hu3_eq : u ^ 3 = Real.sqrt u * (u ^ 2 * Real.sqrt u) := by
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    calc u ^ 3 = u ^ 2 * u := by ring
      _ = u ^ 2 * (Real.sqrt u * Real.sqrt u) := by rw [hsq]
      _ = Real.sqrt u * (u ^ 2 * Real.sqrt u) := by ring
  have hexp_eq : Real.exp (-1 * u) = Real.exp (-1.6 * u) * Real.exp (0.6 * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkey : 1.22 * 0.18 * (u ^ 2 * Real.sqrt u) ≤ 0.826 * Real.exp (0.6 * u) := by
    have hsq : (1.22 * 0.18 * (u ^ 2 * Real.sqrt u)) ^ 2 ≤ (0.826 * Real.exp (0.6 * u)) ^ 2 := by
      have hsu2 : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu_pos.le
      have hexp2 : (Real.exp (0.6 * u)) ^ 2 = Real.exp (1.2 * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hlhs : (1.22 * 0.18 * (u ^ 2 * Real.sqrt u)) ^ 2 = (1.22 * 0.18) ^ 2 * u ^ 5 := by
        calc (1.22 * 0.18 * (u ^ 2 * Real.sqrt u)) ^ 2
            = (1.22 * 0.18) ^ 2 * u ^ 4 * (Real.sqrt u) ^ 2 := by ring
          _ = (1.22 * 0.18) ^ 2 * u ^ 4 * u := by rw [hsu2]
          _ = (1.22 * 0.18) ^ 2 * u ^ 5 := by ring
      have hrhs : (0.826 * Real.exp (0.6 * u)) ^ 2 = 0.826 ^ 2 * Real.exp (1.2 * u) := by
        rw [mul_pow, hexp2]
      rw [hlhs, hrhs]
      have hp5 := poly5_le_exp_12 hu_pos.le
      have hu5_nn : 0 ≤ u ^ 5 := by positivity
      nlinarith
    nlinarith [sq_nonneg (0.826 * Real.exp (0.6 * u) - 1.22 * 0.18 * (u ^ 2 * Real.sqrt u)),
      Real.exp_pos (0.6 * u), hsu_pos]
  have hfac_nn : 0 ≤ Real.sqrt u * Real.exp (-1.6 * u) := by positivity
  calc 1.22 * (0.18 * u ^ 3 * Real.exp (-1.6 * u))
      = (Real.sqrt u * Real.exp (-1.6 * u)) * (1.22 * 0.18 * (u ^ 2 * Real.sqrt u)) := by
          rw [hu3_eq]; ring
    _ ≤ (Real.sqrt u * Real.exp (-1.6 * u)) * (0.826 * Real.exp (0.6 * u)) :=
          mul_le_mul_of_nonneg_left hkey hfac_nn
    _ = 0.826 * Real.sqrt u * (Real.exp (-1.6 * u) * Real.exp (0.6 * u)) := by ring
    _ = 0.826 * Real.sqrt u * Real.exp (-1 * u) := by rw [← hexp_eq]

end FKS2Cor23MidSol

/-! ### Challenge theorem for `FKS2Cor23Mid.v1` -/

theorem FKS2Cor23Mid.v1.challenge_corollary_23_mid_range
    (fks2_v1_corollary_14 : FKS2.v1.corollary_14)
    (fks2_v2_theorem_3 : FKS2.v2.theorem_3)
    (ch2_v1_corollary_1_3_psi : CH2.v1.corollary_1_3_psi)
    (bklnw_v2_corollary_5_1 : BKLNW.v2.corollary_5_1)
    (buthe_v1_theorem_2_psi : Buthe.v1.theorem_2_psi) :
    FKS2Cor23Mid.v1.corollary_23_mid_range := by
  intro x hx
  have hm0 : IEANTN.margin 0 = 1 := by unfold IEANTN.margin; norm_num
  rw [hm0, one_mul]
  by_cases h85 : x ≤ Real.exp 8.5
  · exact FKS2Cor23MidSol.corollary_23_small_range hx.1 h85
  · have h85' : Real.exp 8.5 ≤ x := le_of_not_ge h85
    have hB : max (3 / 2 : ℝ) (1 + (1.6 : ℝ) ^ 2 / (16 * 5.5666305)) ≤ 3 / 2 :=
      max_le le_rfl (by norm_num)
    have hshift : 1.6 / (2 * Real.sqrt 5.5666305) ≤ 0.340 := FKS2Cor23MidSol.shift_C_bounds
    have hshift_nn : 0 ≤ 1.6 / (2 * Real.sqrt 5.5666305) := by positivity
    by_cases h115 : x ≤ Real.exp 11.5
    · -- Regime 2: `[e^{8.5}, e^{11.5}]` via Call 1 to `FKS2.v2.theorem_3`
      have h2_le_e7 : (2 : ℝ) ≤ Real.exp 7 := by
        have := Real.add_one_le_exp (7 : ℝ); linarith
      have hc_le_s7 : 1.6 / (2 * Real.sqrt 5.5666305) ≤ Real.sqrt (Real.log (Real.exp 7)) := by
        rw [Real.log_exp]
        have hs7 : (2 : ℝ) ≤ Real.sqrt 7 := by
          have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ 7 by norm_num)
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith
      have hmax1 : max (Real.exp 7)
          (Real.exp ((1 + 1.6 / (2 * Real.sqrt 5.5666305)) ^ 2)) ≤ Real.exp 8.5 := by
        refine max_le (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_le_exp.mpr ?_)
        nlinarith
      have heth1 := FKS2Cor23MidSol.etheta_classical_b7
        fks2_v1_corollary_14 ch2_v1_corollary_1_3_psi bklnw_v2_corollary_5_1 buthe_v1_theorem_2_psi
      have hpi1 := fks2_v2_theorem_3 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 7) (Real.exp 8.5)
        (by norm_num) hB h2_le_e7 (by norm_num) (by norm_num) hc_le_s7 hmax1 heth1 x h85'
      have hmu1 := FKS2Cor23MidSol.muAsymp_call1_le buthe_v1_theorem_2_psi bklnw_v2_corollary_5_1
      have hdom1 := FKS2Cor23MidSol.regime2_le_row2 h85' h115
      have hadm_nn : 0 ≤ IEANTN.admissibleBound 0.45 (3 / 2) 1.6 5.5666305 x := by
        unfold IEANTN.admissibleBound
        have hlog : 0 ≤ Real.log x := Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans h85')
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
          (Real.exp_pos _).le
      have hmul_eq : IEANTN.admissibleBound
          ((1 + FKS2.v2.muAsymp 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 7) (Real.exp 8.5)) * 0.45)
          (3 / 2) 1.6 5.5666305 x =
          (1 + FKS2.v2.muAsymp 0.45 (3 / 2) 1.6 5.5666305 (Real.exp 7) (Real.exp 8.5)) *
          IEANTN.admissibleBound 0.45 (3 / 2) 1.6 5.5666305 x := by
        unfold IEANTN.admissibleBound; ring
      rw [hmul_eq] at hpi1
      exact hpi1.trans ((mul_le_mul_of_nonneg_right (by linarith) hadm_nn).trans hdom1)
    · -- Regime 3: `[e^{11.5}, e²⁰⁰⁰⁰]` via Call 2 to `FKS2.v2.theorem_3`
      have h115' : Real.exp 11.5 ≤ x := le_of_not_ge h115
      have h2_le_e85 : (2 : ℝ) ≤ Real.exp 8.5 := by
        have := Real.add_one_le_exp (8.5 : ℝ); linarith
      have hc_le_s85 : 1.6 / (2 * Real.sqrt 5.5666305) ≤ Real.sqrt (Real.log (Real.exp 8.5)) := by
        rw [Real.log_exp]
        have hs85 : (2 : ℝ) ≤ Real.sqrt 8.5 := by
          have h := Real.sqrt_le_sqrt (show (2 : ℝ) ^ 2 ≤ 8.5 by norm_num)
          rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith
      have hmax2 : max (Real.exp 8.5)
          (Real.exp ((1 + 1.6 / (2 * Real.sqrt 5.5666305)) ^ 2)) ≤ Real.exp 11.5 := by
        refine max_le (Real.exp_le_exp.mpr (by norm_num)) (Real.exp_le_exp.mpr ?_)
        nlinarith
      have heth2 := FKS2Cor23MidSol.etheta_classical_b85
        fks2_v1_corollary_14 ch2_v1_corollary_1_3_psi bklnw_v2_corollary_5_1 buthe_v1_theorem_2_psi
      have hpi2 := fks2_v2_theorem_3 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) (Real.exp 11.5)
        (by norm_num) hB h2_le_e85 (by norm_num) (by norm_num) hc_le_s85 hmax2 heth2 x h115'
      have hmu2 := FKS2Cor23MidSol.muAsymp_call2_le buthe_v1_theorem_2_psi bklnw_v2_corollary_5_1
      have hdom2 := FKS2Cor23MidSol.regime3_le_row2 h115'
      have hadm_nn : 0 ≤ IEANTN.admissibleBound 0.18 (3 / 2) 1.6 5.5666305 x := by
        unfold IEANTN.admissibleBound
        have hlog : 0 ≤ Real.log x := Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans h115')
        exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
          (Real.exp_pos _).le
      have hmul_eq : IEANTN.admissibleBound
          ((1 + FKS2.v2.muAsymp 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) (Real.exp 11.5)) * 0.18)
          (3 / 2) 1.6 5.5666305 x =
          (1 + FKS2.v2.muAsymp 0.18 (3 / 2) 1.6 5.5666305 (Real.exp 8.5) (Real.exp 11.5)) *
          IEANTN.admissibleBound 0.18 (3 / 2) 1.6 5.5666305 x := by
        unfold IEANTN.admissibleBound; ring
      rw [hmul_eq] at hpi2
      exact hpi2.trans ((mul_le_mul_of_nonneg_right (by linarith) hadm_nn).trans hdom2)
