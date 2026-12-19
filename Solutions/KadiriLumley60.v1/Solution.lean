/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v2.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.KadiriLumley60.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Nodes.PrimeInterval.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Solution: `KadiriLumley60.v1`

Proves `KadiriLumley60.v1.challenge_prime_in_interval_above_exp_60`:
for every real `x ≥ exp 60`, there is a prime `p` with `x * (1 - 1 / 1966196911) < p < x`.

Proof outline:
1. Monotonicity of `RiemannHypothesisUpTo` from `3 * 10^12` (`PlattTrudgian.v1.rh_up_to`) down to
   `8.5e11` unlocks row `(55, 8.5e11, 1.12494e-10)` of `Buthe2016.v1.theorem_1_table2`, yielding
   `|ψ(y) - y| ≤ 1.12494e-10 * y` for all `y ≥ exp 55`.
2. Applying `BKLNW.v2.corollary_5_1` at `b = 55` (with `BKLNW.v2.a₂ 55 ≤ 82`) gives
   `(ψ(y) - θ(y)) / y < 3e-12` for all `y ≥ exp 55`, hence `HasNumericalBound Eθ (1.2e-10) (exp 55)`.
3. Applying `PrimeInterval.v1.numericalBound_hasPrimeInInterval` to the interval
   `(x * (1 - 1 / 1966196911), x - 1]` produces a prime `p` with
   `x * (1 - 1 / 1966196911) < p ≤ x - 1 < x`.
-/

namespace KadiriLumley60Solution

open IEANTN Real

/-- Antitonicity of `RiemannHypothesisUpTo`. -/
private lemma rh_up_to_mono {T₁ T₂ : ℝ} (hle : T₁ ≤ T₂) (h : RiemannHypothesisUpTo T₂) :
    RiemannHypothesisUpTo T₁ := by
  refine ⟨fun ⟨s, hs⟩ => h.false ⟨s, hs.1, ⟨hs.2.1.1, hs.2.1.2.trans hle⟩, hs.2.2⟩⟩

/-- For any `z ≥ 1`, `BKLNW.v2.f z ≤ ⌊log z / log 2⌋₊`. -/
private lemma bklnw_f_le_floor {z : ℝ} (hz : 1 ≤ z) :
    BKLNW.v2.f z ≤ (⌊Real.log z / Real.log 2⌋₊ : ℝ) := by
  unfold BKLNW.v2.f
  have hterm : ∀ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊,
      z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3) ≤ 1 := by
    intro k hk
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hexp : (1 : ℝ) / (k : ℝ) - 1 / 3 ≤ 0 := by
      have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hk3
      linarith
    calc z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
        ≤ z ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hz hexp
      _ = 1 := Real.rpow_zero z
  calc ∑ k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, z ^ ((1 : ℝ) / (k : ℝ) - 1 / 3)
      ≤ ∑ _k ∈ Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 3 ⌊Real.log z / Real.log 2⌋₊).card : ℝ) := by simp
    _ ≤ (⌊Real.log z / Real.log 2⌋₊ : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show ⌊Real.log z / Real.log 2⌋₊ + 1 - 3 ≤ ⌊Real.log z / Real.log 2⌋₊ by omega)

/-- Elementary upper bound `⌊55 / log 2⌋₊ ≤ 80`. -/
private lemma floor_55_div_log_two_le : ⌊(55 : ℝ) / Real.log 2⌋₊ ≤ 80 := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlt : (55 : ℝ) / Real.log 2 < (81 : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).mpr hlt)

/-- Elementary upper bound `BKLNW.v2.a₂ 55 ≤ 82`. -/
private lemma bklnw_a2_55_le : BKLNW.v2.a₂ 55 ≤ 82 := by
  unfold BKLNW.v2.a₂
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hf1 : BKLNW.v2.f (Real.exp 55) ≤ 81 := by
    have hge1 : (1 : ℝ) ≤ Real.exp 55 := Real.one_le_exp (by norm_num)
    have h1 := bklnw_f_le_floor hge1
    rw [Real.log_exp] at h1
    have hfl : (⌊(55 : ℝ) / Real.log 2⌋₊ : ℝ) ≤ 80 := by
      exact_mod_cast floor_55_div_log_two_le
    linarith
  have hf2 : BKLNW.v2.f ((2 : ℝ) ^ (⌊(55 : ℝ) / Real.log 2⌋₊ + 1)) ≤ 81 := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (⌊(55 : ℝ) / Real.log 2⌋₊ + 1) :=
      one_le_pow₀ (by norm_num)
    have h2 := bklnw_f_le_floor hge1
    have hlogpow :
        Real.log ((2 : ℝ) ^ (⌊(55 : ℝ) / Real.log 2⌋₊ + 1)) / Real.log 2 =
          ((⌊(55 : ℝ) / Real.log 2⌋₊ + 1 : ℕ) : ℝ) := by
      rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    rw [hlogpow, Nat.floor_natCast] at h2
    have hfl : (⌊(55 : ℝ) / Real.log 2⌋₊ : ℝ) ≤ 80 := by
      exact_mod_cast floor_55_div_log_two_le
    push_cast at h2
    linarith
  have hmax : max (BKLNW.v2.f (Real.exp 55))
      (BKLNW.v2.f ((2 : ℝ) ^ (⌊(55 : ℝ) / Real.log 2⌋₊ + 1))) ≤ 81 :=
    max_le hf1 hf2
  nlinarith

/-- Lower bound `55 ≤ 38 * log 10`. -/
private lemma fifty_five_le_38_log_10 : (55 : ℝ) ≤ 38 * Real.log 10 := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ 10 := by norm_num
  have hlog10 : 3 * Real.log 2 ≤ Real.log 10 := by
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  linarith

/-- Lower bound `5 * 10 ^ 11 ≤ exp (55 / 2)`. -/
private lemma exp_55_div_2_ge : (5e11 : ℝ) ≤ Real.exp ((55 : ℝ) / 2) := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : ((2718 / 1000 : ℝ) ^ (27 : ℕ)) ≤ Real.exp 27 := by
    calc (2718 / 1000 : ℝ) ^ (27 : ℕ)
        ≤ (Real.exp 1) ^ (27 : ℕ) := pow_le_pow_left₀ (by norm_num) he 27
      _ = Real.exp ((27 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 27).symm
      _ = Real.exp 27 := by norm_num
  have hnum : (5e11 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (27 : ℕ) := by norm_num
  exact hnum.trans (hpow.trans (Real.exp_le_exp.mpr (by norm_num)))

/-- Lower bound `10 ^ 15 ≤ exp (110 / 3)`. -/
private lemma exp_110_div_3_ge : (1e15 : ℝ) ≤ Real.exp ((110 : ℝ) / 3) := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : ((2718 / 1000 : ℝ) ^ (36 : ℕ)) ≤ Real.exp 36 := by
    calc (2718 / 1000 : ℝ) ^ (36 : ℕ)
        ≤ (Real.exp 1) ^ (36 : ℕ) := pow_le_pow_left₀ (by norm_num) he 36
      _ = Real.exp ((36 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 36).symm
      _ = Real.exp 36 := by norm_num
  have hnum : (1e15 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (36 : ℕ) := by norm_num
  exact hnum.trans (hpow.trans (Real.exp_le_exp.mpr (by norm_num)))

/-- Lower bound `10 ^ 25 ≤ exp 60`. -/
private lemma exp_60_ge : (1e25 : ℝ) ≤ Real.exp 60 := by
  have he : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : ((2718 / 1000 : ℝ) ^ (60 : ℕ)) ≤ Real.exp 60 := by
    calc (2718 / 1000 : ℝ) ^ (60 : ℕ)
        ≤ (Real.exp 1) ^ (60 : ℕ) := pow_le_pow_left₀ (by norm_num) he 60
      _ = Real.exp ((60 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 60).symm
      _ = Real.exp 60 := by norm_num
  have hnum : (1e25 : ℝ) ≤ (2718 / 1000 : ℝ) ^ (60 : ℕ) := by norm_num
  exact hnum.trans hpow

/-- From `y ≥ exp 55`, we have `y ^ (1/2) / y ≤ 2e-12` and `y ^ (1/3) / y ≤ 1e-15`. -/
private lemma rpow_ratios_above_exp_55 {y : ℝ} (hy : Real.exp 55 ≤ y) :
    y ^ ((1 : ℝ) / 2) / y ≤ 2e-12 ∧ y ^ ((1 : ℝ) / 3) / y ≤ 1e-15 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 55) hy
  have h1 : y ^ ((1 : ℝ) / 2) / y ≤ 2e-12 := by
    have hdiv : y ^ ((1 : ℝ) / 2) / y = y ^ (-(1 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one y, ← Real.rpow_add hy_pos]
      norm_num
    rw [hdiv]
    have hmono : y ^ (-(1 : ℝ) / 2) ≤ (Real.exp 55) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos 55) hy (by norm_num)
    have hexp_eq : (Real.exp 55) ^ (-(1 : ℝ) / 2) = (Real.exp ((55 : ℝ) / 2))⁻¹ := by
      rw [← Real.exp_mul, show (55 : ℝ) * (-(1 : ℝ) / 2) = -((55 : ℝ) / 2) by ring, Real.exp_neg]
    rw [hexp_eq] at hmono
    have hinv : (Real.exp ((55 : ℝ) / 2))⁻¹ ≤ (5e11 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) exp_55_div_2_ge
    linarith [hmono.trans hinv]
  have h2 : y ^ ((1 : ℝ) / 3) / y ≤ 1e-15 := by
    have hdiv : y ^ ((1 : ℝ) / 3) / y = y ^ (-(2 : ℝ) / 3) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one y, ← Real.rpow_add hy_pos]
      norm_num
    rw [hdiv]
    have hmono : y ^ (-(2 : ℝ) / 3) ≤ (Real.exp 55) ^ (-(2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (Real.exp_pos 55) hy (by norm_num)
    have hexp_eq : (Real.exp 55) ^ (-(2 : ℝ) / 3) = (Real.exp ((110 : ℝ) / 3))⁻¹ := by
      rw [← Real.exp_mul, show (55 : ℝ) * (-(2 : ℝ) / 3) = -((110 : ℝ) / 3) by ring, Real.exp_neg]
    rw [hexp_eq] at hmono
    have hinv : (Real.exp ((110 : ℝ) / 3))⁻¹ ≤ (1e15 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) exp_110_div_3_ge
    linarith [hmono.trans hinv]
  exact ⟨h1, h2⟩

end KadiriLumley60Solution

open KadiriLumley60Solution in
theorem KadiriLumley60.v1.challenge_prime_in_interval_above_exp_60
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (buthe2016_v1_theorem_1_table2 : Buthe2016.v1.theorem_1_table2)
    (bklnw_v2_corollary_5_1 : BKLNW.v2.corollary_5_1)
    (primeinterval_v1_numericalbound_hasprimeininterval :
      PrimeInterval.v1.numericalBound_hasPrimeInInterval) :
    KadiriLumley60.v1.prime_in_interval_above_exp_60 := by
  -- Step 1: Extract RH up to 8.5e11 and the row b = 55 of Buthe2016 Table 2.
  have hrh : IEANTN.RiemannHypothesisUpTo 8.5e11 :=
    rh_up_to_mono (by norm_num) platttrudgian_v1_rh_up_to
  have hrow : ((55 : ℕ), (8.5e11 : ℝ), (1.12494e-10 : ℝ)) ∈ Buthe2016.v1.table2 := by
    simp [Buthe2016.v1.table2]
  have hpsi : ∀ y : ℝ, Real.exp 55 ≤ y →
      |Chebyshev.psi y - y| ≤ 1.12494e-10 * y := by
    intro y hy
    have h := buthe2016_v1_theorem_1_table2 _ hrow hrh y (by exact_mod_cast hy)
    simp only [IEANTN.margin, pow_zero, one_mul] at h
    exact h
  -- Step 2: Convert to HasNumericalBound Eθ (1.2e-10) (exp 55).
  have hEtheta : IEANTN.HasNumericalBound IEANTN.Eθ 1.2e-10 (Real.exp 55) := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 55) hy
    have hpsi_y := hpsi y hy
    have hdiff_lt := bklnw_v2_corollary_5_1 55 (by norm_num) fifty_five_le_38_log_10 y hy
    have htheta_le_psi : Chebyshev.theta y ≤ Chebyshev.psi y := Chebyshev.theta_le_psi y
    have hdiff_nonneg : 0 ≤ Chebyshev.psi y - Chebyshev.theta y := sub_nonneg.mpr htheta_le_psi
    have habs_tri : |Chebyshev.theta y - y| ≤
        |Chebyshev.psi y - y| + (Chebyshev.psi y - Chebyshev.theta y) := by
      have h1 : Chebyshev.theta y - y = (Chebyshev.psi y - y) - (Chebyshev.psi y - Chebyshev.theta y) := by
        ring
      rw [h1]
      calc |(Chebyshev.psi y - y) - (Chebyshev.psi y - Chebyshev.theta y)|
          ≤ |Chebyshev.psi y - y| + |Chebyshev.psi y - Chebyshev.theta y| := abs_sub _ _
        _ = |Chebyshev.psi y - y| + (Chebyshev.psi y - Chebyshev.theta y) := by
            rw [abs_of_nonneg hdiff_nonneg]
    have ⟨hr1, hr2⟩ := rpow_ratios_above_exp_55 hy
    have ha2 : BKLNW.v2.a₂ 55 ≤ 82 := bklnw_a2_55_le
    have hy13_nonneg : 0 ≤ y ^ ((1 : ℝ) / 3) / y := by positivity
    have hdiff_div : (Chebyshev.psi y - Chebyshev.theta y) / y ≤ 3e-12 := by
      have hstep1 : (Chebyshev.psi y - Chebyshev.theta y) / y ≤
          (1 + 1.93378e-8) * (y ^ ((1 : ℝ) / 2) / y) + BKLNW.v2.a₂ 55 * (y ^ ((1 : ℝ) / 3) / y) := by
        rw [div_le_iff₀ hy_pos]
        have hmul :
            ((1 + 1.93378e-8) * (y ^ ((1 : ℝ) / 2) / y) +
              BKLNW.v2.a₂ 55 * (y ^ ((1 : ℝ) / 3) / y)) * y =
            (1 + 1.93378e-8) * y ^ ((1 : ℝ) / 2) + BKLNW.v2.a₂ 55 * y ^ ((1 : ℝ) / 3) := by
          field_simp [hy_pos.ne']
        rw [hmul]
        exact hdiff_lt.le
      have hstep2 : BKLNW.v2.a₂ 55 * (y ^ ((1 : ℝ) / 3) / y) ≤ 82 * (1e-15 : ℝ) := by
        calc BKLNW.v2.a₂ 55 * (y ^ ((1 : ℝ) / 3) / y)
            ≤ 82 * (y ^ ((1 : ℝ) / 3) / y) := mul_le_mul_of_nonneg_right ha2 hy13_nonneg
          _ ≤ 82 * 1e-15 := mul_le_mul_of_nonneg_left hr2 (by norm_num)
      nlinarith
    have hpsi_div : |Chebyshev.psi y - y| / y ≤ 1.12494e-10 :=
      (div_le_iff₀ hy_pos).mpr hpsi_y
    unfold IEANTN.Eθ
    calc |Chebyshev.theta y - y| / y
        ≤ (|Chebyshev.psi y - y| + (Chebyshev.psi y - Chebyshev.theta y)) / y :=
          div_le_div_of_nonneg_right habs_tri hy_pos.le
      _ = |Chebyshev.psi y - y| / y + (Chebyshev.psi y - Chebyshev.theta y) / y := add_div _ _ _
      _ ≤ 1.12494e-10 + 3e-12 := add_le_add hpsi_div hdiff_div
      _ ≤ 1.2e-10 := by norm_num
  -- Step 3: Apply PrimeInterval.v1.numericalBound_hasPrimeInInterval on (y, y + h] ⊂ (y, x).
  intro x hx
  set y : ℝ := x * (1 - 1 / 1966196911)
  set h : ℝ := x / 1966196911 - 1
  have hx_ge : (1e25 : ℝ) ≤ x := exp_60_ge.trans hx
  have hh_pos : 0 < h := by
    dsimp only [h]
    linarith
  have hy_ge : Real.exp 55 ≤ y := by
    have hexp5 : (2 : ℝ) ≤ Real.exp 5 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact h1.trans (Real.exp_le_exp.mpr (by norm_num))
    have hexp60 : 2 * Real.exp 55 ≤ Real.exp 60 := by
      calc 2 * Real.exp 55 ≤ Real.exp 5 * Real.exp 55 :=
            mul_le_mul_of_nonneg_right hexp5 (Real.exp_pos 55).le
        _ = Real.exp (5 + 55) := (Real.exp_add 5 55).symm
        _ = Real.exp 60 := by norm_num
    dsimp only [y]
    nlinarith
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 55) hy_ge
  have hcond : (2 * y + h) * 1.2e-10 < h := by
    dsimp only [y, h]
    linarith
  obtain ⟨p, hp, hpy, hpyh⟩ :=
    primeinterval_v1_numericalbound_hasprimeininterval (Real.exp 55) y h 1.2e-10
      hEtheta hh_pos hy_ge hy_pos hcond
  refine ⟨p, hp, hpy, ?_⟩
  have hyh : y + h = x - 1 := by
    dsimp only [y, h]
    ring
  linarith
