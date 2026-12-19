/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kernel-checked small-range `Eπ` certificate on `[e⁶, e^{8.5}]`

Establishes, purely via `Nat` fixed-point arithmetic and `decide +kernel` (zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]`):
1. `epi_le_small_range`: `Eπ x ≤ 0.255` for all `x ∈ [e⁶, e^{8.5}]`.
2. `epi_exp_7_le`: `Eπ (e⁷) ≤ 0.061`.
3. `epi_exp_85_le`: `Eπ (e^{8.5}) ≤ 0.040`.
4. `admissibleBound_row2_ge_on_6_85`: `0.255 ≤ admissibleBound 0.826 0.25 1 5.5666305 x` for all
   `x ∈ [e⁶, e^{8.5}]`.

The grid uses points `e^{k/10}` (`k = 7, ..., 85`), so `log (e^{k/10}) = k/10` is exact by
`Real.log_exp` and requires no logarithm approximation beyond `log 2 > 0.69`. On every cell
`[e^{k/10}, e^{(k+1)/10}]`, `Li` is bracketed by Riemann step bounds and `π` is computed via a
kernel-verified trial-division sieve using the 19 primes `≤ 67` (valid up to `71² - 1 = 5040`).
-/

namespace FKS2Cor23MidSol

open Real IEANTN

/-! ### Fixed-point exponential brackets for `e^{k/10}` (`S = 10000`) -/

def S : ℕ := 10000

private lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb']
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_le_nat_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have hle : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    rw [mul_comm] at h1
    have h2 := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast hle

private lemma exp_one_tenth_bounds :
    (11051709 : ℝ) / 10000000 ≤ Real.exp ((1 : ℝ) / 10) ∧
      Real.exp ((1 : ℝ) / 10) ≤ (11051710 : ℝ) / 10000000 := by
  constructor
  · have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 10 by norm_num) 7
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    simp only [Nat.factorial] at hsum
    norm_num at hsum
    linarith
  · have hbd := Real.exp_bound (x := (1 : ℝ) / 10) (n := 7) (by norm_num) (by norm_num)
    have hle := (abs_sub_le_iff.mp hbd).1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hle
    simp only [Nat.factorial] at hle
    norm_num at hle
    linarith

def expLoStep (e : ℕ) : ℕ := (e * 11051709) / 10000000
def expHiStep (e : ℕ) : ℕ := (e * 11051710 + 9999999) / 10000000

def expLo : ℕ → ℕ
  | 0 => S
  | k + 1 => expLoStep (expLo k)

def expHi : ℕ → ℕ
  | 0 => S
  | k + 1 => expHiStep (expHi k)

lemma expLo_sound (k : ℕ) : ((expLo k : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp ((k : ℝ) / 10) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  induction k with
  | zero =>
      simp [expLo, S]
  | succ k ih =>
      have hexp1 : (11051709 : ℝ) / 10000000 ≤ Real.exp ((1 : ℝ) / 10) := exp_one_tenth_bounds.1
      have hdiv := nat_div_le_real_div (expLo k * 11051709) 10000000 (by norm_num)
      have hstep : ((expLo (k + 1) : ℕ) : ℝ) / (S : ℝ)
          ≤ ((expLo k : ℕ) : ℝ) / (S : ℝ) * ((11051709 : ℝ) / 10000000) := by
        change ((expLoStep (expLo k) : ℕ) : ℝ) / (S : ℝ) ≤ _
        unfold expLoStep
        have h1 := div_le_div_of_nonneg_right hdiv hS.le
        push_cast at h1 ⊢
        linarith [show ((expLo k : ℝ) * 11051709) / 10000000 / (S : ℝ) =
          (expLo k : ℝ) / (S : ℝ) * (11051709 / 10000000) by ring]
      have hmul : ((expLo k : ℕ) : ℝ) / (S : ℝ) * ((11051709 : ℝ) / 10000000)
          ≤ Real.exp ((k : ℝ) / 10) * Real.exp ((1 : ℝ) / 10) :=
        mul_le_mul ih hexp1 (by norm_num) (Real.exp_pos _).le
      have hadd : Real.exp ((k : ℝ) / 10) * Real.exp ((1 : ℝ) / 10)
          = Real.exp (((k + 1 : ℕ) : ℝ) / 10) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      linarith

lemma expHi_sound (k : ℕ) : Real.exp ((k : ℝ) / 10) ≤ ((expHi k : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  induction k with
  | zero =>
      simp [expHi, S]
  | succ k ih =>
      have hexp1 : Real.exp ((1 : ℝ) / 10) ≤ (11051710 : ℝ) / 10000000 := exp_one_tenth_bounds.2
      have hdiv := real_div_le_nat_ceil_div (expHi k * 11051710) 10000000 (by norm_num)
      have hadd : Real.exp (((k + 1 : ℕ) : ℝ) / 10)
          = Real.exp ((k : ℝ) / 10) * Real.exp ((1 : ℝ) / 10) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      have hmul : Real.exp ((k : ℝ) / 10) * Real.exp ((1 : ℝ) / 10)
          ≤ ((expHi k : ℕ) : ℝ) / (S : ℝ) * ((11051710 : ℝ) / 10000000) :=
        mul_le_mul ih hexp1 (Real.exp_pos _).le (by positivity)
      have hstep : ((expHi k : ℕ) : ℝ) / (S : ℝ) * ((11051710 : ℝ) / 10000000)
          ≤ ((expHi (k + 1) : ℕ) : ℝ) / (S : ℝ) := by
        change _ ≤ ((expHiStep (expHi k) : ℕ) : ℝ) / (S : ℝ)
        unfold expHiStep
        have h1 := div_le_div_of_nonneg_right hdiv hS.le
        have heq : expHi k * 11051710 + 10000000 - 1 = expHi k * 11051710 + 9999999 := by omega
        rw [heq] at h1
        push_cast at h1 ⊢
        linarith [show ((expHi k : ℝ) * 11051710) / 10000000 / (S : ℝ) =
          (expHi k : ℝ) / (S : ℝ) * (11051710 / 10000000) by ring]
      linarith

/-! ### Fixed-point `Li(e^{k/10})` brackets via Riemann step bounds -/

def dxLo (k : ℕ) : ℕ := (expLo k * 1051709) / 10000000
def dxHi (k : ℕ) : ℕ := (expHi k * 1051710 + 9999999) / 10000000

def liLo : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k < 7 then 0 else liLo k + (dxLo k * 10) / (k + 1)

def liHi : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if k < 6 then 0
      else if k = 6 then ((expHi 7 - 2 * S) * 100 + 68) / 69
      else liHi k + (dxHi k * 10 + k - 1) / k

private lemma two_le_exp_seven_tenths : (2 : ℝ) ≤ Real.exp ((7 : ℝ) / 10) := by
  have h := expLo_sound 7
  have hnum : (2 : ℝ) ≤ ((expLo 7 : ℕ) : ℝ) / (S : ℝ) := by
    have hv : expLo 7 = 20132 := by decide
    rw [hv]
    unfold S
    norm_num
  exact hnum.trans (by simpa using h)

private lemma intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith)) hlog.ne').continuousWithinAt

private lemma dx_bounds (k : ℕ) :
    ((dxLo k : ℕ) : ℝ) / (S : ℝ) ≤ Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10) ∧
      Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10) ≤ ((dxHi k : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hdiff : Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10)
      = Real.exp ((k : ℝ) / 10) * (Real.exp ((1 : ℝ) / 10) - 1) := by
    have hadd : Real.exp (((k + 1 : ℕ) : ℝ) / 10)
        = Real.exp ((k : ℝ) / 10) * Real.exp ((1 : ℝ) / 10) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hadd]; ring
  rw [hdiff]
  have ⟨h1, h2⟩ := exp_one_tenth_bounds
  constructor
  · have hdiv := nat_div_le_real_div (expLo k * 1051709) 10000000 (by norm_num)
    have hstep : ((dxLo k : ℕ) : ℝ) / (S : ℝ)
        ≤ ((expLo k : ℕ) : ℝ) / (S : ℝ) * ((1051709 : ℝ) / 10000000) := by
      unfold dxLo
      have hd := div_le_div_of_nonneg_right hdiv hS.le
      push_cast at hd ⊢
      linarith [show ((expLo k : ℝ) * 1051709) / 10000000 / (S : ℝ) =
        (expLo k : ℝ) / (S : ℝ) * (1051709 / 10000000) by ring]
    have hmul : ((expLo k : ℕ) : ℝ) / (S : ℝ) * ((1051709 : ℝ) / 10000000)
        ≤ Real.exp ((k : ℝ) / 10) * (Real.exp ((1 : ℝ) / 10) - 1) :=
      mul_le_mul (expLo_sound k) (by linarith) (by norm_num) (Real.exp_pos _).le
    exact hstep.trans hmul
  · have hdiv := real_div_le_nat_ceil_div (expHi k * 1051710) 10000000 (by norm_num)
    have hmul : Real.exp ((k : ℝ) / 10) * (Real.exp ((1 : ℝ) / 10) - 1)
        ≤ ((expHi k : ℕ) : ℝ) / (S : ℝ) * ((1051710 : ℝ) / 10000000) :=
      mul_le_mul (expHi_sound k) (by linarith) (by linarith) (by positivity)
    have hstep : ((expHi k : ℕ) : ℝ) / (S : ℝ) * ((1051710 : ℝ) / 10000000)
        ≤ ((dxHi k : ℕ) : ℝ) / (S : ℝ) := by
      unfold dxHi
      have hd := div_le_div_of_nonneg_right hdiv hS.le
      have heq : expHi k * 1051710 + 10000000 - 1 = expHi k * 1051710 + 9999999 := by omega
      rw [heq] at hd
      push_cast at hd ⊢
      linarith [show ((expHi k : ℝ) * 1051710) / 10000000 / (S : ℝ) =
        (expHi k : ℝ) / (S : ℝ) * (1051710 / 10000000) by ring]
    exact hmul.trans hstep

lemma li_step_bounds (k : ℕ) (hk : 7 ≤ k) :
    (Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10)) * (10 / ((k + 1 : ℕ) : ℝ))
      ≤ Li (Real.exp (((k + 1 : ℕ) : ℝ) / 10)) - Li (Real.exp ((k : ℝ) / 10)) ∧
    Li (Real.exp (((k + 1 : ℕ) : ℝ) / 10)) - Li (Real.exp ((k : ℝ) / 10))
      ≤ (Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10)) * (10 / (k : ℝ)) := by
  set a : ℝ := Real.exp ((k : ℝ) / 10)
  set b : ℝ := Real.exp (((k + 1 : ℕ) : ℝ) / 10)
  have h2a : (2 : ℝ) ≤ a := by
    refine two_le_exp_seven_tenths.trans (Real.exp_le_exp.mpr ?_)
    have hk' : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hab : a ≤ b := by
    refine Real.exp_le_exp.mpr ?_
    push_cast; linarith
  have hsplit : Li b - Li a = ∫ t in a..b, 1 / Real.log t := by
    unfold Li
    have h1 := intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) h2a
    have h2 := intervalIntegrable_inv_log (by linarith : (1 : ℝ) < a) hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  rw [hsplit]
  have hint := intervalIntegrable_inv_log (by linarith : (1 : ℝ) < a) hab
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hpt : ∀ t ∈ Set.Icc a b, 10 / ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1]
      have ht1 : 1 < t := by linarith [ht.1]
      have hlogpos : 0 < Real.log t := Real.log_pos ht1
      have hlogle : Real.log t ≤ ((k + 1 : ℕ) : ℝ) / 10 := by
        rw [← Real.log_exp (((k + 1 : ℕ) : ℝ) / 10)]
        exact Real.log_le_log htpos ht.2
      rw [div_le_div_iff₀ hk1pos hlogpos]
      linarith
    have hmono := intervalIntegral.integral_mono_on hab
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b) hint hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  · have hpt : ∀ t ∈ Set.Icc a b, 1 / Real.log t ≤ 10 / (k : ℝ) := by
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hlogpos : 0 < Real.log t := Real.log_pos ht1
      have hlogge : (k : ℝ) / 10 ≤ Real.log t := by
        rw [← Real.log_exp ((k : ℝ) / 10)]
        exact Real.log_le_log (Real.exp_pos _) ht.1
      rw [div_le_div_iff₀ hlogpos hkpos]
      linarith
    have hmono := intervalIntegral.integral_mono_on hab hint
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) a b) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono

lemma liLo_sound (k : ℕ) (hk : 7 ≤ k) :
    ((liLo k : ℕ) : ℝ) / (S : ℝ) ≤ Li (Real.exp ((k : ℝ) / 10)) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  induction k, hk using Nat.le_induction with
  | base =>
      have hval : liLo 7 = 0 := by decide
      rw [hval]
      simp only [Nat.cast_zero, zero_div]
      unfold Li
      exact intervalIntegral.integral_nonneg two_le_exp_seven_tenths fun t ht => by
        have ht1 : 1 < t := by linarith [ht.1]
        exact div_nonneg (by norm_num) (Real.log_pos ht1).le
  | succ k hk ih =>
      have hrec : liLo (k + 1) = liLo k + (dxLo k * 10) / (k + 1) := by
        simp only [liLo, Nat.not_lt.mpr hk, ↓reduceIte]
      rw [hrec]
      have hdiv := nat_div_le_real_div (dxLo k * 10) (k + 1) (by omega)
      have hdx := (dx_bounds k).1
      have hstep := (li_step_bounds k hk).1
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hterm : (((dxLo k * 10) / (k + 1) : ℕ) : ℝ) / (S : ℝ)
          ≤ (Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10)) *
              (10 / ((k + 1 : ℕ) : ℝ)) := by
        have h1 : (((dxLo k * 10) / (k + 1) : ℕ) : ℝ) / (S : ℝ)
            ≤ ((dxLo k : ℕ) : ℝ) / (S : ℝ) * (10 / ((k + 1 : ℕ) : ℝ)) := by
          have hd := div_le_div_of_nonneg_right hdiv hS.le
          push_cast at hd ⊢
          linarith [show ((dxLo k : ℝ) * 10) / ((k : ℝ) + 1) / (S : ℝ) =
            (dxLo k : ℝ) / (S : ℝ) * (10 / ((k : ℝ) + 1)) by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hdx (by positivity))
      have hadd : ((liLo k + (dxLo k * 10) / (k + 1) : ℕ) : ℝ) / (S : ℝ)
          = (liLo k : ℝ) / (S : ℝ) + (((dxLo k * 10) / (k + 1) : ℕ) : ℝ) / (S : ℝ) := by
        rw [Nat.cast_add, add_div]
      linarith

lemma liHi_sound (k : ℕ) (hk : 7 ≤ k) :
    Li (Real.exp ((k : ℝ) / 10)) ≤ ((liHi k : ℕ) : ℝ) / (S : ℝ) := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  induction k, hk using Nat.le_induction with
  | base =>
      unfold Li
      have h2e : (2 : ℝ) ≤ Real.exp ((7 : ℝ) / 10) := two_le_exp_seven_tenths
      have hlog2 : (69 : ℝ) / 100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hint := intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) h2e
      have hpt : ∀ t ∈ Set.Icc (2 : ℝ) (Real.exp ((7 : ℝ) / 10)),
          1 / Real.log t ≤ 100 / 69 := by
        intro t ht
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
        have hlogpos : 0 < Real.log t := by linarith
        rw [div_le_div_iff₀ hlogpos (by norm_num)]
        linarith
      have hmono := intervalIntegral.integral_mono_on h2e hint
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hehi : Real.exp ((7 : ℝ) / 10) - 2 ≤ ((expHi 7 - 2 * S : ℕ) : ℝ) / (S : ℝ) := by
        have h7 := expHi_sound 7
        have hge : 2 * S ≤ expHi 7 := by decide
        have hcast : ((expHi 7 - 2 * S : ℕ) : ℝ) = (expHi 7 : ℝ) - 2 * (S : ℝ) := by
          rw [Nat.cast_sub hge]
          push_cast
          rfl
        rw [hcast, sub_div, mul_div_cancel_right₀ _ hS.ne']
        simpa using h7
      have hceil := real_div_le_nat_ceil_div ((expHi 7 - 2 * S) * 100) 69 (by norm_num)
      have hval : liHi 7 = ((expHi 7 - 2 * S) * 100 + 68) / 69 := by decide
      rw [hval]
      have hfin : ((expHi 7 - 2 * S : ℕ) : ℝ) / (S : ℝ) * (100 / 69)
          ≤ ((((expHi 7 - 2 * S) * 100 + 68) / 69 : ℕ) : ℝ) / (S : ℝ) := by
        have hd := div_le_div_of_nonneg_right hceil hS.le
        have heq : (expHi 7 - 2 * S) * 100 + 69 - 1 = (expHi 7 - 2 * S) * 100 + 68 := by omega
        rw [heq] at hd
        push_cast at hd ⊢
        linarith [show (((expHi 7 - 2 * S : ℕ) : ℝ) * 100) / 69 / (S : ℝ) =
          ((expHi 7 - 2 * S : ℕ) : ℝ) / (S : ℝ) * (100 / 69) by ring]
      exact hmono.trans ((mul_le_mul_of_nonneg_right hehi (by norm_num)).trans hfin)
  | succ k hk ih =>
      have hrec : liHi (k + 1) = liHi k + (dxHi k * 10 + k - 1) / k := by
        have h1 : ¬ k < 6 := by omega
        have h2 : ¬ k = 6 := by omega
        simp only [liHi, h1, h2, ↓reduceIte]
      rw [hrec]
      have hdiv := real_div_le_nat_ceil_div (dxHi k * 10) k (by omega)
      have hdx := (dx_bounds k).2
      have hstep := (li_step_bounds k hk).2
      have hterm : (Real.exp (((k + 1 : ℕ) : ℝ) / 10) - Real.exp ((k : ℝ) / 10)) * (10 / (k : ℝ))
          ≤ (((dxHi k * 10 + k - 1) / k : ℕ) : ℝ) / (S : ℝ) := by
        have h1 : ((dxHi k : ℕ) : ℝ) / (S : ℝ) * (10 / (k : ℝ))
            ≤ (((dxHi k * 10 + k - 1) / k : ℕ) : ℝ) / (S : ℝ) := by
          have hd := div_le_div_of_nonneg_right hdiv hS.le
          push_cast at hd ⊢
          linarith [show ((dxHi k : ℝ) * 10) / (k : ℝ) / (S : ℝ) =
            (dxHi k : ℝ) / (S : ℝ) * (10 / (k : ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_right hdx (by positivity)).trans h1
      have hadd : ((liHi k + (dxHi k * 10 + k - 1) / k : ℕ) : ℝ) / (S : ℝ)
          = (liHi k : ℝ) / (S : ℝ) + (((dxHi k * 10 + k - 1) / k : ℕ) : ℝ) / (S : ℝ) := by
        rw [Nat.cast_add, add_div]
      linarith

/-! ### Fast kernel-verified trial-division prime sieve up to `5040` (`< 71²`) -/

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def isPrimeSmall (n : ℕ) : Bool :=
  2 ≤ n && (smallPrimes.any (· == n) || smallPrimes.all (fun p => n % p != 0))

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  decide

private lemma prime_lt_71_mem : ∀ p : Fin 71, Nat.Prime p.1 → p.1 ∈ smallPrimes := by
  decide

lemma isPrimeSmall_iff {n : ℕ} (hn : n ≤ 5040) : isPrimeSmall n = true ↔ Nat.Prime n := by
  unfold isPrimeSmall
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, ⟨p, hp, rfl⟩ | hall⟩
    · exact smallPrimes_prime p hp
    · by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : Nat.Prime n.minFac := Nat.minFac_prime hne1
      have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hlt71 : n.minFac < 71 := by nlinarith
      have hmem : n.minFac ∈ smallPrimes := prime_lt_71_mem ⟨n.minFac, hlt71⟩ hmp
      have hmod := hall n.minFac hmem
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    by_cases hmem : n ∈ smallPrimes
    · exact Or.inl ⟨n, hmem, rfl⟩
    · right
      intro q hq hmod
      have hqp : Nat.Prime q := smallPrimes_prime q hq
      have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · exact hqp.ne_one rfl
      · exact hmem hq

def advancePi (n c target : ℕ) : ℕ :=
  if _h : n < target then
    advancePi (n + 1) (c + if isPrimeSmall (n + 1) then 1 else 0) target
  else c
termination_by target - n

lemma advancePi_eq {n c target : ℕ} (hn : n ≤ target) (ht : target ≤ 5040)
    (hc : c = Nat.primeCounting n) : advancePi n c target = Nat.primeCounting target := by
  induction h : target - n generalizing n c with
  | zero =>
      have heq : n = target := by omega
      subst heq
      unfold advancePi
      simp [hc]
  | succ d ih =>
      have hlt : n < target := by omega
      unfold advancePi
      simp only [hlt, ↓reduceDIte]
      have hstep : Nat.primeCounting (n + 1) =
          Nat.primeCounting n + if isPrimeSmall (n + 1) then 1 else 0 := by
        unfold Nat.primeCounting Nat.primeCounting'
        rw [Nat.count_succ]
        have hiff := isPrimeSmall_iff (n := n + 1) (by omega)
        by_cases hp : Nat.Prime (n + 1)
        · simp [hp, hiff.mpr hp]
        · have hf : isPrimeSmall (n + 1) = false := by
            cases hbool : isPrimeSmall (n + 1)
            · rfl
            · exact absurd (hiff.mp hbool) hp
          simp [hp, hf]
      exact ih (by omega) (by rw [hc, hstep]) (by omega)

/-! ### Kernel-verified grid certificate across `[e⁶, e^{8.5}]` -/

def cellOk (k pa pb : ℕ) : Bool :=
  (S * pb ≤ liLo k || (S * pb - liLo k) * 1000 * k ≤ 2550 * expLo k) &&
  (liHi (k + 1) ≤ S * pa || (liHi (k + 1) - S * pa) * 1000 * k ≤ 2550 * expLo k)

def checkGridFrom (k n c : ℕ) : Bool :=
  if _h : k < 85 then
    let na := expLo k / S
    let nb := expHi (k + 1) / S
    if n ≤ na && na ≤ nb && nb ≤ 5040 then
      let pa := advancePi n c na
      let pb := advancePi na pa nb
      cellOk k pa pb && checkGridFrom (k + 1) na pa
    else false
  else true
termination_by 85 - k

private lemma checkGrid_verified : checkGridFrom 60 0 0 = true := by
  decide +kernel

private lemma grid_sound_aux (k n c : ℕ) (hk : 60 ≤ k) (hk85 : k ≤ 85)
    (hc : c = Nat.primeCounting n) (hchk : checkGridFrom k n c = true) :
    ∀ j, k ≤ j → j < 85 →
      cellOk j (Nat.primeCounting (expLo j / S)) (Nat.primeCounting (expHi (j + 1) / S)) = true := by
  induction hd : 85 - k generalizing k n c with
  | zero =>
      intro j hkj hj85; omega
  | succ d ih =>
      have hklt : k < 85 := by omega
      unfold checkGridFrom at hchk
      simp only [hklt, ↓reduceDIte] at hchk
      split_ifs at hchk with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hchk
      rcases hcond with ⟨⟨hna, hnab⟩, hnb⟩
      have hpa : advancePi n c (expLo k / S) = Nat.primeCounting (expLo k / S) :=
        advancePi_eq hna (by omega) hc
      have hpb : advancePi (expLo k / S) (advancePi n c (expLo k / S)) (expHi (k + 1) / S) =
          Nat.primeCounting (expHi (k + 1) / S) :=
        advancePi_eq hnab hnb hpa
      intro j hkj hj85
      by_cases hjk : j = k
      · subst hjk
        rw [← hpa, ← hpb]
        exact hchk.1
      · exact ih (k + 1) (expLo k / S) (advancePi n c (expLo k / S)) (by omega) (by omega)
          hpa hchk.2 (by omega) j (by omega) hj85

private lemma cell_epi_le {k : ℕ} (hk60 : 60 ≤ k) (hk85 : k < 85)
    {x : ℝ} (hxlo : Real.exp ((k : ℝ) / 10) ≤ x) (hxhi : x ≤ Real.exp (((k + 1 : ℕ) : ℝ) / 10)) :
    Eπ x ≤ 0.255 := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hk7 : 7 ≤ k := by omega
  have hcell := grid_sound_aux 60 0 0 (by omega) (by omega) (by decide) checkGrid_verified k hk60 hk85
  unfold cellOk at hcell
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcell
  set na := expLo k / S
  set nb := expHi (k + 1) / S
  have hna_le : (na : ℝ) ≤ x := by
    have h1 := nat_div_le_real_div (expLo k) S (by unfold S; positivity)
    exact h1.trans ((expLo_sound k).trans hxlo)
  have hfl_ge : na ≤ ⌊x⌋₊ := Nat.le_floor hna_le
  have hfl_le : ⌊x⌋₊ ≤ nb := by
    have h1 : x ≤ ((expHi (k + 1) : ℕ) : ℝ) / (S : ℝ) := hxhi.trans (expHi_sound (k + 1))
    have hlt : x < ((nb + 1 : ℕ) : ℝ) := by
      have hdiv : ((expHi (k + 1) : ℕ) : ℝ) / (S : ℝ) < ((nb + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hS]
        have hlt_nat : expHi (k + 1) < (nb + 1) * S := by
          have h1 := Nat.div_add_mod (expHi (k + 1)) S
          have h2 := Nat.mod_lt (expHi (k + 1)) (by unfold S; positivity : 0 < S)
          change expHi (k + 1) < (expHi (k + 1) / S + 1) * S
          nlinarith
        exact_mod_cast hlt_nat
      exact lt_of_le_of_lt h1 hdiv
    exact Nat.le_of_lt_succ ((Nat.floor_lt (by linarith [Real.exp_pos ((k : ℝ) / 10)])).mpr hlt)
  have hpi_lo : (Nat.primeCounting na : ℝ) ≤ primeCounting x := by
    unfold primeCounting
    exact_mod_cast Nat.monotone_primeCounting hfl_ge
  have hpi_hi : primeCounting x ≤ (Nat.primeCounting nb : ℝ) := by
    unfold primeCounting
    exact_mod_cast Nat.monotone_primeCounting hfl_le
  have h2lo : (2 : ℝ) ≤ Real.exp ((k : ℝ) / 10) := by
    refine two_le_exp_seven_tenths.trans (Real.exp_le_exp.mpr ?_)
    have : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
    linarith
  have hli_lo : ((liLo k : ℕ) : ℝ) / (S : ℝ) ≤ Li x := by
    refine (liLo_sound k hk7).trans ?_
    unfold Li
    have h1 := intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) h2lo
    have h2 := intervalIntegrable_inv_log (by linarith) hxlo
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hnn : 0 ≤ ∫ t in Real.exp ((k : ℝ) / 10)..x, 1 / Real.log t :=
      intervalIntegral.integral_nonneg hxlo fun t ht =>
        div_nonneg (by norm_num) (Real.log_pos (by linarith [ht.1])).le
    linarith
  have hli_hi : Li x ≤ ((liHi (k + 1) : ℕ) : ℝ) / (S : ℝ) := by
    refine (le_trans ?_ (liHi_sound (k + 1) (by omega)))
    unfold Li
    have h1 := intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) (h2lo.trans hxlo)
    have h2 := intervalIntegrable_inv_log (by linarith) hxhi
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hnn : 0 ≤ ∫ t in x..Real.exp (((k + 1 : ℕ) : ℝ) / 10), 1 / Real.log t :=
      intervalIntegral.integral_nonneg hxhi fun t ht =>
        div_nonneg (by norm_num) (Real.log_pos (by linarith [ht.1])).le
    linarith
  -- Lower bound `x / log x ≥ exp(k/10) / (k/10)` since `t ↦ t / log t` increases on `[e, ∞)`
  -- Even simpler: `x / log x ≥ exp(k/10) / ((k+1)/10)`? Wait: let's check `x / log x ≥ exp(k/10) / (k/10)`!
  -- Actually `log x - log (exp (k/10)) = log (x / exp (k/10)) ≤ x / exp (k/10) - 1`, so
  -- `log x / (k/10) = 1 + log(x/a)/(k/10) ≤ 1 + (x/a - 1)/(k/10) ≤ 1 + (x/a - 1) = x/a` (since `k/10 ≥ 6 ≥ 1`)!
  -- Hence `a / (k/10) ≤ x / log x` in 4 lines, ZERO derivatives!!
  have ha_pos : (0 : ℝ) < Real.exp ((k : ℝ) / 10) := Real.exp_pos _
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le ha_pos hxlo
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hratio_ge : ((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10) ≤ x / Real.log x := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) / 10 := by
      have : (60 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk60
      linarith
    have hlog_div : Real.log x - (k : ℝ) / 10 ≤ x / Real.exp ((k : ℝ) / 10) - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos ha_pos)
      rw [Real.log_div hx_pos.ne' ha_pos.ne', Real.log_exp] at h1
      exact h1
    have hxa : (1 : ℝ) ≤ x / Real.exp ((k : ℝ) / 10) := (one_le_div ha_pos).mpr hxlo
    have hlogx_le : Real.log x ≤ ((k : ℝ) / 10) * (x / Real.exp ((k : ℝ) / 10)) := by
      nlinarith [hlog_div, hk_ge1, hxa]
    have hmain : Real.exp ((k : ℝ) / 10) / ((k : ℝ) / 10) ≤ x / Real.log x := by
      rw [div_le_div_iff₀ (by positivity) hlogx_pos]
      have hmul := mul_le_mul_of_nonneg_left hlogx_le ha_pos.le
      have hcancel : Real.exp ((k : ℝ) / 10) * (((k : ℝ) / 10) * (x / Real.exp ((k : ℝ) / 10)))
          = x * ((k : ℝ) / 10) := by field_simp
      linarith
    exact (div_le_div_of_nonneg_right (expLo_sound k) (by positivity)).trans hmain
  have hden_pos : (0 : ℝ) < x / Real.log x := div_pos hx_pos hlogx_pos
  unfold Eπ
  rw [div_le_iff₀ hden_pos, abs_le]
  have hbound : (0.255 : ℝ) * (((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10))
      ≤ 0.255 * (x / Real.log x) := mul_le_mul_of_nonneg_left hratio_ge (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  constructor
  · -- `-(0.255 * (x / log x)) ≤ primeCounting x - Li x`
    by_cases hle : liHi (k + 1) ≤ S * Nat.primeCounting na
    · have hle' : ((liHi (k + 1) : ℕ) : ℝ) / (S : ℝ) ≤ (Nat.primeCounting na : ℝ) := by
        rw [div_le_iff₀ hS]
        have hcast : ((liHi (k + 1) : ℕ) : ℝ) ≤ ((S * Nat.primeCounting na : ℕ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hcast
        linarith
      linarith [hbound, hden_pos]
    · have hge : S * Nat.primeCounting na ≤ liHi (k + 1) := by omega
      have hbd : (liHi (k + 1) - S * Nat.primeCounting na) * 1000 * k ≤ 2550 * expLo k :=
        hcell.2.resolve_left hle
      have hcast : (((liHi (k + 1) - S * Nat.primeCounting na) * 1000 * k : ℕ) : ℝ)
          ≤ ((2550 * expLo k : ℕ) : ℝ) := by exact_mod_cast hbd
      have hsub : ((liHi (k + 1) - S * Nat.primeCounting na : ℕ) : ℝ)
          = (liHi (k + 1) : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ) := by
        have := Nat.cast_sub (R := ℝ) hge
        push_cast at this; exact this
      push_cast at hcast
      rw [hsub] at hcast
      have hdiff : ((liHi (k + 1) : ℕ) : ℝ) / (S : ℝ) - (Nat.primeCounting na : ℝ)
          ≤ 0.255 * (((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
        have h1 : (((liHi (k + 1) : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) / (S : ℝ))
            ≤ 0.255 * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
          have heq1 : ((liHi (k + 1) : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) / (S : ℝ)
              = (((liHi (k + 1) : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) * 1000 * (k : ℝ)) /
                (1000 * (S : ℝ) * (k : ℝ)) := by field_simp
          have heq2 : (0.255 : ℝ) * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10))
              = (2550 * (expLo k : ℝ)) / (1000 * (S : ℝ) * (k : ℝ)) := by field_simp; ring
          rw [heq1, heq2]
          exact div_le_div_of_nonneg_right hcast (by positivity)
        have heq0 : ((liHi (k + 1) : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) / (S : ℝ)
            = (liHi (k + 1) : ℝ) / (S : ℝ) - (Nat.primeCounting na : ℝ) := by field_simp
        linarith
      linarith
  · -- `primeCounting x - Li x ≤ 0.255 * (x / log x)`
    by_cases hle : S * Nat.primeCounting nb ≤ liLo k
    · have hle' : (Nat.primeCounting nb : ℝ) ≤ ((liLo k : ℕ) : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ hS]
        have hcast : ((S * Nat.primeCounting nb : ℕ) : ℝ) ≤ ((liLo k : ℕ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hcast
        linarith
      linarith [hbound, hden_pos]
    · have hgt : liLo k ≤ S * Nat.primeCounting nb := by omega
      have hbd : (S * Nat.primeCounting nb - liLo k) * 1000 * k ≤ 2550 * expLo k :=
        hcell.1.resolve_left hle
      have hcast : (((S * Nat.primeCounting nb - liLo k) * 1000 * k : ℕ) : ℝ)
          ≤ ((2550 * expLo k : ℕ) : ℝ) := by exact_mod_cast hbd
      have hsub : ((S * Nat.primeCounting nb - liLo k : ℕ) : ℝ)
          = (S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ) := by
        have := Nat.cast_sub (R := ℝ) hgt
        push_cast at this; exact this
      push_cast at hcast
      rw [hsub] at hcast
      have hdiff : (Nat.primeCounting nb : ℝ) - ((liLo k : ℕ) : ℝ) / (S : ℝ)
          ≤ 0.255 * (((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
        have heq1 : ((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) / (S : ℝ)
            = (((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) * 1000 * (k : ℝ)) /
              (1000 * (S : ℝ) * (k : ℝ)) := by field_simp
        have heq2 : (0.255 : ℝ) * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10))
            = (2550 * (expLo k : ℝ)) / (1000 * (S : ℝ) * (k : ℝ)) := by field_simp; ring
        have h1 : ((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) / (S : ℝ)
            ≤ 0.255 * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
          rw [heq1, heq2]
          exact div_le_div_of_nonneg_right hcast (by positivity)
        have heq0 : ((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) / (S : ℝ)
            = (Nat.primeCounting nb : ℝ) - (liLo k : ℝ) / (S : ℝ) := by field_simp
        linarith
      linarith

theorem epi_le_small_range {x : ℝ} (hxlo : Real.exp 6 ≤ x) (hxhi : x ≤ Real.exp 8.5) :
    Eπ x ≤ 0.255 := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 6) hxlo
  have h6 : (6 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hxlo
  have h85 : Real.log x ≤ 8.5 := by
    rw [← Real.log_exp 8.5]; exact Real.log_le_log hxpos hxhi
  set k := min 84 ⌊10 * Real.log x⌋₊
  have hk60 : 60 ≤ k := by
    refine le_min (by omega) ?_
    exact Nat.le_floor (by norm_num; linarith)
  have hk85 : k < 85 := by omega
  have hlo_k : Real.exp ((k : ℝ) / 10) ≤ x := by
    have hk_le : (k : ℝ) ≤ 10 * Real.log x := by
      have h1 : (k : ℝ) ≤ (⌊10 * Real.log x⌋₊ : ℝ) := by exact_mod_cast min_le_right 84 _
      exact h1.trans (Nat.floor_le (by linarith))
    rw [← Real.exp_log hxpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhi_k : x ≤ Real.exp (((k + 1 : ℕ) : ℝ) / 10) := by
    rw [← Real.exp_log hxpos]
    refine Real.exp_le_exp.mpr ?_
    by_cases h84 : ⌊10 * Real.log x⌋₊ < 84
    · have hk_eq : k = ⌊10 * Real.log x⌋₊ := min_eq_right (by omega)
      rw [hk_eq]
      have hlt : 10 * Real.log x < (⌊10 * Real.log x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith
    · have hk_eq : k = 84 := min_eq_left (by omega)
      rw [hk_eq]
      norm_num
      linarith
  exact cell_epi_le hk60 hk85 hlo_k hhi_k

/-! ### Sharper point bounds `Eπ (e⁷) ≤ 0.061` and `Eπ (e^{8.5}) ≤ 0.040` -/

private lemma epi_at_grid_point {k m : ℕ} (hk : 7 ≤ k) (hhi_le : expHi k / S ≤ 5040)
    (hlo_le : expLo k / S ≤ expHi k / S)
    (hpt1 : S * advancePi 0 0 (expHi k / S) ≤ liLo k ∨
      (S * advancePi 0 0 (expHi k / S) - liLo k) * 1000 * k ≤ m * 10 * expLo k)
    (hpt2 : liHi k ≤ S * advancePi 0 0 (expLo k / S) ∨
      (liHi k - S * advancePi 0 0 (expLo k / S)) * 1000 * k ≤ m * 10 * expLo k) :
    Eπ (Real.exp ((k : ℝ) / 10)) ≤ (m : ℝ) / 1000 := by
  have hS : (0 : ℝ) < (S : ℝ) := by unfold S; positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  set na := expLo k / S
  set nb := expHi k / S
  have hpa : advancePi 0 0 na = Nat.primeCounting na :=
    advancePi_eq (Nat.zero_le _) (by omega) (by decide)
  have hpb : advancePi 0 0 nb = Nat.primeCounting nb :=
    advancePi_eq (Nat.zero_le _) hhi_le (by decide)
  rw [hpb] at hpt1
  rw [hpa] at hpt2
  have hfl_ge : na ≤ ⌊Real.exp ((k : ℝ) / 10)⌋₊ :=
    Nat.le_floor ((nat_div_le_real_div (expLo k) S (by unfold S; positivity)).trans (expLo_sound k))
  have hfl_le : ⌊Real.exp ((k : ℝ) / 10)⌋₊ ≤ nb := by
    have hlt : Real.exp ((k : ℝ) / 10) < ((nb + 1 : ℕ) : ℝ) := by
      have hdiv : ((expHi k : ℕ) : ℝ) / (S : ℝ) < ((nb + 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ hS]
        have hlt_nat : expHi k < (nb + 1) * S := by
          have h1 := Nat.div_add_mod (expHi k) S
          have h2 := Nat.mod_lt (expHi k) (by unfold S; positivity : 0 < S)
          change expHi k < (expHi k / S + 1) * S
          nlinarith
        exact_mod_cast hlt_nat
      exact lt_of_le_of_lt (expHi_sound k) hdiv
    exact Nat.le_of_lt_succ ((Nat.floor_lt (Real.exp_pos _).le).mpr hlt)
  have hpi_lo : (Nat.primeCounting na : ℝ) ≤ primeCounting (Real.exp ((k : ℝ) / 10)) := by
    unfold primeCounting; exact_mod_cast Nat.monotone_primeCounting hfl_ge
  have hpi_hi : primeCounting (Real.exp ((k : ℝ) / 10)) ≤ (Nat.primeCounting nb : ℝ) := by
    unfold primeCounting; exact_mod_cast Nat.monotone_primeCounting hfl_le
  have hli_lo := liLo_sound k hk
  have hli_hi := liHi_sound k hk
  have hden_ge : ((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10)
      ≤ Real.exp ((k : ℝ) / 10) / Real.log (Real.exp ((k : ℝ) / 10)) := by
    rw [Real.log_exp]
    exact div_le_div_of_nonneg_right (expLo_sound k) (by positivity)
  have hden_pos : (0 : ℝ) < Real.exp ((k : ℝ) / 10) / Real.log (Real.exp ((k : ℝ) / 10)) := by
    rw [Real.log_exp]; positivity
  unfold Eπ
  rw [div_le_iff₀ hden_pos, abs_le]
  have hbound : ((m : ℝ) / 1000) * (((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10))
      ≤ ((m : ℝ) / 1000) * (Real.exp ((k : ℝ) / 10) / Real.log (Real.exp ((k : ℝ) / 10))) :=
    mul_le_mul_of_nonneg_left hden_ge (by positivity)
  constructor
  · by_cases hle : liHi k ≤ S * Nat.primeCounting na
    · have hle' : ((liHi k : ℕ) : ℝ) / (S : ℝ) ≤ (Nat.primeCounting na : ℝ) := by
        rw [div_le_iff₀ hS]
        have hcast : ((liHi k : ℕ) : ℝ) ≤ ((S * Nat.primeCounting na : ℕ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hcast; linarith
      have hnn : (0 : ℝ) ≤ ((m : ℝ) / 1000) *
          (Real.exp ((k : ℝ) / 10) / Real.log (Real.exp ((k : ℝ) / 10))) := by positivity
      linarith
    · have hgt : S * Nat.primeCounting na ≤ liHi k := by omega
      have hbd := hpt2.resolve_left hle
      have hcast : (((liHi k - S * Nat.primeCounting na) * 1000 * k : ℕ) : ℝ)
          ≤ ((m * 10 * expLo k : ℕ) : ℝ) := by exact_mod_cast hbd
      have hsub : ((liHi k - S * Nat.primeCounting na : ℕ) : ℝ)
          = (liHi k : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ) := by
        have := Nat.cast_sub (R := ℝ) hgt; push_cast at this; exact this
      push_cast at hcast; rw [hsub] at hcast
      have hdiff : ((liHi k : ℕ) : ℝ) / (S : ℝ) - (Nat.primeCounting na : ℝ)
          ≤ ((m : ℝ) / 1000) * (((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
        have heq1 : ((liHi k : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) / (S : ℝ)
            = (((liHi k : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) * 1000 * (k : ℝ)) /
              (1000 * (S : ℝ) * (k : ℝ)) := by field_simp
        have heq2 : ((m : ℝ) / 1000) * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10))
            = ((m : ℝ) * 10 * (expLo k : ℝ)) / (1000 * (S : ℝ) * (k : ℝ)) := by field_simp
        have h1 : ((liHi k : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) / (S : ℝ)
            ≤ ((m : ℝ) / 1000) * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
          rw [heq1, heq2]; exact div_le_div_of_nonneg_right hcast (by positivity)
        have heq0 : ((liHi k : ℝ) - (S : ℝ) * (Nat.primeCounting na : ℝ)) / (S : ℝ)
            = (liHi k : ℝ) / (S : ℝ) - (Nat.primeCounting na : ℝ) := by field_simp
        linarith
      linarith
  · by_cases hle : S * Nat.primeCounting nb ≤ liLo k
    · have hle' : (Nat.primeCounting nb : ℝ) ≤ ((liLo k : ℕ) : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ hS]
        have hcast : ((S * Nat.primeCounting nb : ℕ) : ℝ) ≤ ((liLo k : ℕ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hcast; linarith
      have hnn : (0 : ℝ) ≤ ((m : ℝ) / 1000) *
          (Real.exp ((k : ℝ) / 10) / Real.log (Real.exp ((k : ℝ) / 10))) := by positivity
      linarith
    · have hgt : liLo k ≤ S * Nat.primeCounting nb := by omega
      have hbd := hpt1.resolve_left hle
      have hcast : (((S * Nat.primeCounting nb - liLo k) * 1000 * k : ℕ) : ℝ)
          ≤ ((m * 10 * expLo k : ℕ) : ℝ) := by exact_mod_cast hbd
      have hsub : ((S * Nat.primeCounting nb - liLo k : ℕ) : ℝ)
          = (S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ) := by
        have := Nat.cast_sub (R := ℝ) hgt; push_cast at this; exact this
      push_cast at hcast; rw [hsub] at hcast
      have hdiff : (Nat.primeCounting nb : ℝ) - ((liLo k : ℕ) : ℝ) / (S : ℝ)
          ≤ ((m : ℝ) / 1000) * (((expLo k : ℕ) : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
        have heq1 : ((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) / (S : ℝ)
            = (((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) * 1000 * (k : ℝ)) /
              (1000 * (S : ℝ) * (k : ℝ)) := by field_simp
        have heq2 : ((m : ℝ) / 1000) * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10))
            = ((m : ℝ) * 10 * (expLo k : ℝ)) / (1000 * (S : ℝ) * (k : ℝ)) := by field_simp
        have h1 : ((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) / (S : ℝ)
            ≤ ((m : ℝ) / 1000) * ((expLo k : ℝ) / (S : ℝ) / ((k : ℝ) / 10)) := by
          rw [heq1, heq2]; exact div_le_div_of_nonneg_right hcast (by positivity)
        have heq0 : ((S : ℝ) * (Nat.primeCounting nb : ℝ) - (liLo k : ℝ)) / (S : ℝ)
            = (Nat.primeCounting nb : ℝ) - (liLo k : ℝ) / (S : ℝ) := by field_simp
        linarith
      linarith

theorem epi_exp_7_le : Eπ (Real.exp 7) ≤ 0.061 := by
  have h := epi_at_grid_point (k := 70) (m := 61) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have heq1 : (((70 : ℕ) : ℝ) / 10) = (7 : ℝ) := by norm_num
  have heq2 : (((61 : ℕ) : ℝ) / 1000) = (0.061 : ℝ) := by norm_num
  rwa [heq1, heq2] at h

theorem epi_exp_85_le : Eπ (Real.exp 8.5) ≤ 0.040 := by
  have h := epi_at_grid_point (k := 85) (m := 40) (by omega)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have heq1 : (((85 : ℕ) : ℝ) / 10) = (8.5 : ℝ) := by norm_num
  have heq2 : (((40 : ℕ) : ℝ) / 1000) = (0.040 : ℝ) := by norm_num
  rwa [heq1, heq2] at h

/-! ### Row-2 floor `0.255 ≤ admissibleBound 0.826 0.25 1 5.5666305 x` on `[e⁶, e^{8.5}]` -/

private lemma exp_neg_ge_of_le {a c : ℝ} (hle : Real.exp a ≤ c) :
    1 / c ≤ Real.exp (-a) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos a) hle

private lemma exp_1142_le : Real.exp (1.142 : ℝ) ≤ 3.135 := by
  have h1 : Real.exp (1 : ℝ) ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hbd := Real.exp_bound (x := (0.142 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  have h2 := (abs_sub_le_iff.mp hbd).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h2
  simp only [Nat.factorial] at h2
  norm_num at h2
  have hsplit : Real.exp (1.142 : ℝ) = Real.exp 1 * Real.exp 0.142 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith [Real.exp_pos (0.142 : ℝ), h1, h2]

private lemma exp_1236_le : Real.exp (1.236 : ℝ) ≤ 3.443 := by
  have h1 : Real.exp (1 : ℝ) ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hbd := Real.exp_bound (x := (0.236 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  have h2 := (abs_sub_le_iff.mp hbd).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h2
  simp only [Nat.factorial] at h2
  norm_num at h2
  have hsplit : Real.exp (1.236 : ℝ) = Real.exp 1 * Real.exp 0.236 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith [Real.exp_pos (0.236 : ℝ), h1, h2]

theorem admissibleBound_row2_ge_on_6_85 {x : ℝ} (hxlo : Real.exp 6 ≤ x) (hxhi : x ≤ Real.exp 8.5) :
    (0.255 : ℝ) ≤ admissibleBound 0.826 0.25 1 5.5666305 x := by
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 6) hxlo
  have h6 : (6 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos 6) hxlo
  have h85 : Real.log x ≤ 8.5 := by
    rw [← Real.log_exp 8.5]; exact Real.log_le_log hxpos hxhi
  have hw0 : (0 : ℝ) ≤ Real.log x / 5.5666305 := by positivity
  have hq : (Real.log x / 5.5666305) ^ ((1 : ℝ) / 2) = Real.sqrt (Real.log x / 5.5666305) :=
    (Real.sqrt_eq_rpow _).symm
  have hq4 : (Real.log x / 5.5666305) ^ (0.25 : ℝ)
      = Real.sqrt (Real.sqrt (Real.log x / 5.5666305)) := by
    rw [show (0.25 : ℝ) = (1 / 2) * (1 / 2) by norm_num, Real.rpow_mul hw0,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  unfold admissibleBound
  rw [hq, hq4]
  set u := Real.sqrt (Real.log x / 5.5666305)
  by_cases hmid : Real.log x ≤ 7.25
  · have hu_lo : (1.038 : ℝ) ≤ u := by
      have h := Real.sqrt_le_sqrt (show (1.038 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
        rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.038)] at h
    have hu_hi : u ≤ (1.142 : ℝ) := by
      have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ (1.142 : ℝ) ^ 2 by
        rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.142)] at h
    have hsu : (1.018 : ℝ) ≤ Real.sqrt u := by
      have h := Real.sqrt_le_sqrt (show (1.018 : ℝ) ^ 2 ≤ u by norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.018)] at h
    have hexp : 1 / (3.135 : ℝ) ≤ Real.exp (-1 * u) := by
      have h1 := exp_neg_ge_of_le exp_1142_le
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    nlinarith [hsu, hexp, Real.exp_pos (-1 * u)]
  · have h725 : (7.25 : ℝ) ≤ Real.log x := le_of_not_ge hmid
    have hu_lo : (1.141 : ℝ) ≤ u := by
      have h := Real.sqrt_le_sqrt (show (1.141 : ℝ) ^ 2 ≤ Real.log x / 5.5666305 by
        rw [le_div_iff₀ (by norm_num)]; norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.141)] at h
    have hu_hi : u ≤ (1.236 : ℝ) := by
      have h := Real.sqrt_le_sqrt (show Real.log x / 5.5666305 ≤ (1.236 : ℝ) ^ 2 by
        rw [div_le_iff₀ (by norm_num)]; norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.236)] at h
    have hsu : (1.068 : ℝ) ≤ Real.sqrt u := by
      have h := Real.sqrt_le_sqrt (show (1.068 : ℝ) ^ 2 ≤ u by norm_num; linarith)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.068)] at h
    have hexp : 1 / (3.443 : ℝ) ≤ Real.exp (-1 * u) := by
      have h1 := exp_neg_ge_of_le exp_1236_le
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    nlinarith [hsu, hexp, Real.exp_pos (-1 * u)]

theorem corollary_23_small_range {x : ℝ} (hxlo : Real.exp 6 ≤ x) (hxhi : x ≤ Real.exp 8.5) :
    Eπ x ≤ admissibleBound 0.826 0.25 1 5.5666305 x :=
  (epi_le_small_range hxlo hxhi).trans (admissibleBound_row2_ge_on_6_85 hxlo hxhi)

end FKS2Cor23MidSol
