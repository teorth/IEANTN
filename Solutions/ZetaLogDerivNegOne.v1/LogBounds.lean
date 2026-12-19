/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Kernel-checked rational bounds for `log`, `log (2 * π)`, `γ`, and partial sums

Provides self-contained, kernel-checked rational brackets for:
- `Real.log ((1 + t) / (1 - t))` for `0 ≤ t < 1`
- `Real.log n` for `1 ≤ n ≤ 300`, `Real.log (599 / 2)`, `Real.log (2 * Real.pi)`
- `Real.eulerMascheroniConstant` (`γ`) via a 5th-order telescoping sequence at `N = 29`
- `∑ n ∈ Finset.Icc 1 299, Real.log n / (n : ℝ) ^ 2`
- `∑ n ∈ Finset.Icc 1 299, (Real.log n) ^ 2 / (n : ℝ) ^ 2`
-/

namespace ZetaLogDerivNegOneSol

open Real Filter Topology Set

/-! ### 1. Elementary `log ((1 + t) / (1 - t))` Taylor bounds -/

private lemma hasDerivAt_atanh2_poly (m : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ 2 * ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (2 * ∑ j ∈ Finset.range m, x ^ (2 * j)) x := by
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / (2 * j + 1 : ℝ))
      (∑ j ∈ Finset.range m, x ^ (2 * j)) x := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hdiv := (hasDerivAt_pow (2 * j + 1) x).div_const (2 * (j : ℝ) + 1)
    refine hdiv.congr_deriv ?_
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact mul_div_cancel_left₀ _ hne
  exact hsum.const_mul 2

private lemma geom_sum_even (m : ℕ) {x : ℝ} (hx : 1 - x ^ 2 ≠ 0) :
    1 / (1 - x ^ 2) - ∑ j ∈ Finset.range m, x ^ (2 * j) = x ^ (2 * m) / (1 - x ^ 2) := by
  have h1 : (∑ j ∈ Finset.range m, x ^ (2 * j)) * (1 - x ^ 2) = 1 - x ^ (2 * m) := by
    have hsq : ∀ j : ℕ, x ^ (2 * j) = (x ^ 2) ^ j := fun j ↦ by rw [pow_mul]
    simp_rw [hsq]
    exact geom_sum_mul_neg (x ^ 2) m
  field_simp [hx]
  linarith

private lemma hasDerivAt_log_one_add_div_one_sub {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
  have h1 : (0 : ℝ) < 1 + x := by linarith
  have h2 : (0 : ℝ) < 1 - x := by linarith
  have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := (hasDerivAt_id x).const_add 1
  have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
    have := (hasDerivAt_id x).const_sub 1
    simpa using this
  have hlog := (hd1.div hd2 h2.ne').log (div_pos h1 h2).ne'
  refine hlog.congr_deriv ?_
  simp only [Pi.div_apply]
  have hne1 : 1 - x ≠ 0 := h2.ne'
  have hne2 : 1 + x ≠ 0 := h1.ne'
  rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
  field_simp [hne1, hne2]
  ring

theorem atanh2_bounds (m : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * j + 1 : ℝ) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / (2 * j + 1 : ℝ) +
        2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) := by
  let P : ℝ → ℝ := fun u ↦ 2 * ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  let g : ℝ → ℝ := fun u ↦ Real.log ((1 + u) / (1 - u)) - P u
  have hg0 : g 0 = 0 := by simp [g, P]
  have hg_deriv : ∀ x ∈ Icc 0 t, HasDerivAt g (2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : -1 < x := by linarith [hx.1]
    have hx2 : x < 1 := by linarith [hx.2]
    have hne : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd := (hasDerivAt_log_one_add_div_one_sub hx1 hx2).sub (hasDerivAt_atanh2_poly m x)
    have hgs := geom_sum_even m hne
    have hval : 2 / (1 - x ^ 2) - 2 * ∑ j ∈ Finset.range m, x ^ (2 * j) =
        2 * x ^ (2 * m) / (1 - x ^ 2) := by
      calc 2 / (1 - x ^ 2) - 2 * ∑ j ∈ Finset.range m, x ^ (2 * j)
          = 2 * (1 / (1 - x ^ 2) - ∑ j ∈ Finset.range m, x ^ (2 * j)) := by ring
        _ = 2 * (x ^ (2 * m) / (1 - x ^ 2)) := by rw [hgs]
        _ = 2 * x ^ (2 * m) / (1 - x ^ 2) := by ring
    exact hval ▸ hd
  constructor
  · have hmono : MonotoneOn g (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hg_deriv x hxm).deriv]
        have hden : 0 < 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
        have hnum : 0 ≤ 2 * x ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg hxm.1 _)
        exact div_nonneg hnum hden.le
    have := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
    linarith [hg0]
  · let h : ℝ → ℝ := fun u ↦ 2 * u ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) - g u
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have htden : 0 < 1 - t ^ 2 := by nlinarith
    have hh_deriv : ∀ x ∈ Icc 0 t,
        HasDerivAt h (2 * x ^ (2 * m) / (1 - t ^ 2) - 2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
      intro x hx
      have hpow := (hasDerivAt_pow (2 * m + 1) x).const_mul 2
      have hdiv := hpow.div_const ((2 * (m : ℝ) + 1) * (1 - t ^ 2))
      have hval : 2 * (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m + 1 - 1)) /
          ((2 * (m : ℝ) + 1) * (1 - t ^ 2)) = 2 * x ^ (2 * m) / (1 - t ^ 2) := by
        have hne1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
        have hne2 : 1 - t ^ 2 ≠ 0 := htden.ne'
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hne1, hne2]
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * (1 - t ^ 2)))
          (2 * x ^ (2 * m) / (1 - t ^ 2)) x := hval ▸ hdiv
      exact h1.sub (hg_deriv x hx)
    have hmono : MonotoneOn h (Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx ↦ (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxm := interior_subset hx
        rw [(hh_deriv x hxm).deriv]
        have hle : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hxm.1, hxm.2]
        have hnum : 0 ≤ 2 * x ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg hxm.1 _)
        have := div_le_div_of_nonneg_left hnum htden hle
        linarith
    have := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
    linarith [hh0]

/-! ### 2. Pure-`Nat` scaled `log n` accumulator and `N = 300` sums -/

def SCALE : ℕ := 10 ^ 11

def logStepLo (k : ℕ) : ℕ :=
  if k = 1 then 69314718055
  else if k = 2 then 40546510810
  else
    let d := 2 * k + 1
    (2 * SCALE) / d + (2 * SCALE) / (3 * d ^ 3) + (2 * SCALE) / (5 * d ^ 5) +
    (2 * SCALE) / (7 * d ^ 7) + (2 * SCALE) / (9 * d ^ 9)

def logStepHi (k : ℕ) : ℕ :=
  if k = 1 then 69314718057
  else if k = 2 then 40546510812
  else
    let d := 2 * k + 1
    (2 * SCALE) / d + (2 * SCALE) / (3 * d ^ 3) + (2 * SCALE) / (5 * d ^ 5) +
    (2 * SCALE) / (7 * d ^ 7) + (2 * SCALE) / (9 * d ^ 9) +
    (2 * SCALE) / (11 * (d ^ 2 - 1) * d ^ 9) + 6

def logLo : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 1 => logLo n + logStepLo n

def logHi : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 1 => logHi n + logStepHi n

private lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  Nat.cast_div_le

private lemma real_div_le_nat_div_add_one (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb']
  have h1 : a < b * (a / b + 1) := by
    have := Nat.lt_div_mul_add (a := a) hb
    linarith [mul_comm (a / b) b]
  have h2 : (a : ℝ) < ((b * (a / b + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h1
  push_cast at h2
  linarith

private lemma log_two_bounds :
    (69314718055 : ℝ) / SCALE ≤ Real.log 2 ∧ Real.log 2 ≤ (69314718057 : ℝ) / SCALE := by
  have h := atanh2_bounds 11 (t := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have heq : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [heq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one] at h
  norm_num [SCALE] at h ⊢
  constructor <;> linarith

private lemma log_three_div_two_bounds :
    (40546510810 : ℝ) / SCALE ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ (40546510812 : ℝ) / SCALE := by
  have h := atanh2_bounds 7 (t := (1 : ℝ) / 5) (by norm_num) (by norm_num)
  have heq : (1 + (1 : ℝ) / 5) / (1 - (1 : ℝ) / 5) = 3 / 2 := by norm_num
  rw [heq] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one] at h
  norm_num [SCALE] at h ⊢
  constructor <;> linarith

private lemma logStep_bounds {k : ℕ} (hk : 1 ≤ k) :
    (logStepLo k : ℝ) / SCALE ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ∧
    Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (logStepHi k : ℝ) / SCALE := by
  by_cases h1 : k = 1
  · subst h1
    simpa [logStepLo, logStepHi] using log_two_bounds
  · by_cases h2 : k = 2
    · subst h2
      simpa [logStepLo, logStepHi] using log_three_div_two_bounds
    · have hk3 : 3 ≤ k := by omega
      let d : ℕ := 2 * k + 1
      have hd_pos : 0 < d := by omega
      have hd_gt1 : 1 < d := by omega
      have hd_r : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt1
      have ht0 : 0 ≤ (1 : ℝ) / (d : ℝ) := by positivity
      have ht1 : (1 : ℝ) / (d : ℝ) < 1 := (div_lt_one (by positivity)).mpr hd_r
      have h := atanh2_bounds 5 (t := (1 : ℝ) / (d : ℝ)) ht0 ht1
      have heq : (1 + (1 : ℝ) / (d : ℝ)) / (1 - (1 : ℝ) / (d : ℝ)) =
          ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
        have hdn : (d : ℝ) ≠ 0 := by positivity
        have hkn : (k : ℝ) ≠ 0 := by positivity
        have hdval : (d : ℝ) = 2 * (k : ℝ) + 1 := by simp [d]
        have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
        push_cast
        rw [show (1 + 1 / (d : ℝ)) / (1 - 1 / (d : ℝ)) = ((d : ℝ) + 1) / ((d : ℝ) - 1) by
          field_simp [hdn]]
        rw [hdval]
        field_simp [hkn, show (2 * (k : ℝ) + 1 - 1) ≠ 0 by linarith]
        ring
      rw [heq] at h
      have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
      have hlo_eq : (logStepLo k : ℝ) =
          (((2 * SCALE) / d : ℕ) : ℝ) + (((2 * SCALE) / (3 * d ^ 3) : ℕ) : ℝ) +
          (((2 * SCALE) / (5 * d ^ 5) : ℕ) : ℝ) + (((2 * SCALE) / (7 * d ^ 7) : ℕ) : ℝ) +
          (((2 * SCALE) / (9 * d ^ 9) : ℕ) : ℝ) := by
        simp only [logStepLo, h1, h2, ↓reduceIte, d]
        push_cast
        ring
      have hhi_eq : (logStepHi k : ℝ) =
          (((2 * SCALE) / d : ℕ) : ℝ) + (((2 * SCALE) / (3 * d ^ 3) : ℕ) : ℝ) +
          (((2 * SCALE) / (5 * d ^ 5) : ℕ) : ℝ) + (((2 * SCALE) / (7 * d ^ 7) : ℕ) : ℝ) +
          (((2 * SCALE) / (9 * d ^ 9) : ℕ) : ℝ) +
          (((2 * SCALE) / (11 * (d ^ 2 - 1) * d ^ 9) : ℕ) : ℝ) + 6 := by
        simp only [logStepHi, h1, h2, ↓reduceIte, d]
        push_cast
        ring
      have hsum5 : 2 * ∑ j ∈ Finset.range 5, ((1 : ℝ) / (d : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
          (2 : ℝ) / d + 2 / (3 * (d : ℝ) ^ 3) + 2 / (5 * (d : ℝ) ^ 5) +
          2 / (7 * (d : ℝ) ^ 7) + 2 / (9 * (d : ℝ) ^ 9) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
          Nat.cast_ofNat]
        ring
      have hrem5 : 2 * ((1 : ℝ) / (d : ℝ)) ^ (2 * 5 + 1) /
          ((2 * (5 : ℝ) + 1) * (1 - ((1 : ℝ) / (d : ℝ)) ^ 2)) =
          2 / (11 * ((d : ℝ) ^ 2 - 1) * (d : ℝ) ^ 9) := by
        have hdn : (d : ℝ) ≠ 0 := by positivity
        have hd2 : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        have hpow11 : ((1 : ℝ) / (d : ℝ)) ^ (2 * 5 + 1) = 1 / ((d : ℝ) ^ 2 * (d : ℝ) ^ 9) := by
          rw [div_pow, one_pow]; congr 1; ring
        have hpow2 : 1 - ((1 : ℝ) / (d : ℝ)) ^ 2 = ((d : ℝ) ^ 2 - 1) / (d : ℝ) ^ 2 := by
          rw [div_pow, one_pow]; field_simp [hdn]
        rw [hpow11, hpow2]
        field_simp [hdn, hd2]
        ring
      simp only [Nat.cast_ofNat] at h
      rw [hsum5, hrem5] at h
      constructor
      · rw [div_le_iff₀ hSpos, hlo_eq]
        have h1' : (2 / (d : ℝ) + 2 / (3 * (d : ℝ) ^ 3) + 2 / (5 * (d : ℝ) ^ 5) +
            2 / (7 * (d : ℝ) ^ 7) + 2 / (9 * (d : ℝ) ^ 9)) * (SCALE : ℝ) ≤
            Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (SCALE : ℝ) :=
          mul_le_mul_of_nonneg_right h.1 hSpos.le
        have hdist : (2 / (d : ℝ) + 2 / (3 * (d : ℝ) ^ 3) + 2 / (5 * (d : ℝ) ^ 5) +
            2 / (7 * (d : ℝ) ^ 7) + 2 / (9 * (d : ℝ) ^ 9)) * (SCALE : ℝ) =
            ((2 * SCALE : ℕ) : ℝ) / (d : ℝ) + ((2 * SCALE : ℕ) : ℝ) / ((3 * d ^ 3 : ℕ) : ℝ) +
            ((2 * SCALE : ℕ) : ℝ) / ((5 * d ^ 5 : ℕ) : ℝ) + ((2 * SCALE : ℕ) : ℝ) / ((7 * d ^ 7 : ℕ) : ℝ) +
            ((2 * SCALE : ℕ) : ℝ) / ((9 * d ^ 9 : ℕ) : ℝ) := by push_cast; ring
        have t1 := nat_div_le_real_div (2 * SCALE) d
        have t2 := nat_div_le_real_div (2 * SCALE) (3 * d ^ 3)
        have t3 := nat_div_le_real_div (2 * SCALE) (5 * d ^ 5)
        have t4 := nat_div_le_real_div (2 * SCALE) (7 * d ^ 7)
        have t5 := nat_div_le_real_div (2 * SCALE) (9 * d ^ 9)
        linarith
      · rw [le_div_iff₀ hSpos, hhi_eq]
        have hd2pos : 0 < d ^ 2 - 1 := by
          have : 4 ≤ d ^ 2 := by nlinarith
          omega
        have hd2cast : ((d ^ 2 - 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 - 1 := by
          rw [Nat.cast_sub (by nlinarith : 1 ≤ d ^ 2)]; push_cast; ring
        have h2' : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (SCALE : ℝ) ≤
            (2 / (d : ℝ) + 2 / (3 * (d : ℝ) ^ 3) + 2 / (5 * (d : ℝ) ^ 5) +
            2 / (7 * (d : ℝ) ^ 7) + 2 / (9 * (d : ℝ) ^ 9) +
            2 / (11 * ((d : ℝ) ^ 2 - 1) * (d : ℝ) ^ 9)) * (SCALE : ℝ) :=
          mul_le_mul_of_nonneg_right h.2 hSpos.le
        have hdist : (2 / (d : ℝ) + 2 / (3 * (d : ℝ) ^ 3) + 2 / (5 * (d : ℝ) ^ 5) +
            2 / (7 * (d : ℝ) ^ 7) + 2 / (9 * (d : ℝ) ^ 9) +
            2 / (11 * ((d : ℝ) ^ 2 - 1) * (d : ℝ) ^ 9)) * (SCALE : ℝ) =
            ((2 * SCALE : ℕ) : ℝ) / (d : ℝ) + ((2 * SCALE : ℕ) : ℝ) / ((3 * d ^ 3 : ℕ) : ℝ) +
            ((2 * SCALE : ℕ) : ℝ) / ((5 * d ^ 5 : ℕ) : ℝ) + ((2 * SCALE : ℕ) : ℝ) / ((7 * d ^ 7 : ℕ) : ℝ) +
            ((2 * SCALE : ℕ) : ℝ) / ((9 * d ^ 9 : ℕ) : ℝ) +
            ((2 * SCALE : ℕ) : ℝ) / ((11 * (d ^ 2 - 1) * d ^ 9 : ℕ) : ℝ) := by
          push_cast [hd2cast]; ring
        have t1 := real_div_le_nat_div_add_one (2 * SCALE) hd_pos
        have t2 := real_div_le_nat_div_add_one (2 * SCALE) (by positivity : 0 < 3 * d ^ 3)
        have t3 := real_div_le_nat_div_add_one (2 * SCALE) (by positivity : 0 < 5 * d ^ 5)
        have t4 := real_div_le_nat_div_add_one (2 * SCALE) (by positivity : 0 < 7 * d ^ 7)
        have t5 := real_div_le_nat_div_add_one (2 * SCALE) (by positivity : 0 < 9 * d ^ 9)
        have t6 := real_div_le_nat_div_add_one (2 * SCALE) (by positivity : 0 < 11 * (d ^ 2 - 1) * d ^ 9)
        linarith

theorem log_nat_bounds {n : ℕ} (hn : 1 ≤ n) :
    (logLo n : ℝ) / SCALE ≤ Real.log (n : ℝ) ∧ Real.log (n : ℝ) ≤ (logHi n : ℝ) / SCALE := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [logLo, logHi]
    | succ m =>
      have hk : 1 ≤ m + 1 := by omega
      obtain ⟨ihlo, ihhi⟩ := ih hk
      obtain ⟨slo, shi⟩ := logStep_bounds hk
      have hdiv : Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_div (by positivity) (by positivity)
      rw [hdiv] at slo shi
      have hlo : (logLo (m + 1 + 1) : ℝ) / SCALE =
          (logLo (m + 1) : ℝ) / SCALE + (logStepLo (m + 1) : ℝ) / SCALE := by
        simp only [logLo]; push_cast; ring
      have hhi : (logHi (m + 1 + 1) : ℝ) / SCALE =
          (logHi (m + 1) : ℝ) / SCALE + (logStepHi (m + 1) : ℝ) / SCALE := by
        simp only [logHi]; push_cast; ring
      constructor <;> linarith

/-! ### 3. O(N) tail-recursive partial sums for `∑ log n / n^2` and `∑ (log n)^2 / n^2` -/

def sumLoop (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match n with
  | 0 => (0, 0, 0, 0, 0, 0)
  | 1 => (0, 0, 0, 1, 0, 1)
  | k + 1 =>
    let (llo, lhi, s1lo, s1hi, s2lo, s2hi) := sumLoop k
    let llo' := llo + logStepLo k
    let lhi' := lhi + logStepHi k
    let m := k + 1
    let m2 := m * m
    (llo', lhi',
      s1lo + llo' / m2,
      s1hi + lhi' / m2 + 1,
      s2lo + (llo' * llo') / (SCALE * m2),
      s2hi + (lhi' * lhi') / (SCALE * m2) + 1)

private lemma sumLoop_spec (n : ℕ) (hn : 1 ≤ n) :
    (sumLoop n).1 = logLo n ∧
    (sumLoop n).2.1 = logHi n ∧
    ((sumLoop n).2.2.1 : ℝ) / SCALE ≤ ∑ k ∈ Finset.Icc (1 : ℕ) n, Real.log (k : ℝ) / (k : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) n, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ ((sumLoop n).2.2.2.1 : ℝ) / SCALE ∧
    ((sumLoop n).2.2.2.2.1 : ℝ) / SCALE ≤ ∑ k ∈ Finset.Icc (1 : ℕ) n, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2 ≤ ((sumLoop n).2.2.2.2.2 : ℝ) / SCALE := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton,
        Nat.cast_one, Real.log_one, zero_div, zero_pow (by norm_num : 2 ≠ 0)]
      exact ⟨rfl, rfl, by simp [sumLoop], by simp [sumLoop],
        by simp [sumLoop], by simp [sumLoop]⟩
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih hm
      have hIcc : Finset.Icc (1 : ℕ) (m + 2) = insert (m + 2) (Finset.Icc (1 : ℕ) (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 2 ∉ Finset.Icc (1 : ℕ) (m + 1) := by simp
      have hlog := log_nat_bounds (n := m + 2) (by omega)
      have hSpos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
      have hm2pos : 0 < (m + 2) * (m + 2) := by positivity
      have hSm2pos : 0 < SCALE * ((m + 2) * (m + 2)) := by
        have : 0 < SCALE := by norm_num [SCALE]
        positivity
      have hstep : sumLoop (m + 2) =
          (logLo (m + 2), logHi (m + 2),
            (sumLoop (m + 1)).2.2.1 + logLo (m + 2) / ((m + 2) * (m + 2)),
            (sumLoop (m + 1)).2.2.2.1 + logHi (m + 2) / ((m + 2) * (m + 2)) + 1,
            (sumLoop (m + 1)).2.2.2.2.1 + (logLo (m + 2) * logLo (m + 2)) / (SCALE * ((m + 2) * (m + 2))),
            (sumLoop (m + 1)).2.2.2.2.2 + (logHi (m + 2) * logHi (m + 2)) / (SCALE * ((m + 2) * (m + 2))) + 1) := by
        simp only [sumLoop, h1, h2, logLo, logHi]
      rw [hstep, hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
      · have hterm : ((logLo (m + 2) / ((m + 2) * (m + 2)) : ℕ) : ℝ) / SCALE ≤
            Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 := by
          have hdiv := nat_div_le_real_div (logLo (m + 2)) ((m + 2) * (m + 2))
          have hsq : (((m + 2) * (m + 2) : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) ^ 2 := by push_cast; ring
          rw [hsq] at hdiv
          have hd2 : ((logLo (m + 2) / ((m + 2) * (m + 2)) : ℕ) : ℝ) / SCALE ≤
              ((logLo (m + 2) : ℝ) / SCALE) / ((m + 2 : ℕ) : ℝ) ^ 2 := by
            rw [div_div, mul_comm (SCALE : ℝ), ← div_div]
            exact div_le_div_of_nonneg_right hdiv hSpos.le
          exact hd2.trans (div_le_div_of_nonneg_right hlog.1 (by positivity))
        rw [Nat.cast_add, add_div]
        linarith
      · have hterm : Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
            (((logHi (m + 2) / ((m + 2) * (m + 2)) : ℕ) : ℝ) + 1) / SCALE := by
          have hdiv := real_div_le_nat_div_add_one (logHi (m + 2)) hm2pos
          have hsq : (((m + 2) * (m + 2) : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) ^ 2 := by push_cast; ring
          rw [hsq] at hdiv
          have hd1 : Real.log ((m + 2 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
              ((logHi (m + 2) : ℝ) / SCALE) / ((m + 2 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hlog.2 (by positivity)
          have hd2 : ((logHi (m + 2) : ℝ) / SCALE) / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
              (((logHi (m + 2) / ((m + 2) * (m + 2)) : ℕ) : ℝ) + 1) / SCALE := by
            rw [div_div, mul_comm (SCALE : ℝ), ← div_div]
            exact div_le_div_of_nonneg_right hdiv hSpos.le
          exact hd1.trans hd2
        have hsplit : (((sumLoop (m + 1)).2.2.2.1 + logHi (m + 2) / ((m + 2) * (m + 2)) + 1 : ℕ) : ℝ) / SCALE =
            ((sumLoop (m + 1)).2.2.2.1 : ℝ) / SCALE +
            (((logHi (m + 2) / ((m + 2) * (m + 2)) : ℕ) : ℝ) + 1) / SCALE := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [hsplit]
        linarith
      · have hterm : (((logLo (m + 2) * logLo (m + 2)) / (SCALE * ((m + 2) * (m + 2))) : ℕ) : ℝ) / SCALE ≤
            (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
          have hdiv := nat_div_le_real_div (logLo (m + 2) * logLo (m + 2)) (SCALE * ((m + 2) * (m + 2)))
          have hlo_sq : ((logLo (m + 2) : ℝ) / SCALE) ^ 2 ≤ (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlog.1 2
          have hd2 : (((logLo (m + 2) * logLo (m + 2)) / (SCALE * ((m + 2) * (m + 2))) : ℕ) : ℝ) / SCALE ≤
              ((logLo (m + 2) : ℝ) / SCALE) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
            have heq : ((logLo (m + 2) * logLo (m + 2) : ℕ) : ℝ) / ((SCALE * ((m + 2) * (m + 2)) : ℕ) : ℝ) / SCALE =
                ((logLo (m + 2) : ℝ) / SCALE) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
              push_cast
              have hne1 : (SCALE : ℝ) ≠ 0 := hSpos.ne'
              have hne2 : ((m : ℝ) + 2) ≠ 0 := by positivity
              field_simp [hne1, hne2]
            rw [← heq]
            exact div_le_div_of_nonneg_right hdiv hSpos.le
          exact hd2.trans (div_le_div_of_nonneg_right hlo_sq (by positivity))
        rw [Nat.cast_add, add_div]
        linarith
      · have hterm : (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
            ((((logHi (m + 2) * logHi (m + 2)) / (SCALE * ((m + 2) * (m + 2))) : ℕ) : ℝ) + 1) / SCALE := by
          have hdiv := real_div_le_nat_div_add_one (logHi (m + 2) * logHi (m + 2)) hSm2pos
          have hlog_nonneg : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast)
          have hhi_sq : (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 ≤ ((logHi (m + 2) : ℝ) / SCALE) ^ 2 :=
            pow_le_pow_left₀ hlog_nonneg hlog.2 2
          have hd1 : (Real.log ((m + 2 : ℕ) : ℝ)) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
              ((logHi (m + 2) : ℝ) / SCALE) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hhi_sq (by positivity)
          have hd2 : ((logHi (m + 2) : ℝ) / SCALE) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 ≤
              ((((logHi (m + 2) * logHi (m + 2)) / (SCALE * ((m + 2) * (m + 2))) : ℕ) : ℝ) + 1) / SCALE := by
            have heq : ((logHi (m + 2) * logHi (m + 2) : ℕ) : ℝ) / ((SCALE * ((m + 2) * (m + 2)) : ℕ) : ℝ) / SCALE =
                ((logHi (m + 2) : ℝ) / SCALE) ^ 2 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
              push_cast
              have hne1 : (SCALE : ℝ) ≠ 0 := hSpos.ne'
              have hne2 : ((m : ℝ) + 2) ≠ 0 := by positivity
              field_simp [hne1, hne2]
            rw [← heq]
            exact div_le_div_of_nonneg_right hdiv hSpos.le
          exact hd1.trans hd2
        have hsplit : (((sumLoop (m + 1)).2.2.2.2.2 +
            (logHi (m + 2) * logHi (m + 2)) / (SCALE * ((m + 2) * (m + 2))) + 1 : ℕ) : ℝ) / SCALE =
            ((sumLoop (m + 1)).2.2.2.2.2 : ℝ) / SCALE +
            ((((logHi (m + 2) * logHi (m + 2)) / (SCALE * ((m + 2) * (m + 2))) : ℕ) : ℝ) + 1) / SCALE := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [hsplit]
        linarith

private lemma sumLoop_299_eval :
    (sumLoop 299).2.2.1 = 91517059129 ∧
    (sumLoop 299).2.2.2.1 = 91517059454 ∧
    (sumLoop 299).2.2.2.2.1 = 183596366205 ∧
    (sumLoop 299).2.2.2.2.2 = 183596366686 := by
  decide +kernel

private lemma log_59_eval :
    (sumLoop 59).1 = 407753744284 ∧ (sumLoop 59).2.1 = 407753744633 := by
  decide +kernel

private lemma log_300_eval :
    (sumLoop 300).1 = 570378247094 ∧ (sumLoop 300).2.1 = 570378248889 := by
  decide +kernel

theorem partial_sum1_bounds :
    (91517059129 : ℝ) / 10 ^ 11 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 299, Real.log (k : ℝ) / (k : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) 299, Real.log (k : ℝ) / (k : ℝ) ^ 2 ≤ (91517059454 : ℝ) / 10 ^ 11 := by
  have h := sumLoop_spec 299 (by norm_num)
  have he := sumLoop_299_eval
  rw [he.1, he.2.1] at h
  have hS : (SCALE : ℝ) = 10 ^ 11 := by norm_num [SCALE]
  rw [hS] at h
  exact ⟨by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2.1⟩

theorem partial_sum2_bounds :
    (183596366205 : ℝ) / 10 ^ 11 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 299, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2 ∧
    ∑ k ∈ Finset.Icc (1 : ℕ) 299, (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ 2 ≤ (183596366686 : ℝ) / 10 ^ 11 := by
  have h := sumLoop_spec 299 (by norm_num)
  have he := sumLoop_299_eval
  rw [he.2.2.1, he.2.2.2] at h
  have hS : (SCALE : ℝ) = 10 ^ 11 := by norm_num [SCALE]
  rw [hS] at h
  exact ⟨by exact_mod_cast h.2.2.2.2.1, by exact_mod_cast h.2.2.2.2.2⟩

theorem log_59_bounds :
    (407753744284 : ℝ) / 10 ^ 11 ≤ Real.log 59 ∧ Real.log 59 ≤ (407753744633 : ℝ) / 10 ^ 11 := by
  have h := sumLoop_spec 59 (by norm_num)
  have hl := log_nat_bounds (n := 59) (by norm_num)
  have he := log_59_eval
  rw [← h.1, he.1] at hl
  rw [← h.2.1, he.2] at hl
  have hS : (SCALE : ℝ) = 10 ^ 11 := by norm_num [SCALE]
  rw [hS] at hl
  norm_num at hl ⊢
  exact hl

theorem log_300_bounds :
    (570378247094 : ℝ) / 10 ^ 11 ≤ Real.log 300 ∧ Real.log 300 ≤ (570378248889 : ℝ) / 10 ^ 11 := by
  have h := sumLoop_spec 300 (by norm_num)
  have hl := log_nat_bounds (n := 300) (by norm_num)
  have he := log_300_eval
  rw [← h.1, he.1] at hl
  rw [← h.2.1, he.2] at hl
  have hS : (SCALE : ℝ) = 10 ^ 11 := by norm_num [SCALE]
  rw [hS] at hl
  norm_num at hl ⊢
  exact hl

theorem log_299_half_upper :
    Real.log (599 / 2 : ℝ) ≤ (570211443500 : ℝ) / 10 ^ 11 := by
  have hstep := atanh2_bounds 2 (t := (1 : ℝ) / 1199) (by norm_num) (by norm_num)
  have heq : (1 + (1 : ℝ) / 1199) / (1 - (1 : ℝ) / 1199) = 600 / 599 := by norm_num
  rw [heq] at hstep
  have hrel : Real.log (599 / 2 : ℝ) = Real.log 300 - Real.log (600 / 599 : ℝ) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h300 := log_300_bounds.2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at hstep
  norm_num at hstep h300 ⊢
  linarith

/-! ### 4. Certified `log (2 * π)` and Euler-Mascheroni `γ` bounds -/

theorem log_two_pi_bounds :
    (18378770663 : ℝ) / 10 ^ 10 ≤ Real.log (2 * Real.pi) ∧
    Real.log (2 * Real.pi) ≤ (18378770665 : ℝ) / 10 ^ 10 := by
  have hpi_lo : (314159265358 : ℝ) / 10 ^ 11 < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (314159265359 : ℝ) / 10 ^ 11 := by linarith [Real.pi_lt_d20]
  have h6eq : Real.log (6 : ℝ) = 2 * Real.log 2 + Real.log (3 / 2) := by
    have : (6 : ℝ) = 2 * (2 * (3 / 2)) := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h6_lo : (179175946920 : ℝ) / 10 ^ 11 ≤ Real.log 6 := by
    have h2 := log_two_bounds.1
    have h32 := log_three_div_two_bounds.1
    norm_num [SCALE] at h2 h32 ⊢
    linarith
  have h6_hi : Real.log 6 ≤ (179175946926 : ℝ) / 10 ^ 11 := by
    have h2 := log_two_bounds.2
    have h32 := log_three_div_two_bounds.2
    norm_num [SCALE] at h2 h32 ⊢
    linarith
  have h2pi_eq : Real.log (2 * Real.pi) = Real.log 6 + Real.log (Real.pi / 3) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hl_lo : Real.log ((314159265358 : ℝ) / (3 * 10 ^ 11)) ≤ Real.log (Real.pi / 3) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hl_hi : Real.log (Real.pi / 3) ≤ Real.log ((314159265359 : ℝ) / (3 * 10 ^ 11)) :=
    Real.log_le_log (by positivity) (by linarith)
  have ha_lo := atanh2_bounds 4 (t := (14159265358 : ℝ) / 614159265358) (by norm_num) (by norm_num)
  have ha_hi := atanh2_bounds 4 (t := (14159265359 : ℝ) / 614159265359) (by norm_num) (by norm_num)
  have heq_lo : (1 + (14159265358 : ℝ) / 614159265358) / (1 - (14159265358 : ℝ) / 614159265358) =
      (314159265358 : ℝ) / (3 * 10 ^ 11) := by norm_num
  have heq_hi : (1 + (14159265359 : ℝ) / 614159265359) / (1 - (14159265359 : ℝ) / 614159265359) =
      (314159265359 : ℝ) / (3 * 10 ^ 11) := by norm_num
  rw [heq_lo] at ha_lo
  rw [heq_hi] at ha_hi
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at ha_lo ha_hi
  norm_num at ha_lo ha_hi ⊢
  constructor <;> linarith

private noncomputable def gammaSeq (k : ℕ) : ℝ :=
  (harmonic k : ℝ) - Real.log ((k : ℝ) + 1 / 2) - 1 / (24 * ((k : ℝ) + 1 / 2) ^ 2)

private lemma gammaSeq_step {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ gammaSeq (k + 1) - gammaSeq k ∧
    gammaSeq (k + 1) - gammaSeq k ≤
      1 / (64 * (k : ℝ) ^ 4) - 1 / (64 * ((k : ℝ) + 1) ^ 4) := by
  let u : ℝ := (k : ℝ) + 1
  have hu : 2 ≤ u := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let t : ℝ := 1 / (2 * u)
  have ht0 : 0 < t := by positivity
  have ht14 : t ≤ 1 / 4 := by
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht1 : t < 1 := by linarith
  have hune : u ≠ 0 := by linarith
  have hstep : gammaSeq (k + 1) - gammaSeq k =
      2 * t - Real.log ((1 + t) / (1 - t)) +
        (1 / (24 * (u - 1 / 2) ^ 2) - 1 / (24 * (u + 1 / 2) ^ 2)) := by
    have hhar : (harmonic (k + 1) : ℝ) - (harmonic k : ℝ) = 1 / u := by
      rw [harmonic_succ]
      push_cast [u]
      ring
    have hsq1 : (k : ℝ) + 1 / 2 = u - 1 / 2 := by dsimp [u]; ring
    have hsq2 : ((k + 1 : ℕ) : ℝ) + 1 / 2 = u + 1 / 2 := by dsimp [u]; push_cast; ring
    have hratio : (u + 1 / 2) / (u - 1 / 2) = (1 + t) / (1 - t) := by
      have h1 : u - 1 / 2 ≠ 0 := by linarith
      have h2 : 1 - t ≠ 0 := by linarith
      have h3 : 2 * u - 1 ≠ 0 := by linarith
      dsimp [t]
      field_simp [hune, h1, h2, h3]
    have hlog : Real.log (u + 1 / 2) - Real.log (u - 1 / 2) = Real.log ((1 + t) / (1 - t)) := by
      rw [← Real.log_div (by linarith) (by linarith), hratio]
    have h2t : 2 * t = 1 / u := by
      dsimp [t]; field_simp [hune]
    dsimp only [gammaSeq]
    rw [hsq1, hsq2]
    linarith
  have hcorr : 1 / (24 * (u - 1 / 2) ^ 2) - 1 / (24 * (u + 1 / 2) ^ 2) =
      2 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) := by
    have h1 : u - 1 / 2 ≠ 0 := by linarith
    have h2 : u + 1 / 2 ≠ 0 := by linarith
    have h4 : 4 * u ^ 2 - 1 ≠ 0 := by nlinarith
    have hsub_t2 : 1 - t ^ 2 = (4 * u ^ 2 - 1) / (4 * u ^ 2) := by
      dsimp [t]; field_simp [hune]; ring
    have hprod : (u - 1 / 2) ^ 2 * (u + 1 / 2) ^ 2 = (4 * u ^ 2 - 1) ^ 2 / 16 := by ring
    have hlhs : 1 / (24 * (u - 1 / 2) ^ 2) - 1 / (24 * (u + 1 / 2) ^ 2) =
        (4 / 3) * u / (4 * u ^ 2 - 1) ^ 2 := by
      have hne : (u - 1 / 2) ^ 2 * (u + 1 / 2) ^ 2 ≠ 0 := by positivity
      have h2u1 : u * 2 - 1 ≠ 0 := by linarith
      calc 1 / (24 * (u - 1 / 2) ^ 2) - 1 / (24 * (u + 1 / 2) ^ 2)
          = ((u + 1 / 2) ^ 2 - (u - 1 / 2) ^ 2) / (24 * ((u - 1 / 2) ^ 2 * (u + 1 / 2) ^ 2)) := by
            field_simp [h1, h2, h2u1]
        _ = (2 * u) / (24 * ((4 * u ^ 2 - 1) ^ 2 / 16)) := by rw [hprod]; ring
        _ = (4 / 3) * u / (4 * u ^ 2 - 1) ^ 2 := by field_simp [h4]; ring
    have hrhs : 2 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) = (4 / 3) * u / (4 * u ^ 2 - 1) ^ 2 := by
      rw [hsub_t2]
      dsimp [t]
      field_simp [hune, h4]
      ring
    rw [hlhs, hrhs]
  have ha := atanh2_bounds 2 ht0.le ht1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at ha
  have hden : 0 < 1 - t ^ 2 := by nlinarith
  rw [hstep, hcorr]
  constructor
  · have hdiff : 2 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) -
        (2 * t ^ 3 / 3 + 2 * t ^ 5 / (5 * (1 - t ^ 2))) =
        2 * t ^ 5 * (7 - 2 * t ^ 2) / (15 * (1 - t ^ 2) ^ 2) := by
      field_simp [hden.ne']
      ring
    have hpos : 0 ≤ 2 * t ^ 5 * (7 - 2 * t ^ 2) / (15 * (1 - t ^ 2) ^ 2) := by
      have : 0 ≤ 7 - 2 * t ^ 2 := by nlinarith
      positivity
    linarith [ha.2]
  · have hdiff : 2 * t ^ 3 / (3 * (1 - t ^ 2) ^ 2) - 2 * t ^ 3 / 3 =
        2 * t ^ 5 * (2 - t ^ 2) / (3 * (1 - t ^ 2) ^ 2) := by
      field_simp [hden.ne']
      ring
    have hub1 : 2 * t ^ 5 * (2 - t ^ 2) / (3 * (1 - t ^ 2) ^ 2) ≤ 2 * t ^ 5 := by
      rw [div_le_iff₀ (by positivity)]
      have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
      have hcoef : 2 * (2 - t ^ 2) ≤ 2 * (3 * (1 - t ^ 2) ^ 2) := by nlinarith
      have ht5 : 0 ≤ t ^ 5 := by positivity
      nlinarith
    have hub2 : 2 * t ^ 5 ≤ 1 / (64 * (k : ℝ) ^ 4) - 1 / (64 * ((k : ℝ) + 1) ^ 4) := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      have h2t5 : 2 * t ^ 5 = 1 / (16 * u ^ 5) := by
        dsimp [t]; field_simp [hune]; ring
      rw [h2t5, show (k : ℝ) + 1 = u by rfl]
      have hsub : 1 / (64 * (k : ℝ) ^ 4) - 1 / (64 * u ^ 4) - 1 / (16 * u ^ 5) =
          (u ^ 5 - (u + 4) * (k : ℝ) ^ 4) / (64 * (k : ℝ) ^ 4 * u ^ 5) := by
        field_simp [hkne, hune]
        ring
      have hnum : 0 ≤ u ^ 5 - (u + 4) * (k : ℝ) ^ 4 := by
        have hku : (k : ℝ) = u - 1 := by dsimp [u]; ring
        rw [hku]
        have heq : u ^ 5 - (u + 4) * (u - 1) ^ 4 =
            10 * u ^ 3 - 20 * u ^ 2 + 15 * u - 4 := by ring
        rw [heq]
        have h1 : 0 ≤ (u - 2) * (10 * u ^ 2 + 15) := by nlinarith
        nlinarith
      have hpos : 0 ≤ (u ^ 5 - (u + 4) * (k : ℝ) ^ 4) / (64 * (k : ℝ) ^ 4 * u ^ 5) :=
        div_nonneg hnum (by positivity)
      linarith
    linarith [ha.1]

private lemma tendsto_gammaSeq : Tendsto gammaSeq atTop (nhds Real.eulerMascheroniConstant) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have hlog_diff : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1 / 2) - Real.log (k : ℝ)) atTop (nhds 0) := by
    have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) / (k : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 + (1 / 2 : ℝ) * ((k : ℝ)⁻¹)) atTop (nhds (1 + (1 / 2) * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      rw [mul_zero, add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkn : (k : ℝ) ≠ 0 := by positivity
      field_simp [hkn]
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hl := hcont.tendsto.comp hratio
    rw [Real.log_one] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith
    exact Real.log_div hk1 hkpos.ne'
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (24 * ((k : ℝ) + 1 / 2) ^ 2)) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    change 1 / (24 * ((k : ℝ) + 1 / 2) ^ 2) ≤ ((k : ℝ))⁻¹
    rw [one_div, inv_le_inv₀ (by positivity) (by linarith)]
    nlinarith
  have hcomb : Tendsto (fun k : ℕ ↦ ((harmonic k : ℝ) - Real.log (k : ℝ)) -
      (Real.log ((k : ℝ) + 1 / 2) - Real.log (k : ℝ)) - 1 / (24 * ((k : ℝ) + 1 / 2) ^ 2))
      atTop (nhds (Real.eulerMascheroniConstant - 0 - 0)) :=
    (h1.sub hlog_diff).sub hinv
  simp only [sub_zero] at hcomb
  refine hcomb.congr fun k ↦ ?_
  dsimp [gammaSeq]
  ring

theorem eulerMascheroni_bounds :
    (57721564 : ℝ) / 10 ^ 8 ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ (57721570 : ℝ) / 10 ^ 8 := by
  have hlo_all : ∀ d : ℕ, gammaSeq 29 ≤ gammaSeq (29 + d) := by
    intro d
    induction d with
    | zero => simp
    | succ r ihr =>
      have hs := gammaSeq_step (k := 29 + r) (by omega)
      rw [← add_assoc]
      linarith [ihr, hs.1]
  have hhi_all : ∀ d : ℕ,
      gammaSeq (29 + d) + 1 / (64 * ((29 + d : ℕ) : ℝ) ^ 4) ≤
        gammaSeq 29 + 1 / (64 * (29 : ℝ) ^ 4) := by
    intro d
    induction d with
    | zero => simp
    | succ r ihr =>
      have hs := gammaSeq_step (k := 29 + r) (by omega)
      have hcast : ((29 + r + 1 : ℕ) : ℝ) = ((29 + r : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [← add_assoc, hcast]
      linarith [ihr, hs.2]
  have hg_lo : gammaSeq 29 ≤ Real.eulerMascheroniConstant := by
    refine ge_of_tendsto tendsto_gammaSeq ?_
    filter_upwards [eventually_ge_atTop 29] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hlo_all d
  have hg_hi : Real.eulerMascheroniConstant ≤ gammaSeq 29 + 1 / (64 * (29 : ℝ) ^ 4) := by
    refine le_of_tendsto tendsto_gammaSeq ?_
    filter_upwards [eventually_ge_atTop 29] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpos : (0 : ℝ) ≤ 1 / (64 * ((29 + d : ℕ) : ℝ) ^ 4) := by positivity
    linarith [hhi_all d]
  have hH29 : (harmonic 29 : ℝ) = 9227046511387 / 2329089562800 := by
    norm_num [harmonic, Finset.sum_Icc_succ_top, Finset.sum_range_succ]
  have hlog295 : Real.log ((29 : ℝ) + 1 / 2) = Real.log 59 - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have h59 := log_59_bounds
  have h2 := log_two_bounds
  norm_num [SCALE] at h2
  dsimp [gammaSeq] at hg_lo hg_hi
  rw [hH29, hlog295] at hg_lo hg_hi
  constructor <;> linarith

end ZetaLogDerivNegOneSol
