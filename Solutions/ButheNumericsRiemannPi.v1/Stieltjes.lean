/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import LogIntegral

/-!
# Stieltjes partial summation for `riemannPrimeCounting` and `Chebyshev.psi`

Establishes:
* `riemannPrimeCounting_eq_sum_ppWeight`:
  `π*(x) = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ(n) / log(n)` for `0 ≤ x`;
* `riemannPrimeCounting_eq_psi_div_log_add_integral`:
  `π*(x) = ψ(x) / log(x) + ∫ t in 2..x, ψ(t) / (t * log(t)²)` for `2 ≤ x`;
* `li_sub_riemannPrimeCounting_eq`:
  `li(x) − π*(x) = (li(a) − π*(a) − (a − ψ(a)) / log(a)) + (x − ψ(x)) / log(x) + ∫ t in a..x, (t − ψ(t)) / (t * log(t)²)`
  for `2 ≤ a ≤ x`.
-/

open Real MeasureTheory Set Finset
open scoped ArithmeticFunction.vonMangoldt

namespace ButheNumericsRiemannPi.v1.Dev

/-- Prime-power weight `Λ(n) / log(n)` (`= 1/k` at `n = p^k`, `0` otherwise). -/
noncomputable def ppWeight (n : ℕ) : ℝ :=
  (log (n : ℝ))⁻¹ * Λ n

theorem ppWeight_zero : ppWeight 0 = 0 := by simp [ppWeight]
theorem ppWeight_one : ppWeight 1 = 0 := by simp [ppWeight]

theorem ppWeight_pow_prime {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ppWeight (p ^ k) = (1 : ℝ) / (k : ℝ) := by
  simp only [ppWeight, ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  have hlog : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hp.one_lt)).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp

theorem ppWeight_eq_zero_of_not_isPrimePow {n : ℕ} (hn : ¬ IsPrimePow n) :
    ppWeight n = 0 := by
  simp [ppWeight, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

theorem riemannPrimeCounting_eq_sum_ppWeight {x : ℝ} (hx : 0 ≤ x) :
    IEANTN.riemannPrimeCounting x = ∑ n ∈ Ioc 0 ⌊x⌋₊, ppWeight n := by
  set N := ⌊log x / log 2⌋₊
  have hsupp : ∀ k : ℕ, N ≤ k →
      IEANTN.primeCounting (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ) = 0 := by
    intro k hk
    have hlt2 : x ^ (1 / (k + 1 : ℝ)) < 2 := by
      rcases le_or_gt x 1 with hx1 | hx1
      · calc x ^ (1 / (k + 1 : ℝ)) ≤ 1 ^ (1 / (k + 1 : ℝ)) :=
              rpow_le_rpow hx hx1 (by positivity)
          _ = 1 := one_rpow _
          _ < 2 := one_lt_two
      · have hlog2 : 0 < log 2 := log_pos one_lt_two
        have hlt_k1 : log x / log 2 < (k + 1 : ℝ) := by
          have : (N : ℝ) ≤ k := by exact_mod_cast hk
          have hfl : log x / log 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith
        have hdiv : log x / (k + 1 : ℝ) < log 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ hlog2).mp hlt_k1
          linarith
        have hxpos : 0 < x := by linarith
        rw [← Real.exp_log (rpow_pos_of_pos hxpos _), ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_lt_exp.mpr
        rw [Real.log_rpow hxpos]
        linarith [show 1 / (k + 1 : ℝ) * log x = log x / (k + 1 : ℝ) by ring]
    set m := ⌊x ^ (1 / (k + 1 : ℝ))⌋₊
    have hfl0 : m < 2 := (Nat.floor_lt (rpow_nonneg hx _)).mpr hlt2
    have hpc : Nat.primeCounting m = 0 := by
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with h | h <;> rw [h] <;> norm_num
    change (Nat.primeCounting m : ℝ) / (k + 1 : ℝ) = 0
    rw [hpc]
    simp
  unfold IEANTN.riemannPrimeCounting
  rw [tsum_eq_sum (s := Finset.range N) (fun k hk ↦ hsupp k (by simpa [Finset.mem_range] using hk))]
  have hreidx : ∑ k ∈ Finset.range N, IEANTN.primeCounting (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ) =
      ∑ k ∈ Icc 1 N, IEANTN.primeCounting (x ^ (1 / (k : ℝ))) / (k : ℝ) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; simp
  rw [hreidx]
  have hsum_pp : ∑ n ∈ Ioc 0 ⌊x⌋₊, ppWeight n =
      ∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, ppWeight n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · exact ppWeight_eq_zero_of_not_isPrimePow h
  rw [hsum_pp, Chebyshev.sum_PrimePow_eq_sum_sum ppWeight hx]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hinner : ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, ppWeight (p ^ k) =
      ∑ p ∈ Ioc 0 ⌊x ^ ((1 : ℝ) / k)⌋₊ with p.Prime, ((1 : ℝ) / (k : ℝ)) :=
    Finset.sum_congr rfl fun p hp ↦ ppWeight_pow_prime (Finset.mem_filter.mp hp).2 hk1
  rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  congr 1
  unfold IEANTN.primeCounting
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨hp_lt, hp⟩
    exact ⟨⟨hp.pos, by omega⟩, hp⟩
  · rintro ⟨⟨_, hp_le⟩, hp⟩
    exact ⟨by omega, hp⟩

/-- Expresses `π*(x)` in terms of `ψ(x)` by Abel summation. -/
theorem riemannPrimeCounting_eq_psi_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.riemannPrimeCounting x =
      Chebyshev.psi x / log x + ∫ t in (2 : ℝ)..x, Chebyshev.psi t / (t * log t ^ 2) := by
  rw [riemannPrimeCounting_eq_sum_ppWeight (by linarith)]
  have hIcc : ∑ n ∈ Ioc 0 ⌊x⌋₊, ppWeight n = ∑ n ∈ Icc 0 ⌊x⌋₊, (log (n : ℝ))⁻¹ * Λ n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [ppWeight]
  rw [hIcc]
  rw [sum_mul_eq_sub_integral_mul₁ (fun n ↦ Λ n) (f := fun t : ℝ ↦ (log t)⁻¹)
      (by simp) (by simp) _ _ _, ← intervalIntegral.integral_of_le hx]
  · have int_deriv (F : ℝ → ℝ) :
        ∫ u in (2 : ℝ)..x, deriv (fun t : ℝ ↦ (log t)⁻¹) u * F u =
        ∫ u in (2 : ℝ)..x, F u * -(u * log u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hx] at hu
        have hu0 : (0 : ℝ) < u := by linarith [hu.1]
        have hl0 : log u ≠ 0 := (log_pos (by linarith [hu.1])).ne'
        have hd : HasDerivAt (fun t : ℝ ↦ (log t)⁻¹) (-(u * log u ^ 2)⁻¹) u := by
          have h := (Real.hasDerivAt_log hu0.ne').inv hl0
          refine h.congr_deriv ?_
          field_simp
        rw [hd.deriv, mul_comm]
    rw [int_deriv]
    have hpsi : ∀ u : ℝ, ∑ n ∈ Icc 0 ⌊u⌋₊, Λ n = Chebyshev.psi u :=
      fun u ↦ (Chebyshev.psi_eq_sum_Icc u).symm
    simp_rw [hpsi, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add,
      div_eq_mul_inv, mul_comm (Chebyshev.psi x)]
  · intro z ⟨hz1, _⟩
    have hz0 : z ≠ 0 := by linarith
    have hl0 : log z ≠ 0 := (log_pos (by linarith)).ne'
    exact (Real.differentiableAt_log hz0).inv hl0
  · refine ContinuousOn.integrableOn_Icc fun z ⟨hz1, _⟩ ↦ ?_
    have hz0 : z ≠ 0 := by linarith
    have hl0 : log z ≠ 0 := (log_pos (by linarith)).ne'
    have hderiv_eq : ∀ w ∈ Icc (2 : ℝ) x,
        deriv (fun t : ℝ ↦ (log t)⁻¹) w = -(w * log w ^ 2)⁻¹ := by
      intro w ⟨hw1, _⟩
      have hw0 : (0 : ℝ) < w := by linarith
      have hwl : log w ≠ 0 := (log_pos (by linarith)).ne'
      have hd : HasDerivAt (fun t : ℝ ↦ (log t)⁻¹) (-(w * log w ^ 2)⁻¹) w := by
        have h := (Real.hasDerivAt_log hw0.ne').inv hwl
        refine h.congr_deriv ?_
        field_simp
      exact hd.deriv
    refine ContinuousWithinAt.congr ?_ hderiv_eq (hderiv_eq z ⟨hz1, by assumption⟩)
    have hne : z * log z ^ 2 ≠ 0 := mul_ne_zero hz0 (pow_ne_zero 2 hl0)
    exact ContinuousAt.continuousWithinAt <| by fun_prop

theorem continuousOn_inv_log_pow {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ContinuousOn (fun t : ℝ ↦ 1 / (log t) ^ n) (uIcc 2 x) := by
  rw [uIcc_of_le hx]
  intro t ht
  have ht1 : (1 : ℝ) < t := by linarith [ht.1]
  have hne : (log t) ^ n ≠ 0 := pow_ne_zero _ (log_pos ht1).ne'
  exact (continuousAt_const.div ((continuousAt_log (by linarith)).pow n) hne).continuousWithinAt

theorem Li_eq_parts {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.Li x = x / log x - 2 / log 2 + ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
  have hint1 := (continuousOn_inv_log_pow hx 1).intervalIntegrable (μ := volume)
  have hint2 := (continuousOn_inv_log_pow hx 2).intervalIntegrable (μ := volume)
  have hderiv : ∀ t ∈ uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ s / log s) (1 / (log t) ^ 1 - 1 / (log t) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : 0 < log t := log_pos (by linarith [ht.1])
    have hL : HasDerivAt log (1 / t) t := by simpa using Real.hasDerivAt_log htpos.ne'
    have h := (hasDerivAt_id t).div hL hlog.ne'
    refine h.congr_deriv ?_
    simp only [id_eq]; field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hsplit := intervalIntegral.integral_sub hint1 hint2
  unfold IEANTN.Li
  simp only [pow_one] at hFTC hsplit hint1 ⊢
  linarith [hFTC, hsplit]

theorem contOn_inv_t_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ ↦ (t * (log t) ^ 2)⁻¹) (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have hlog : 0 < log t := log_pos ht1
  have hne : t * (log t) ^ 2 ≠ 0 := by positivity
  exact ((continuousAt_id.mul ((continuousAt_log (by linarith)).pow 2)).inv₀ hne).continuousWithinAt

theorem intervalIntegrable_psi_div {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.psi t / (t * (log t) ^ 2)) volume a b := by
  simpa [div_eq_mul_inv] using
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq ha hab)

theorem intervalIntegrable_t_sub_psi_div {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (t - Chebyshev.psi t) / (t * (log t) ^ 2)) volume a b := by
  have h := ((continuous_id.intervalIntegrable (μ := volume) a b).sub
    Chebyshev.psi_mono.intervalIntegrable).mul_continuousOn (contOn_inv_t_log_sq ha hab)
  simpa [div_eq_mul_inv] using h

/-- Stieltjes partial summation identity for `li(x) - π*(x)` relative to basepoint `a`. -/
theorem li_sub_riemannPrimeCounting_eq {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    IEANTN.li x - IEANTN.riemannPrimeCounting x =
      (IEANTN.li a - IEANTN.riemannPrimeCounting a - (a - Chebyshev.psi a) / log a) +
      (x - Chebyshev.psi x) / log x +
      ∫ t in a..x, (t - Chebyshev.psi t) / (t * (log t) ^ 2) := by
  have hx : 2 ≤ x := ha.trans hax
  have haux : ∀ y : ℝ, 2 ≤ y →
      IEANTN.Li y - IEANTN.riemannPrimeCounting y =
        (y - Chebyshev.psi y) / log y - 2 / log 2 +
        ∫ t in (2 : ℝ)..y, (t - Chebyshev.psi t) / (t * (log t) ^ 2) := by
    intro y hy
    have hpi := riemannPrimeCounting_eq_psi_div_log_add_integral hy
    have hli := Li_eq_parts hy
    have hint2 := (continuousOn_inv_log_pow hy 2).intervalIntegrable (μ := volume)
    have hcongr : (∫ t in (2 : ℝ)..y, (t - Chebyshev.psi t) / (t * (log t) ^ 2)) =
        (∫ t in (2 : ℝ)..y, 1 / (log t) ^ 2) -
        ∫ t in (2 : ℝ)..y, Chebyshev.psi t / (t * (log t) ^ 2) := by
      rw [← intervalIntegral.integral_sub hint2 (intervalIntegrable_psi_div one_lt_two hy)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hy] at ht
      have htne : t ≠ 0 := by linarith [ht.1]
      have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
      field_simp
    rw [hcongr, sub_div, hpi, hli]
    ring
  have h1 := haux x hx
  have h2 := haux a ha
  have hsplit := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_t_sub_psi_div one_lt_two hx)
    (intervalIntegrable_t_sub_psi_div one_lt_two ha)
  rw [li_eq_li_two_add_Li hx, li_eq_li_two_add_Li ha]
  linarith

end ButheNumericsRiemannPi.v1.Dev
