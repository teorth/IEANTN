/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.Basic
import Patel.VanDerCorputCore
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic van der Corput `k = 5` bounds for `∑ n ^ (-(1 + t * I))`

Provides `dyadic_block_k5_bound` and `dyadic_chain_k5_bound` using `van_der_corput_5`.
-/

namespace Patel

open Complex Real
open scoped BigOperators

/-! ### `k = 5` derivative of `log` and dyadic bounds for `∑ n ^ (-(1 + t * I))` -/

private lemma iteratedDeriv_const_mul_log (c : ℝ) (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun y => c * Real.log y) x =
      (-1 : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * c * x ^ (-(k : ℤ)) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    simp only [iteratedDeriv_one, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
      one_mul, zpow_neg_one]
    have hd : HasDerivAt (fun y => c * Real.log y) (c * x⁻¹) x :=
      (Real.hasDerivAt_log hx.ne').const_mul c
    exact hd.deriv
  | succ k hk ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun y => c * Real.log y) =ᶠ[nhds x]
        fun y => (-1 : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * c * y ^ (-(k : ℤ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [hev.deriv_eq]
    have hd_zpow := hasDerivAt_zpow (-(k : ℤ)) x (Or.inl hx.ne')
    have hd := hd_zpow.const_mul ((-1 : ℝ) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ) * c)
    rw [hd.deriv]
    have hk_eq : k + 1 - 1 = k := by omega
    have hsub1 : (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hfact : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, Nat.factorial_succ]
      rw [← hk1]
      push_cast
      ring
    have hpow : (-1 : ℝ) ^ k = (-1 : ℝ) * (-1 : ℝ) ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    rw [hk_eq, hsub1, hfact, hpow]
    push_cast
    ring

/-- Single dyadic block bound `(M, M + L]` (`L ≤ M`) using `van_der_corput_5` (`k = 5`). -/
theorem dyadic_block_k5_bound {M L : ℕ} (hM : 1 ≤ M) (hLM : L ≤ M) {t : ℝ} (ht : 0 < t) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + L), (n : ℂ) ^ (-(1 + t * I))‖ ≤
      3.9 * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) +
        3.24 * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let f : ℝ → ℝ := fun y => -(t / (2 * π)) * Real.log y
  let lam : ℝ := 12 * t / (π * (2 * (M : ℝ)) ^ 5)
  have hlam_pos : 0 < lam := by positivity
  have h_part : ∀ k ∈ Finset.Icc (M + 1) (M + L),
      ‖∑ n ∈ Finset.Icc (M + 1) k, Complex.exp (2 * π * I * f n)‖ ≤
        3.9 * (M : ℝ) * lam ^ (1 / 30 : ℝ) +
          3.0 * (M : ℝ) ^ (7 / 8 : ℝ) * lam ^ (-(1 / 30 : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let L' : ℕ := k - M
    have hk_eq : k = M + L' := by omega
    have hL'_le : (L' : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : L' ≤ M)
    have hf_cont : ContDiffOn ℝ 5 f (Set.Ioo (M : ℝ) ((M + L' + 1 : ℕ) : ℝ)) := by
      refine contDiffOn_const.mul ?_
      refine Real.contDiffOn_log.mono ?_
      intro y hy
      exact (lt_trans hM_pos hy.1).ne'
    have hbd : ∀ x ∈ Set.Icc ((M + 1 : ℕ) : ℝ) ((M + L' : ℕ) : ℝ),
        lam ≤ |iteratedDeriv 5 f x| ∧ |iteratedDeriv 5 f x| ≤ 32 * lam := by
      intro x hx
      have hx_lo : (M : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast (by omega : M < M + 1)) hx.1
      have hx_hi : x ≤ 2 * (M : ℝ) :=
        hx.2.trans (by exact_mod_cast (by omega : M + L' ≤ 2 * M))
      have hx_pos : 0 < x := hM_pos.trans hx_lo
      have hd5 := iteratedDeriv_const_mul_log (-(t / (2 * π))) 5 (by omega) hx_pos
      have habs : |iteratedDeriv 5 f x| = 12 * t / (π * x ^ 5) := by
        dsimp [f]
        rw [hd5]
        have hfact : ((-1 : ℝ) ^ (5 - 1) * (Nat.factorial (5 - 1) : ℝ) * -(t / (2 * π)) *
            x ^ (-((5 : ℕ) : ℤ))) = -(12 * t / (π * x ^ 5)) := by
          have hfac4 : (Nat.factorial (5 - 1) : ℝ) = 24 := by
            have h4 : Nat.factorial (5 - 1) = 24 := by decide
            rw [h4]; push_cast; rfl
          have hpow4 : (-1 : ℝ) ^ (5 - 1) = 1 := by norm_num
          rw [zpow_neg, zpow_natCast, hfac4, hpow4]
          field_simp [Real.pi_ne_zero, hx_pos.ne']
          ring
        rw [hfact, abs_neg, abs_of_pos (by positivity)]
      rw [habs]
      refine ⟨?_, ?_⟩
      · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_pos.le hx_hi 5) Real.pi_pos.le
      · have h32 : 32 * lam = 12 * t / (π * (M : ℝ) ^ 5) := by
          dsimp [lam]; ring
        rw [h32]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_pos.le hx_lo.le 5) Real.pi_pos.le
    have hvdc := van_der_corput_5 f M L' lam hlam_pos hf_cont hbd
    rw [← hk_eq] at hvdc
    have h1 : 3.9 * (L' : ℝ) * lam ^ (1 / 30 : ℝ) ≤ 3.9 * (M : ℝ) * lam ^ (1 / 30 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL'_le (by positivity)) (by positivity)
    have h2 : 3.0 * (L' : ℝ) ^ (7 / 8 : ℝ) * lam ^ (-(1 / 30 : ℝ)) ≤
        3.0 * (M : ℝ) ^ (7 / 8 : ℝ) * lam ^ (-(1 / 30 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hL'_le (by positivity))
          (by positivity)) (by positivity)
    linarith
  let B : ℝ := 3.9 * (M : ℝ) * lam ^ (1 / 30 : ℝ) +
    3.0 * (M : ℝ) ^ (7 / 8 : ℝ) * lam ^ (-(1 / 30 : ℝ))
  have h_abel := abel_summation_inv_bound (M := M) (L := L)
    (z := fun n => Complex.exp (2 * π * I * f n)) (B := B) (by positivity) h_part
  have hsum_eq : ∑ n ∈ Finset.Icc (M + 1) (M + L), (n : ℂ) ^ (-(1 + t * I)) =
      ∑ n ∈ Finset.Icc (M + 1) (M + L), Complex.exp (2 * π * I * f n) / (n : ℂ) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    dsimp only [f]
    rw [← cexp_neg_mul_log_eq_cpow (n := n) (by omega) t]
    push_cast
    rfl
  have hB_div : B / ((M + 1 : ℕ) : ℝ) ≤ B / (M : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hM_pos (by exact_mod_cast (by omega : M ≤ M + 1))
  have hlam_eq : lam = (3 / (8 * π)) * t * (M : ℝ) ^ (-5 : ℝ) := by
    dsimp [lam]
    rw [Real.rpow_neg hM_pos.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, hM_pos.ne']
    ring
  have hlam_pos_rpow : lam ^ (1 / 30 : ℝ) =
      (3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) := by
    rw [hlam_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul hM_pos.le]
    congr 2; norm_num
  have hlam_neg_rpow : lam ^ (-(1 / 30 : ℝ)) =
      (8 * π / 3) ^ (1 / 30 : ℝ) * t ^ (-(1 / 30 : ℝ)) * (M : ℝ) ^ (1 / 6 : ℝ) := by
    rw [hlam_eq, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) ht.le, ← Real.rpow_mul hM_pos.le]
    have hconst : (3 / (8 * π)) ^ (-(1 / 30 : ℝ)) = (8 * π / 3) ^ (1 / 30 : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [hconst]
    congr 2; norm_num
  have hconst1 : (3 / (8 * π)) ^ (1 / 30 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) (by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]) (by norm_num)
  have hconst2 : (8 * π / 3) ^ (1 / 30 : ℝ) ≤ 1.08 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 1.08)
      (by norm_num : (0 : ℝ) < 30)]
    rw [← Real.rpow_mul (by positivity), show (1 / 30 : ℝ) * 30 = 1 by norm_num, Real.rpow_one,
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    have hpi : π < 3.15 := by linarith [Real.pi_lt_d4]
    have h108 : (10 : ℝ) ≤ (1.08 : ℝ) ^ 30 := by norm_num
    linarith
  have hM1 : (M : ℝ) ^ (-(1 / 8 : ℝ)) * (M : ℝ) ^ (1 / 6 : ℝ) = (M : ℝ) ^ (1 / 24 : ℝ) := by
    rw [← Real.rpow_add hM_pos]
    congr 1; norm_num
  have hB_eq : B / (M : ℝ) =
      3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) +
      3.0 * (8 * π / 3) ^ (1 / 30 : ℝ) * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := by
    dsimp [B]
    rw [hlam_pos_rpow, hlam_neg_rpow]
    have hM78 : (M : ℝ) ^ (7 / 8 : ℝ) / (M : ℝ) = (M : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_sub_one hM_pos.ne']
      congr 1; norm_num
    calc (3.9 * (M : ℝ) * ((3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) *
            (M : ℝ) ^ (-(1 / 6 : ℝ))) +
          3.0 * (M : ℝ) ^ (7 / 8 : ℝ) * ((8 * π / 3) ^ (1 / 30 : ℝ) * t ^ (-(1 / 30 : ℝ)) *
            (M : ℝ) ^ (1 / 6 : ℝ))) / (M : ℝ)
        = 3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) +
          3.0 * (8 * π / 3) ^ (1 / 30 : ℝ) *
            ((M : ℝ) ^ (7 / 8 : ℝ) / (M : ℝ) * (M : ℝ) ^ (1 / 6 : ℝ)) * t ^ (-(1 / 30 : ℝ)) := by
          field_simp [hM_pos.ne']
      _ = _ := by rw [hM78, hM1]
  have h1 : 3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) ≤
      3.9 * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) := by
    have hconst1' : 3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ) ≤ 3.9 := by linarith
    calc 3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ))
        = (3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ)) * (t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ))) := by
          ring
      _ ≤ 3.9 * (t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_right hconst1' (by positivity)
      _ = 3.9 * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) := by ring
  have h2 : 3.0 * (8 * π / 3) ^ (1 / 30 : ℝ) * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) ≤
      3.24 * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := by
    have hconst2' : 3.0 * (8 * π / 3) ^ (1 / 30 : ℝ) ≤ 3.24 := by linarith
    calc 3.0 * (8 * π / 3) ^ (1 / 30 : ℝ) * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))
        = (3.0 * (8 * π / 3) ^ (1 / 30 : ℝ)) * ((M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))) := by
          simp only [mul_assoc]
      _ ≤ 3.24 * ((M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))) :=
          mul_le_mul_of_nonneg_right hconst2' (by positivity)
      _ = 3.24 * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := by simp only [mul_assoc]
  rw [hsum_eq]
  calc ‖∑ n ∈ Finset.Icc (M + 1) (M + L), Complex.exp (2 * π * I * f n) / (n : ℂ)‖
      ≤ B / ((M + 1 : ℕ) : ℝ) := h_abel
    _ ≤ B / (M : ℝ) := hB_div
    _ = 3.9 * (3 / (8 * π)) ^ (1 / 30 : ℝ) * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) +
          3.0 * (8 * π / 3) ^ (1 / 30 : ℝ) * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := hB_eq
    _ ≤ 3.9 * t ^ (1 / 30 : ℝ) * (M : ℝ) ^ (-(1 / 6 : ℝ)) +
          3.24 * (M : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := add_le_add h1 h2

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, r ^ i ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [← one_div, le_div_iff₀ h1r]
  have htel : (∑ i ∈ Finset.range n, r ^ i) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [htel]
  linarith [pow_nonneg hr0 n]

/-- Dyadic-chain bound over `(M₀, N₁]` using `dyadic_block_k5_bound` (`k = 5`). -/
theorem dyadic_chain_k5_bound {M₀ N₁ : ℕ} (hM₀ : 1 ≤ M₀) (hMN : M₀ ≤ N₁) {t : ℝ} (ht : 0 < t) :
    ‖∑ n ∈ Finset.Icc (M₀ + 1) N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
      3.9 * 9.3 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) +
        3.24 * 36 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := by
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hex : ∃ J : ℕ, N₁ ≤ 2 ^ J * M₀ := by
    refine ⟨N₁, ?_⟩
    have h1 : N₁ ≤ 2 ^ N₁ := Nat.lt_two_pow_self.le
    calc N₁ ≤ 2 ^ N₁ * 1 := by omega
      _ ≤ 2 ^ N₁ * M₀ := Nat.mul_le_mul_left _ hM₀
  let J : ℕ := Nat.find hex
  have hJ_spec : N₁ ≤ 2 ^ J * M₀ := Nat.find_spec hex
  by_cases hJ0 : J = 0
  · have hN₁_le : N₁ ≤ M₀ := by simpa [hJ0] using hJ_spec
    have hempty : Finset.Icc (M₀ + 1) N₁ = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  · have hJ_pos : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr hJ0
    have hJ_min : 2 ^ (J - 1) * M₀ < N₁ := by
      have hnot := Nat.find_min hex (by omega : J - 1 < J)
      omega
    have hsplit : ∀ k ≤ J,
        ∑ n ∈ Finset.Icc (M₀ + 1) (min (2 ^ k * M₀) N₁), (n : ℂ) ^ (-(1 + t * I)) =
          ∑ j ∈ Finset.range k,
            ∑ n ∈ Finset.Icc (2 ^ j * M₀ + 1) (min (2 ^ (j + 1) * M₀) N₁),
              (n : ℂ) ^ (-(1 + t * I)) := by
      intro k hk
      induction k with
      | zero =>
        simp [min_eq_left hMN]
      | succ k ih =>
        have hk_lt : k < J := by omega
        have hk_bound : 2 ^ k * M₀ < N₁ := by
          have hpow : 2 ^ k ≤ 2 ^ (J - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact lt_of_le_of_lt (Nat.mul_le_mul_right M₀ hpow) hJ_min
        have hmin_k : min (2 ^ k * M₀) N₁ = 2 ^ k * M₀ := min_eq_left hk_bound.le
        have hM₀_le_k : M₀ ≤ 2 ^ k * M₀ :=
          Nat.le_mul_of_pos_left M₀ (pow_pos (by norm_num) k)
        have h_le_next : 2 ^ k * M₀ ≤ min (2 ^ (k + 1) * M₀) N₁ := by
          refine le_min ?_ hk_bound.le
          exact Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h_Icc_union :
            Finset.Icc (M₀ + 1) (min (2 ^ (k + 1) * M₀) N₁) =
              Finset.Icc (M₀ + 1) (2 ^ k * M₀) ∪
              Finset.Icc (2 ^ k * M₀ + 1) (min (2 ^ (k + 1) * M₀) N₁) := by
          ext n
          simp only [Finset.mem_union, Finset.mem_Icc]
          omega
        have h_disj : Disjoint (Finset.Icc (M₀ + 1) (2 ^ k * M₀))
            (Finset.Icc (2 ^ k * M₀ + 1) (min (2 ^ (k + 1) * M₀) N₁)) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          rw [Finset.mem_Icc] at hn1 hn2
          omega
        rw [h_Icc_union, Finset.sum_union h_disj, Finset.sum_range_succ]
        congr 1
        rw [← hmin_k]
        exact ih (by omega)
    have hsplit_J := hsplit J le_rfl
    rw [min_eq_right hJ_spec] at hsplit_J
    have h_tri :
        ‖∑ n ∈ Finset.Icc (M₀ + 1) N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
          ∑ j ∈ Finset.range J,
            ‖∑ n ∈ Finset.Icc (2 ^ j * M₀ + 1) (min (2 ^ (j + 1) * M₀) N₁),
              (n : ℂ) ^ (-(1 + t * I))‖ := by
      rw [hsplit_J]
      exact norm_sum_le _ _
    have h_each_block : ∀ j ∈ Finset.range J,
        ‖∑ n ∈ Finset.Icc (2 ^ j * M₀ + 1) (min (2 ^ (j + 1) * M₀) N₁),
          (n : ℂ) ^ (-(1 + t * I))‖ ≤
        3.9 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) *
            ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ j +
          3.24 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) *
            ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj_bound : 2 ^ j * M₀ < N₁ := by
        have hpow : 2 ^ j ≤ 2 ^ (J - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_right M₀ hpow) hJ_min
      let Mj : ℕ := 2 ^ j * M₀
      let Lj : ℕ := min (2 ^ (j + 1) * M₀) N₁ - Mj
      have hMj_pos : 1 ≤ Mj := Nat.mul_pos (pow_pos (by norm_num) j) hM₀
      have hLj_le : Lj ≤ Mj := by
        dsimp [Lj, Mj]
        have : min (2 ^ (j + 1) * M₀) N₁ ≤ 2 ^ (j + 1) * M₀ := min_le_left _ _
        have : 2 ^ (j + 1) * M₀ = 2 * (2 ^ j * M₀) := by ring
        omega
      have htop : min (2 ^ (j + 1) * M₀) N₁ = Mj + Lj := by
        dsimp [Lj, Mj]
        have : Mj ≤ min (2 ^ (j + 1) * M₀) N₁ := by
          refine le_min ?_ hj_bound.le
          dsimp [Mj]
          exact Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
      have hblock := dyadic_block_k5_bound hMj_pos hLj_le ht
      rw [← htop] at hblock
      have hMj_R : (Mj : ℝ) = (2 : ℝ) ^ j * (M₀ : ℝ) := by dsimp [Mj]; push_cast; ring
      have h_t1 : (Mj : ℝ) ^ (-(1 / 6 : ℝ)) =
          (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ j := by
        rw [hMj_R, Real.mul_rpow (by positivity) hM₀_pos.le,
          ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 6 : ℝ))) j, ← Real.rpow_mul (by norm_num)]
        ring_nf
      have h_t2 : (Mj : ℝ) ^ (1 / 24 : ℝ) ≤
          (N₁ : ℝ) ^ (1 / 24 : ℝ) * ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j) := by
        have h1 : (Mj : ℝ) = ((2 ^ (J - 1) * M₀ : ℕ) : ℝ) *
            ((2 : ℝ) ^ (-(1 : ℝ))) ^ (J - 1 - j) := by
          have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (J - 1 - j) = (2 : ℝ) ^ (J - 1) := by
            rw [← pow_add]
            congr 1; omega
          rw [hMj_R, Real.rpow_neg_one, inv_pow]
          push_cast
          rw [← hpow]
          field_simp
        have h2 : ((2 ^ (J - 1) * M₀ : ℕ) : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hJ_min.le
        have h3 : (Mj : ℝ) ^ (1 / 24 : ℝ) =
            ((2 ^ (J - 1) * M₀ : ℕ) : ℝ) ^ (1 / 24 : ℝ) *
              ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j) := by
          rw [h1, Real.mul_rpow (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ))) (J - 1 - j),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 24 : ℝ))) (J - 1 - j),
            ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
        rw [h3]
        refine mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (by positivity)
      have h_mul1 : 3.9 * t ^ (1 / 30 : ℝ) * (Mj : ℝ) ^ (-(1 / 6 : ℝ)) =
          3.9 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) * ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ j := by
        rw [h_t1]; ring
      have h_mul2 : 3.24 * (Mj : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) ≤
          3.24 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) *
            ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j) := by
        calc 3.24 * (Mj : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))
            = (3.24 * t ^ (-(1 / 30 : ℝ))) * (Mj : ℝ) ^ (1 / 24 : ℝ) := by ring
          _ ≤ (3.24 * t ^ (-(1 / 30 : ℝ))) *
              ((N₁ : ℝ) ^ (1 / 24 : ℝ) * ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j)) :=
              mul_le_mul_of_nonneg_left h_t2 (by positivity)
          _ = _ := by ring
      linarith
    have h_sum_all := h_tri.trans (Finset.sum_le_sum h_each_block)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h_sum_all
    have hr1_lt : (2 : ℝ) ^ (-(1 / 6 : ℝ)) < 0.892 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 0.892)
        (by norm_num : (0 : ℝ) < 6)]
      rw [← Real.rpow_mul (by norm_num), show (-(1 / 6 : ℝ)) * 6 = -1 by norm_num,
        Real.rpow_neg_one, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hr2_lt : (2 : ℝ) ^ (-(1 / 24 : ℝ)) < 0.972 := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 0.972)
        (by norm_num : (0 : ℝ) < 24)]
      rw [← Real.rpow_mul (by norm_num), show (-(1 / 24 : ℝ)) * 24 = -1 by norm_num,
        Real.rpow_neg_one, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hgeom1 : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ j ≤ 9.3 := by
      have h1 := geom_sum_le_inv_one_sub (by positivity) (hr1_lt.trans (by norm_num)) J
      have h2 : (1 - (2 : ℝ) ^ (-(1 / 6 : ℝ)))⁻¹ ≤ (1 - 0.892)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      exact h1.trans (h2.trans (by norm_num))
    have hgeom2 : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j) ≤ 36 := by
      have hrev : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j) =
          ∑ i ∈ Finset.range J, ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ i := by
        refine Finset.sum_bij (fun j _ => J - 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨J - 1 - i, Finset.mem_range.2 (by omega), by omega⟩
        · intro _ _; rfl
      rw [hrev]
      have h1 := geom_sum_le_inv_one_sub (by positivity) (hr2_lt.trans (by norm_num)) J
      have h2 : (1 - (2 : ℝ) ^ (-(1 / 24 : ℝ)))⁻¹ ≤ (1 - 0.972)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      exact h1.trans (h2.trans (by norm_num))
    have ht1 : 3.9 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) *
          (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 / 6 : ℝ))) ^ j) ≤
        3.9 * 9.3 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hgeom1
        (by positivity : 0 ≤ 3.9 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)))
      linarith [show 3.9 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) * 9.3 =
        3.9 * 9.3 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) by ring]
    have ht2 : 3.24 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) *
          (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 / 24 : ℝ))) ^ (J - 1 - j)) ≤
        3.24 * 36 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hgeom2
        (by positivity : 0 ≤ 3.24 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)))
      linarith [show 3.24 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) * 36 =
        3.24 * 36 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) by ring]
    linarith

end Patel
