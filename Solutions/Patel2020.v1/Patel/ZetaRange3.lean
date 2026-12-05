/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Patel.Basic
import Patel.VanDerCorput
import Patel.ZetaRange2

/-!
# Range 3 bound for `‖ζ(1 + it)‖` (`log t ≥ 140.3`)

Proves `Patel.zeta_bound_range3` (`‖ζ(1 + it)‖ ≤ (1 / 5) log t + 44.02` for `t > 0` with
`140.3 ≤ log t`) using `Patel.zeta_tail_large_t` and `Patel.dyadic_chain_k5_bound` (`k = 5`).
-/

namespace Patel

open Complex Real
open scoped BigOperators

private lemma harmonic_head_k5_le {t : ℝ} {M₀ : ℕ} (hM₀_pos : 1 ≤ M₀)
    (hM₀_le : (M₀ : ℝ) + 1 / 2 ≤ 4097 * t ^ (1 / 5 : ℝ)) (ht_pos : 0 < t) :
    ∑ n ∈ Finset.Icc 1 M₀, ((n : ℝ)⁻¹) ≤ Real.log t / 5 + 8.92 := by
  have h_harm := harmonic_le_log_add_half hM₀_pos
  have hlog_le : Real.log ((M₀ : ℝ) + 1 / 2) ≤ Real.log (4097 * t ^ (1 / 5 : ℝ)) :=
    Real.log_le_log (by positivity) hM₀_le
  have hlog_mul : Real.log (4097 * t ^ (1 / 5 : ℝ)) =
      Real.log 4097 + Real.log (t ^ (1 / 5 : ℝ)) :=
    Real.log_mul (by norm_num) (by positivity)
  have hlog_rpow : Real.log (t ^ (1 / 5 : ℝ)) = Real.log t / 5 := by
    rw [Real.log_rpow ht_pos]; ring
  have hlog_4097 : Real.log 4097 ≤ 8.3189 := by
    have h1 : Real.log 4097 = Real.log 4096 + Real.log (4097 / 4096) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    have h2 : Real.log 4096 = 12 * Real.log 2 := by
      rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; push_cast; ring
    have h3 : Real.log (4097 / 4096) ≤ 1 / 4096 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4097 / 4096)
      linarith
    linarith [Real.log_two_lt_d9]
  linarith [log_three_div_two_gt]

private lemma norm_zeta_partial_le_harmonic (N : ℕ) (t : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 + t * I))‖ ≤ ∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [Finset.mem_Icc] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  simp [Real.rpow_neg_one]

/-- Range 3 bound: `‖ζ(1 + it)‖ ≤ (1 / 5) log t + 44.02` for `t > 0` with `140.3 ≤ log t`. -/
theorem zeta_bound_range3 {t : ℝ} (ht : 0 < t) (hlog : 140.3 ≤ Real.log t) :
    ‖riemannZeta (1 + t * I)‖ ≤ Real.log t / 5 + 44.02 := by
  have ht_2_140 : (2 : ℝ) ^ 140 ≤ t := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (2 : ℝ) ^ 140 ≤ (Real.exp 1) ^ 140 := pow_le_pow_left₀ (by norm_num) h1 140
    have h3 : (Real.exp 1) ^ 140 = Real.exp 140 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h4 : Real.exp 140 ≤ Real.exp (Real.log t) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_log ht] at h4
    linarith
  have ht_1e12 : (10 ^ 12 : ℝ) ≤ t := by
    linarith [show (10 ^ 12 : ℝ) ≤ (2 : ℝ) ^ 140 by norm_num]
  obtain ⟨N₁, hN₁_ge, hN₁_le, htail⟩ := zeta_tail_large_t ht_1e12
  have ht_fifth : (2 : ℝ) ≤ t ^ (1 / 5 : ℝ) := by
    have h1 : (2 : ℝ) ^ 5 ≤ t := by linarith [show (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ 140 by norm_num]
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 5),
      ← Real.rpow_mul ht.le, show (1 / 5 : ℝ) * 5 = 1 by norm_num, Real.rpow_one,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
    exact h1
  let M₀ : ℕ := ⌈4096 * t ^ (1 / 5 : ℝ)⌉₊
  have hM₀_lo : 4096 * t ^ (1 / 5 : ℝ) ≤ (M₀ : ℝ) := Nat.le_ceil _
  have hM₀_ge : 1 ≤ M₀ := by
    have : (0 : ℝ) < (M₀ : ℝ) := by positivity
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (M₀ : ℝ))
  have hM₀_ub : (M₀ : ℝ) + 1 / 2 ≤ 4097 * t ^ (1 / 5 : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4096 * t ^ (1 / 5 : ℝ))
    have : (M₀ : ℝ) + 1 / 2 < 4096 * t ^ (1 / 5 : ℝ) + 3 / 2 := by linarith
    linarith
  have hhead_le := harmonic_head_k5_le hM₀_ge hM₀_ub ht
  by_cases hNM : N₁ ≤ M₀
  · have h_part_le : ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
        ∑ n ∈ Finset.Icc 1 M₀, ((n : ℝ)⁻¹) := by
      refine (norm_zeta_partial_le_harmonic N₁ t).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right hNM) (fun _ _ _ => by positivity)
    have htri : ‖riemannZeta (1 + t * I)‖ ≤
        ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ +
        ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ := by
      simpa using norm_add_le
        (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
        (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
    linarith
  · have hMN : M₀ ≤ N₁ := by omega
    have h_union : Finset.Icc 1 N₁ = Finset.Icc 1 M₀ ∪ Finset.Icc (M₀ + 1) N₁ := by
      ext n; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have h_disj : Disjoint (Finset.Icc 1 M₀) (Finset.Icc (M₀ + 1) N₁) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have h_split : ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)) =
        (∑ n ∈ Finset.Icc 1 M₀, (n : ℂ) ^ (-(1 + t * I))) +
        ∑ n ∈ Finset.Icc (M₀ + 1) N₁, (n : ℂ) ^ (-(1 + t * I)) := by
      rw [h_union, Finset.sum_union h_disj]
    have h_head : ‖∑ n ∈ Finset.Icc 1 M₀, (n : ℂ) ^ (-(1 + t * I))‖ ≤ Real.log t / 5 + 8.92 :=
      (norm_zeta_partial_le_harmonic M₀ t).trans hhead_le
    have h_chain := dyadic_chain_k5_bound hM₀_ge hMN ht
    have h_t1 : 3.9 * 9.3 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 9.07 := by
      have hMrpow : (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ (4096 * t ^ (1 / 5 : ℝ)) ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hM₀_lo (by norm_num)
      have heq1 : (4096 * t ^ (1 / 5 : ℝ)) ^ (-(1 / 6 : ℝ)) =
          (4096 : ℝ) ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 30 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le]
        congr 2; norm_num
      have h4096 : (4096 : ℝ) ^ (-(1 / 6 : ℝ)) = 1 / 4 := by
        have h4 : (4096 : ℝ) = (4 : ℝ) ^ (6 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_mul (by norm_num), show (6 : ℝ) * -(1 / 6 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
        norm_num
      have htrpow : t ^ (1 / 30 : ℝ) * t ^ (-(1 / 30 : ℝ)) = 1 := by
        rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
      have hmul : t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 / 4 := by
        calc t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ))
            ≤ t ^ (1 / 30 : ℝ) * ((4096 : ℝ) ^ (-(1 / 6 : ℝ)) * t ^ (-(1 / 30 : ℝ))) := by
              rw [← heq1]; exact mul_le_mul_of_nonneg_left hMrpow (by positivity)
          _ = (4096 : ℝ) ^ (-(1 / 6 : ℝ)) * (t ^ (1 / 30 : ℝ) * t ^ (-(1 / 30 : ℝ))) := by ring
          _ = 1 / 4 := by rw [h4096, htrpow, mul_one]
      calc 3.9 * 9.3 * t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ))
          = (3.9 * 9.3) * (t ^ (1 / 30 : ℝ) * (M₀ : ℝ) ^ (-(1 / 6 : ℝ))) := by ring
        _ ≤ (3.9 * 9.3) * (1 / 4) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ 9.07 := by norm_num
    have h_t2 : 3.24 * 36 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) ≤ 20.67 := by
      have hN1_eq : (N₁ : ℝ) ≤ 1.07 * t ^ (1 / 2 : ℝ) := by
        simpa [Real.sqrt_eq_rpow] using hN₁_le
      have hNrpow : (N₁ : ℝ) ^ (1 / 24 : ℝ) ≤ (1.07 : ℝ) ^ (1 / 24 : ℝ) * t ^ (1 / 48 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hN1_eq (by norm_num : (0 : ℝ) ≤ 1 / 24)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le] at h1
        have hexp : (1 / 2 : ℝ) * (1 / 24 : ℝ) = 1 / 48 := by norm_num
        rw [hexp] at h1
        exact h1
      have h107 : (1.07 : ℝ) ^ (1 / 24 : ℝ) ≤ 1.01 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 1.01)
          (by norm_num : (0 : ℝ) < 24), ← Real.rpow_mul (by norm_num),
          show (1 / 24 : ℝ) * 24 = 1 by norm_num, Real.rpow_one,
          show (24 : ℝ) = ((24 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        norm_num
      have htrpow : t ^ (1 / 48 : ℝ) * t ^ (-(1 / 30 : ℝ)) ≤ (5.7 : ℝ)⁻¹ := by
        have heq1 : t ^ (1 / 48 : ℝ) * t ^ (-(1 / 30 : ℝ)) = t ^ (-(1 / 80 : ℝ)) := by
          rw [← Real.rpow_add ht]
          congr 1; norm_num
        have heq2 : t ^ (-(1 / 80 : ℝ)) = Real.exp (Real.log t * -(1 / 80 : ℝ)) :=
          Real.rpow_def_of_pos ht _
        have hexp_le : Real.exp (Real.log t * -(1 / 80 : ℝ)) ≤ Real.exp (-1.75) :=
          Real.exp_le_exp.2 (by linarith)
        have hinv : Real.exp (-1.75) ≤ (5.7 : ℝ)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by norm_num) exp_1_75_gt.le
        linarith
      have hprod : (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ)) ≤ 1.01 * (5.7 : ℝ)⁻¹ := by
        calc (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))
            ≤ ((1.07 : ℝ) ^ (1 / 24 : ℝ) * t ^ (1 / 48 : ℝ)) * t ^ (-(1 / 30 : ℝ)) :=
              mul_le_mul_of_nonneg_right hNrpow (by positivity)
          _ = (1.07 : ℝ) ^ (1 / 24 : ℝ) * (t ^ (1 / 48 : ℝ) * t ^ (-(1 / 30 : ℝ))) := by ring
          _ ≤ 1.01 * (5.7 : ℝ)⁻¹ :=
              mul_le_mul h107 htrpow (by positivity) (by norm_num)
      calc 3.24 * 36 * (N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))
          = (3.24 * 36) * ((N₁ : ℝ) ^ (1 / 24 : ℝ) * t ^ (-(1 / 30 : ℝ))) := by ring
        _ ≤ (3.24 * 36) * (1.01 * (5.7 : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ ≤ 20.67 := by norm_num
    have htri : ‖riemannZeta (1 + t * I)‖ ≤
        ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ +
        (‖∑ n ∈ Finset.Icc 1 M₀, (n : ℂ) ^ (-(1 + t * I))‖ +
         ‖∑ n ∈ Finset.Icc (M₀ + 1) N₁, (n : ℂ) ^ (-(1 + t * I))‖) := by
      have h1 : ‖riemannZeta (1 + t * I)‖ ≤
          ‖riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ +
          ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ := by
        simpa using norm_add_le
          (riemannZeta (1 + t * I) - ∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
          (∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I)))
      have h2 : ‖∑ n ∈ Finset.Icc 1 N₁, (n : ℂ) ^ (-(1 + t * I))‖ ≤
          ‖∑ n ∈ Finset.Icc 1 M₀, (n : ℂ) ^ (-(1 + t * I))‖ +
          ‖∑ n ∈ Finset.Icc (M₀ + 1) N₁, (n : ℂ) ^ (-(1 + t * I))‖ := by
        rw [h_split]
        exact norm_add_le _ _
      linarith
    linarith

end Patel
