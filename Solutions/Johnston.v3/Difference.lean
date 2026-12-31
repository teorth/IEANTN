/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Stieltjes
import IEANTN.Nodes.RosserSchoenfeld1962.v4.Conclusions

open IEANTN Real Finset
open scoped ArithmeticFunction.vonMangoldt
open ButheNumericsRiemannPi.v1.Dev

namespace Johnston.v3

/-- At a proper prime power, the denominator of the weight is at least `log 4`. -/
private lemma ppWeight_bound {n : ℕ} (hn : 0 < n) (hp : ¬ n.Prime) :
    1.3 * ppWeight n ≤ Λ n := by
  by_cases h : n = 1
  · rw [h, ppWeight_one, mul_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
  have hn4 : 4 ≤ n := by
    have h2 : n ≠ 2 := fun e ↦ hp (e ▸ Nat.prime_two)
    have h3 : n ≠ 3 := fun e ↦ hp (e ▸ Nat.prime_three)
    omega
  have hl : 1.3 ≤ log n := by
    refine le_trans ?_ (log_le_log (by norm_num : (0 : ℝ) < 4) (by exact_mod_cast hn4))
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  rw [ppWeight, ← mul_assoc]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
    ((mul_inv_le_iff₀ (by linarith : 0 < log n)).mpr (by simpa using hl))

/-- Remove the prime terms in Pinckard's sum for `π*` and compare the remaining
weights with the corresponding terms in `ψ - θ`. -/
lemma difference (hrs : RosserSchoenfeld1962.v4.equation_3_36) {x : ℝ} (hx : 2 ≤ x) :
    |riemannPrimeCounting x - primeCounting x| ≤ 1.1 * √x := by
  have hx0 : 0 < x := by linarith
  let s := Ioc 0 ⌊x⌋₊
  have hπ : (∑ p ∈ s with p.Prime, ppWeight p) = primeCounting x := by
    calc
      _ = ∑ _p ∈ s with _p.Prime, (1 : ℝ) := by
        refine sum_congr rfl fun p hp ↦ ?_
        simpa using ppWeight_pow_prime (mem_filter.mp hp).2 (le_refl 1)
      _ = primeCounting x := by
        rw [sum_const, nsmul_eq_mul, mul_one, primeCounting,
          ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
  have hθ : (∑ p ∈ s with p.Prime, Λ p) = Chebyshev.theta x :=
    sum_congr rfl fun _ hp ↦ ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2
  have h := hrs x hx0
  rw [Chebyshev.psi, ← sum_filter_add_sum_filter_not s Nat.Prime, hθ, add_sub_cancel_left] at h
  rw [riemannPrimeCounting_eq_sum_ppWeight hx0.le, ← sum_filter_add_sum_filter_not s Nat.Prime,
    hπ, add_sub_cancel_left]
  have hnonneg : 0 ≤ ∑ n ∈ s with ¬ n.Prime, ppWeight n := by
    refine sum_nonneg fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (mem_Ioc.mp (mem_filter.mp hn).1).1
    exact mul_nonneg (inv_nonneg.mpr (log_nonneg (by exact_mod_cast hn1)))
      ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg hnonneg]
  have hsum : 1.3 * (∑ n ∈ s with ¬ n.Prime, ppWeight n) ≤ ∑ n ∈ s with ¬ n.Prime, Λ n := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn ↦ ?_
    obtain ⟨hn, hp⟩ := mem_filter.mp hn
    exact ppWeight_bound (mem_Ioc.mp hn).1 hp
  linarith only [hsum, h, sqrt_nonneg x]

end Johnston.v3
