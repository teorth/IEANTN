/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ButheTheorem2Pi.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Stieltjes

open IEANTN Real Finset
open ButheNumericsRiemannPi.v1.Dev

namespace Johnston.v4

/-- On this interval Büthe's coefficient is at most `2.72`, already below
`(log x)² / (8π)` at the left endpoint. -/
lemma pi_mid (hb : ButheTheorem2Pi.v1.theorem_2_li_minus_pi) {x : ℝ}
    (hl : 5000 ≤ x) (hu : x ≤ 10 ^ (19 : ℕ)) :
    li x - primeCounting x < √x * log x / (8 * π) ∧
    li x - primeCounting x ≤ 3 * √x / log x := by
  have hx : 0 < x := by linarith
  have hlog : 8.3 ≤ log x := by
    refine le_trans ?_ (log_le_log (by norm_num : (0 : ℝ) < 2 ^ 12) (by linarith))
    rw [log_pow]
    norm_num
    linarith [log_two_gt_d9]
  have hpos : 0 < log x := by linarith
  have hsq : 8.3 ^ 2 ≤ log x ^ 2 := pow_le_pow_left₀ (by norm_num) hlog 2
  have h₁ : 3.9 / log x ≤ 0.48 := (div_le_iff₀ hpos).mpr (by linarith)
  have h₂ : 19.5 / log x ^ 2 ≤ 0.29 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h : li x - primeCounting x ≤ √x / log x * 2.72 := by
    refine (hb x (by linarith) hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith only [h₁, h₂]
  constructor
  · refine h.trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos (by positivity), mul_assoc, mul_assoc]
    apply mul_lt_mul_of_pos_left _ (sqrt_pos.mpr hx)
    linarith only [hsq, pi_lt_d4]
  · refine h.trans ?_
    rw [div_mul_eq_mul_div, mul_comm (3 : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num)
      (sqrt_nonneg x)) hpos.le

/-- The prime terms of Joshua Pinckard's Stieltjes sum contribute exactly `π(x)`.
The remaining terms are nonnegative. -/
lemma pi_le_star {x : ℝ} (hx : 2 ≤ x) : primeCounting x ≤ riemannPrimeCounting x := by
  let s := Ioc 0 ⌊x⌋₊
  have hπ : (∑ p ∈ s with p.Prime, ppWeight p) = primeCounting x := by
    calc
      _ = ∑ _p ∈ s with _p.Prime, (1 : ℝ) := by
        refine sum_congr rfl fun p hp ↦ ?_
        simpa using ppWeight_pow_prime (mem_filter.mp hp).2 (le_refl 1)
      _ = primeCounting x := by
        rw [sum_const, nsmul_eq_mul, mul_one, primeCounting,
          ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
  rw [riemannPrimeCounting_eq_sum_ppWeight (by linarith : 0 ≤ x),
    ← sum_filter_add_sum_filter_not s Nat.Prime, hπ]
  refine le_add_of_nonneg_right (sum_nonneg fun n hn ↦ ?_)
  have hn1 : 1 ≤ n := (mem_Ioc.mp (mem_filter.mp hn).1).1
  exact mul_nonneg (inv_nonneg.mpr (log_nonneg (by exact_mod_cast hn1)))
    ArithmeticFunction.vonMangoldt_nonneg

end Johnston.v4
