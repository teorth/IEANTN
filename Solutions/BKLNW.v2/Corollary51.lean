/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import IEANTN.Nodes.BKLNW.v2.Conclusions
import ThetaUpper
import FMonotone

/-!
# Proof of `BKLNW.v2.corollary_5_1`

Establishes the strict inequality
`ψ(x) - θ(x) < (1 + 1.93378e-8) * x^(1/2) + a₂ b * x^(1/3)`
for `7 ≤ b ≤ 38 * log 10` and `x ≥ exp b`, splitting on whether `x^(1/3) ≤ 10^19`
(strictness at the `k = 3` summand via Büthe's bound) or `x^(1/3) > 10^19`
(strictness of `f x < f (2^(⌊b / log 2⌋₊ + 1))` since `x > 10^57 > 2^127 ≥ 2^(⌊b / log 2⌋₊ + 1)`).
-/

namespace BKLNW.v2.Solution

open Real Finset

private lemma two_pow_nine_le_exp_seven : (2 : ℝ) ^ 9 ≤ Real.exp 7 := by
  have he : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ 9
      ≤ (2.5 : ℝ) ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
    _ = Real.exp (7 * 1) := (Real.exp_nat_mul 1 7).symm
    _ = Real.exp 7 := by norm_num

theorem corollary_5_1
    (hbuthe : Buthe.v1.theorem_2_theta_lower)
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hpt : PlattTrudgian2021.v1.theorem_1_numerical) :
    BKLNW.v2.corollary_5_1 := by
  intro b hb7 hb38 x hx
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : (2 : ℝ) ^ 9 ≤ Real.exp b :=
    two_pow_nine_le_exp_seven.trans (Real.exp_le_exp.mpr hb7)
  have hx29 : (2 : ℝ) ^ 9 ≤ x := hx0.trans hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx29
  have hxpos : 0 < x := by linarith
  have hx13_pos : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hxpos _
  set N := ⌊Real.log x / Real.log 2⌋₊
  have hN9 : 9 ≤ N := Nat.le_floor <| (le_div_iff₀ hlog2).mpr <| by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hx29
  have hpsi_eq : Chebyshev.psi x - Chebyshev.theta x =
      Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
        ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
    have h1 : Chebyshev.psi x = Chebyshev.theta x +
        ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) :=
      Chebyshev.psi_eq_theta_add_sum_theta hx2
    have hsplit : ∑ k ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) =
        Chebyshev.theta (x ^ ((1 : ℝ) / 2)) +
          ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) := by
      rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : 2 ≤ N), ← Finset.Icc_add_one_left_eq_Ioc]
      simp only [Nat.cast_ofNat, Nat.reduceAdd]
    linarith
  have hhalf : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤
      (1 + 1.93378e-8) * x ^ ((1 : ℝ) / 2) :=
    theta_le_one_add_alpha hbuthe htable8 hpt (Real.rpow_pos_of_pos hxpos _)
  have hsum_rhs : ∑ k ∈ Finset.Icc 3 N, (1 + 1.93378e-8 : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) =
      (1 + 1.93378e-8) * BKLNW.v2.f x * x ^ ((1 : ℝ) / 3) := by
    simp only [BKLNW.v2.f, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, ← Real.rpow_add hxpos]
    congr 2
    ring
  have htail_lt : ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) <
      BKLNW.v2.a₂ b * x ^ ((1 : ℝ) / 3) := by
    by_cases h19 : x ^ ((1 : ℝ) / 3) ≤ (10 : ℝ) ^ (19 : ℕ)
    · have hsum_lt : ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) <
          ∑ k ∈ Finset.Icc 3 N, (1 + 1.93378e-8 : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) := by
        refine Finset.sum_lt_sum (fun k _ =>
          theta_le_one_add_alpha hbuthe htable8 hpt (Real.rpow_pos_of_pos hxpos _))
          ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
        rw [Nat.cast_ofNat]
        have hlt3 := theta_lt_self_of_le_1e19 hbuthe hx13_pos h19
        nlinarith
      have hfx : BKLNW.v2.f x ≤
          max (BKLNW.v2.f (Real.exp b)) (BKLNW.v2.f ((2 : ℝ) ^ (⌊b / Real.log 2⌋₊ + 1))) := by
        simpa only [Real.log_exp] using f_le_max hx0 hx
      have hle : (1 + 1.93378e-8) * BKLNW.v2.f x * x ^ ((1 : ℝ) / 3) ≤
          BKLNW.v2.a₂ b * x ^ ((1 : ℝ) / 3) := by
        unfold BKLNW.v2.a₂
        have hpos : (0 : ℝ) < (1 + 1.93378e-8) := by norm_num
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfx hpos.le) hx13_pos.le
      linarith
    · have h19' : (10 : ℝ) ^ (19 : ℕ) < x ^ ((1 : ℝ) / 3) := not_le.mp h19
      have hsum_le : ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
          (1 + 1.93378e-8) * BKLNW.v2.f x * x ^ ((1 : ℝ) / 3) := by
        rw [← hsum_rhs]
        exact Finset.sum_le_sum fun k _ =>
          theta_le_one_add_alpha hbuthe htable8 hpt (Real.rpow_pos_of_pos hxpos _)
      set m := ⌊b / Real.log 2⌋₊ + 1
      have hm9 : 9 ≤ m := by
        have hfl : 9 ≤ ⌊b / Real.log 2⌋₊ := Nat.le_floor <| (le_div_iff₀ hlog2).mpr <| by
          rw [← Real.log_pow, ← Real.log_exp b]
          exact Real.log_le_log (by positivity) hx0
        omega
      have hm127 : m ≤ 127 := by
        have hb_lt : b < 127 * Real.log 2 := by
          have h10 : (10 : ℝ) ^ 38 < (2 : ℝ) ^ 127 := by norm_num
          have hlog : Real.log ((10 : ℝ) ^ 38) < Real.log ((2 : ℝ) ^ 127) :=
            Real.log_lt_log (by positivity) h10
          rw [Real.log_pow, Real.log_pow] at hlog
          push_cast at hlog
          linarith
        have hfl_lt : ⌊b / Real.log 2⌋₊ < 127 := by
          rw [Nat.floor_lt (div_nonneg (by linarith) hlog2.le)]
          exact (div_lt_iff₀ hlog2).mpr (by push_cast; exact hb_lt)
        omega
      have h2m_lt : (2 : ℝ) ^ m < x := by
        have hx57 : ((10 : ℝ) ^ (19 : ℕ)) ^ 3 < x := by
          have hpow := pow_lt_pow_left₀ h19' (by positivity) (by norm_num : 3 ≠ 0)
          have hcube : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
            have hexp : ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 := by norm_num
            rw [hexp, Real.rpow_one]
          linarith
        calc (2 : ℝ) ^ m
            ≤ (2 : ℝ) ^ 127 := pow_le_pow_right₀ one_le_two hm127
          _ < ((10 : ℝ) ^ (19 : ℕ)) ^ 3 := by norm_num
          _ < x := hx57
      have hfx_lt : BKLNW.v2.f x <
          max (BKLNW.v2.f (Real.exp b)) (BKLNW.v2.f ((2 : ℝ) ^ m)) :=
        (f_lt_of_gt_two_pow hm9 h2m_lt).trans_le (le_max_right _ _)
      have hlt : (1 + 1.93378e-8) * BKLNW.v2.f x * x ^ ((1 : ℝ) / 3) <
          BKLNW.v2.a₂ b * x ^ ((1 : ℝ) / 3) := by
        unfold BKLNW.v2.a₂
        have hpos : (0 : ℝ) < (1 + 1.93378e-8) := by norm_num
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hfx_lt hpos) hx13_pos
      linarith
  linarith

end BKLNW.v2.Solution
