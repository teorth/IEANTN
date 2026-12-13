/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import IEANTN.Nodes.BKLNW.v3.Conclusions
import Table8Extended
import FMonotone

/-!
# Proof of `BKLNW.v3.corollary_5_1_above`

Establishes the strict high-branch inequality
`ψ(x) - θ(x) < (1 + p.2) * x^(1/2) + a₂ (2 * p.1) * x^(1/3)`
for every Table 8 row `p = (β, ε)` with `38 * log 10 < 2β` and every `x ≥ exp (2β)`.

Strictness comes uniformly from the tail sum `∑_{k=3}^N θ(x^(1/k))`: for every `x ≥ 2^9`,
either `x^(1/3) ≤ 10^19` or `x^(1/3) ≥ exp 45` (making the `k = 3` summand strictly below
`(1 + 1.93378e-8) * x^(1/3)`), or else `10^19 < x^(1/3) < exp 45`, in which case
`x^(1/4) = (x^(1/3))^(3/4) < exp (135/4) < exp 40 ≤ 10^19` (making the `k = 4` summand strictly
below `(1 + 1.93378e-8) * x^(1/4)`).
-/

namespace BKLNW.v3.Solution

open Real Finset

private lemma two_pow_nine_le_exp_seven : (2 : ℝ) ^ 9 ≤ Real.exp 7 := by
  have he : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ 9
      ≤ (2.5 : ℝ) ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
    _ = Real.exp (7 * 1) := (Real.exp_nat_mul 1 7).symm
    _ = Real.exp 7 := by norm_num

private lemma seven_le_38_log_10 : (7 : ℝ) ≤ 38 * Real.log 10 := by
  have h1 : (1 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  linarith

theorem corollary_5_1_above
    (hbuthe : Buthe.v1.theorem_2_theta_lower)
    (htable8 : BKLNWNumerics.v1.table8_psi_bound)
    (hlast_row : BKLNWNumerics.v1.table8_last_row)
    (hpt_class : PlattTrudgian2021.v1.theorem_1_classical) :
    BKLNW.v3.corollary_5_1_above := by
  intro p hp hgt x hx
  set b : ℝ := (2 : ℝ) * p.1
  have hb7 : (7 : ℝ) ≤ b := seven_le_38_log_10.trans hgt.le
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hx0 : (2 : ℝ) ^ 9 ≤ Real.exp b :=
    two_pow_nine_le_exp_seven.trans (Real.exp_le_exp.mpr hb7)
  have hx29 : (2 : ℝ) ^ 9 ≤ x := hx0.trans hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (by norm_num) hx29
  have hxpos : 0 < x := by linarith
  have hx13_pos : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hxpos _
  have hx14_pos : 0 < x ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hxpos _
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
  have hhalf : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ (1 + p.2) * x ^ ((1 : ℝ) / 2) := by
    have hy_ge : Real.exp (p.1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      calc Real.exp (p.1 : ℝ)
          = Real.exp (b * ((1 : ℝ) / 2)) := by congr 1; unfold b; ring
        _ = (Real.exp b) ^ ((1 : ℝ) / 2) := Real.exp_mul b _
        _ ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Real.exp_pos _).le hx (by norm_num)
    have hpsi := table8_psi_bound_unbounded htable8 hlast_row hpt_class p hp
      (x ^ ((1 : ℝ) / 2)) hy_ge
    have hth := Chebyshev.theta_le_psi (x ^ ((1 : ℝ) / 2))
    have habs := le_abs_self (Chebyshev.psi (x ^ ((1 : ℝ) / 2)) - x ^ ((1 : ℝ) / 2))
    linarith
  have hsum_rhs : ∑ k ∈ Finset.Icc 3 N, (1 + 1.93378e-8 : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) =
      (1 + 1.93378e-8) * BKLNW.v1.f x * x ^ ((1 : ℝ) / 3) := by
    simp only [BKLNW.v1.f, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc, ← Real.rpow_add hxpos]
    congr 2
    ring
  have hsum_lt : ∑ k ∈ Finset.Icc 3 N, Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) <
      ∑ k ∈ Finset.Icc 3 N, (1 + 1.93378e-8 : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) := by
    have hle_all : ∀ k ∈ Finset.Icc 3 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / (k : ℝ))) ≤
          (1 + 1.93378e-8 : ℝ) * x ^ ((1 : ℝ) / (k : ℝ)) :=
      fun k _ => theta_le_one_add_alpha hbuthe htable8 hlast_row hpt_class
        (Real.rpow_pos_of_pos hxpos _)
    by_cases h19 : x ^ ((1 : ℝ) / 3) ≤ (10 : ℝ) ^ (19 : ℕ)
    · refine Finset.sum_lt_sum hle_all ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      rw [Nat.cast_ofNat]
      have hlt3 := theta_lt_self_of_le_1e19 hbuthe hx13_pos h19
      nlinarith
    · by_cases h45 : Real.exp 45 ≤ x ^ ((1 : ℝ) / 3)
      · refine Finset.sum_lt_sum hle_all ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
        rw [Nat.cast_ofNat]
        exact theta_lt_one_add_alpha_of_ge_exp45 htable8 hlast_row hpt_class h45
      · refine Finset.sum_lt_sum hle_all ⟨4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rw [Nat.cast_ofNat]
        have hx13_lt : x ^ ((1 : ℝ) / 3) ≤ Real.exp 45 := (not_le.mp h45).le
        have hx14_le : x ^ ((1 : ℝ) / 4) ≤ (10 : ℝ) ^ (19 : ℕ) := by
          calc x ^ ((1 : ℝ) / 4)
              = (x ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) := by
                rw [← Real.rpow_mul hxpos.le]; norm_num
            _ ≤ (Real.exp 45) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow hx13_pos.le hx13_lt (by norm_num)
            _ = Real.exp (45 * ((3 : ℝ) / 4)) := (Real.exp_mul 45 _).symm
            _ ≤ Real.exp 40 := Real.exp_le_exp.mpr (by norm_num)
            _ ≤ (10 : ℝ) ^ (19 : ℕ) := exp_40_le_ten_pow_19
        have hlt4 := theta_lt_self_of_le_1e19 hbuthe hx14_pos hx14_le
        nlinarith
  have hfx : BKLNW.v1.f x ≤
      max (BKLNW.v1.f (Real.exp b)) (BKLNW.v1.f ((2 : ℝ) ^ (⌊b / Real.log 2⌋₊ + 1))) := by
    simpa only [Real.log_exp] using f_le_max hx0 hx
  have ha2_le : (1 + 1.93378e-8) * BKLNW.v1.f x * x ^ ((1 : ℝ) / 3) ≤
      BKLNW.v1.a₂ b * x ^ ((1 : ℝ) / 3) := by
    unfold BKLNW.v1.a₂
    have hpos : (0 : ℝ) < (1 + 1.93378e-8) := by norm_num
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfx hpos.le) hx13_pos.le
  linarith

end BKLNW.v3.Solution
