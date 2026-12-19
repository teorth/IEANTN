/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Sneiderman
-/
import IEANTN.Nodes.FKS.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2021.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Platt–Trudgian (2021), Theorem 1, from the FKS classical bound

We use `FKS.v1.psi_classical_bound`. The proof of the v3 bound uses
`BKLNW.v1.table8_psi_bound_above`, which already depends on the numerical
conclusion of Platt–Trudgian's Theorem 1.

For `y = log x / 5.573412` and `z = log x / 5.5666305`, each row gives
`1 ≤ y ≤ z ≤ 1.5 y`. The coefficient comparison uses `121.096 · 1.5² < 350 ≤ A`.

For the numerical bounds we use `e ≥ 2.7` and an integer lower bound for
`2 √(X / 5.5666305)` on each row.
-/

namespace IEANTN.Bridges.PlattTrudgian2021
open IEANTN Real _root_.PlattTrudgian2021.v1

private theorem row_bounds {X A B C ε : ℝ} (h : (X, A, B, C, ε) ∈ table1) :
    30 ≤ X ∧ 350 ≤ A ∧ 3 / 2 ≤ B ∧ C ≤ 2 ∧
    ∃ m : ℕ, 3 ≤ (m : ℝ) ∧ (m / 2 : ℝ) ^ 2 * 5.5666305 ≤ X ∧
      121.096 * (m / 2 : ℝ) ^ 3 ≤ ε * (2.7 : ℝ) ^ m := by
  simp only [table1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · exact ⟨26, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨46, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨65, by norm_num⟩
  · exact ⟨70, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨80, by norm_num⟩
  · exact ⟨84, by norm_num⟩

/-- Each of the ten classical bounds follows throughout its stated range. -/
theorem classical_of_fks (fks : FKS.v1.psi_classical_bound) :
    _root_.PlattTrudgian2021.v1.theorem_1_classical := by
  intro X A B C ε hr x hx
  obtain ⟨hX, hA, hB, hC, _⟩ := row_bounds hr
  have hxpos := (Real.exp_pos _).trans_le hx
  have hlog : 30 ≤ log x := hX.trans ((Real.le_log_iff_exp_le hxpos).mpr hx)
  let y := log x / 5.573412
  let z := log x / 5.5666305
  have hy : 1 ≤ y := by unfold y; norm_num; linarith
  have hyz : y ≤ z := by unfold y z; norm_num; linarith
  have hz : z ≤ 1.5 * y := by unfold z y; norm_num; linarith
  have hy0 : 0 ≤ y := by linarith
  have hpow : (1.5 : ℝ) ^ (3 / 2 : ℝ) ≤ 1.5 ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  apply (fks x ((Real.exp_le_exp.mpr hX).trans hx)).trans
  unfold admissibleBound
  apply mul_le_mul _ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (mul_nonneg (by linarith) (Real.rpow_nonneg hy0 _))
  · calc
      _ ≤ 121.096 * (1.5 * y) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy0.trans hyz) hz (by norm_num))
          (by norm_num)
      _ = 121.096 * 1.5 ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hy0, mul_assoc]
      _ ≤ A * y ^ B := mul_le_mul (by linarith)
        (Real.rpow_le_rpow_of_exponent_le hy hB) (Real.rpow_nonneg hy0 _) (by linarith)
  · have hs := Real.rpow_le_rpow hy0 hyz (by norm_num : (0 : ℝ) ≤ 1 / 2)
    change -2 * z ^ (1 / 2 : ℝ) ≤ -C * y ^ (1 / 2 : ℝ)
    linarith [mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hy0 (1 / 2 : ℝ))]

/-- Bound the exponential tail using the tangent inequality for exp. -/
private theorem tail_bound {s m : ℝ} (hm : 3 ≤ m) (hs : m / 2 ≤ s) :
    s ^ 3 * exp (-2 * s) ≤ (m / 2) ^ 3 * exp (-m) := by
  let t := (2 * s - m) / 3
  have ht : 0 ≤ t := by unfold t; linarith
  have h : s ≤ m / 2 * exp t := by
    have hst : s = (m + 3 * t) / 2 := by unfold t; ring
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (by linarith : 0 ≤ m),
      mul_le_mul_of_nonneg_right hm ht]
  calc
    _ ≤ (m / 2 * exp t) ^ 3 * exp (-2 * s) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) h 3) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      unfold t
      push_cast
      ring

/-- The numerical bound in each row holds for every `x ≥ exp X`. -/
theorem numerical_of_fks (fks : FKS.v1.psi_classical_bound) :
    _root_.PlattTrudgian2021.v1.theorem_1_numerical := by
  intro X A B C ε hr x hx
  obtain ⟨hX, _, _, _, m, hm, hmx, he⟩ := row_bounds hr
  have hxpos := (exp_pos _).trans_le hx
  have hlog := (Real.le_log_iff_exp_le hxpos).mpr hx
  let z := log x / 5.5666305
  have hz : (m / 2 : ℝ) ^ 2 ≤ z := (le_div_iff₀ (by norm_num : (0 : ℝ) < 5.5666305)).mpr
    (hmx.trans hlog)
  have h32 : z ^ (3 / 2 : ℝ) = √z ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ((sq_nonneg _).trans hz)]
    norm_num
  apply (fks x ((Real.exp_le_exp.mpr hX).trans hx)).trans
  unfold admissibleBound
  rw [h32, ← sqrt_eq_rpow, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (tail_bound hm (Real.le_sqrt_of_sq_le hz))
    (by norm_num : (0 : ℝ) ≤ 121.096)).trans
  rw [← mul_assoc, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hep : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : (0 : ℝ) ≤ 121.096 * (m / 2 : ℝ) ^ 3).trans he) (by positivity)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hep
  rw [← mul_one (m : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) m

end IEANTN.Bridges.PlattTrudgian2021
