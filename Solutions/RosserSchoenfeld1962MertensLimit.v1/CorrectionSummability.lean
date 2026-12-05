/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
import IEANTN.Nodes.RosserSchoenfeld1962MertensConstant.v1.Conclusions

open Real Finset Filter
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1

namespace RS1962Limit

lemma log_le_sub_inv_half {x : ℝ} (hx : 1 ≤ x) : log x ≤ (x - x⁻¹) / 2 := by
  let f : ℝ → ℝ := fun t => (t - t⁻¹) / 2 - log t
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    have ht0 : t ≠ 0 := ne_of_gt (by linarith)
    convert! (((hasDerivAt_id t).sub ((hasDerivAt_id t).inv ht0)).div_const 2).sub
      (hasDerivAt_log ht0) using 1
    dsimp only [id_eq]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    positivity
  have h := hm (by simp) hx hx
  dsimp [f] at h
  norm_num at h
  linarith

lemma correction_bounds {x : ℝ} (hx : 2 ≤ x) :
    -(1 / (2 * x * (x - 1))) ≤ log (1 - 1 / x) + 1 / x ∧
      log (1 - 1 / x) + 1 / x ≤ 0 := by
  have hx0 : 0 < x := by linarith
  have hxm : 0 < x - 1 := by linarith
  have hq : 0 < 1 - 1 / x := by apply sub_pos.mpr; apply (div_lt_one hx0).mpr; linarith
  have hid : 1 - 1 / x = (x / (x - 1))⁻¹ := by field_simp
  have hr : 1 ≤ x / (x - 1) := (le_div_iff₀ hxm).mpr (by linarith)
  have hb := log_le_sub_inv_half hr
  have hu := log_le_sub_one_of_pos hq
  constructor
  · rw [hid, log_inv]
    have he : (x / (x - 1) - (x / (x - 1))⁻¹) / 2 - 1 / x =
        1 / (2 * x * (x - 1)) := by field_simp; ring
    linarith
  · linarith

lemma primeCorrection_nonpos (n : ℕ) : primeCorrection n ≤ 0 := by
  by_cases hp : n.Prime
  · simpa [primeCorrection, hp] using (correction_bounds (by exact_mod_cast hp.two_le)).2
  · simp [primeCorrection, hp]

lemma primeCorrection_abs_le (n : ℕ) : |primeCorrection n| ≤ 1 / (n : ℝ) ^ 2 := by
  by_cases hp : n.Prime
  · have hn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have hb := correction_bounds hn
    rw [abs_of_nonpos (primeCorrection_nonpos n)]
    unfold primeCorrection
    simp only [hp, ↓reduceIte]
    have hden : 1 / (2 * (n : ℝ) * (n - 1)) ≤ 1 / (n : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith
  · simp [primeCorrection, hp]

lemma primeCorrection_summable : Summable primeCorrection := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _
    (summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  intro n
  simpa only [Real.norm_eq_abs] using primeCorrection_abs_le n

end RS1962Limit
