/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Choosing a verified height in Johnston's weak range -/

namespace Johnston.v3

open IEANTN Real

/-- Use the better of the supplied and Platt-Trudgian heights, capped at `√x`. -/
lemma height (hp : PlattTrudgian.v1.rh_up_to) {x a K T : ℝ}
    (hx : 10 ^ (19 : ℕ) ≤ x) (ha : 1 ≤ a) (hk : 1.16 ≤ a * K)
    (hr : RiemannHypothesisUpTo T) (hw : Johnston.v1.withinWeakRange K T x) :
    ∃ H : ℝ, 10 ^ (7 : ℕ) ≤ H ∧ RiemannHypothesisUpTo H ∧ H ≤ Real.sqrt x ∧
      Real.sqrt x / H ≤ 0.15 * a * Real.log x ^ 2 := by
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx
  have hs : 10 ^ (7 : ℕ) ≤ √x :=
    (le_sqrt (by norm_num) hx0).2 (le_trans (by norm_num) hx)
  let M := max T (3 * 10 ^ (12 : ℕ))
  let H := min (√x) M
  have hH : 10 ^ (7 : ℕ) ≤ H := le_min hs (le_max_of_le_right (by norm_num))
  refine ⟨H, hH, ?_, min_le_left _ _, ?_⟩
  · have hM : RiemannHypothesisUpTo M := by
      rcases le_total T (3 * 10 ^ (12 : ℕ)) with h | h
      · rwa [show M = _ from max_eq_right h]
      · rwa [show M = _ from max_eq_left h]
    refine ⟨fun ⟨s, hRe, ⟨hlo, hhi⟩, hz⟩ => hM.false ?_⟩
    exact ⟨s, hRe, ⟨hlo, hhi.trans (min_le_right _ _)⟩, hz⟩
  have hl : 40 ≤ log x := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 60) (le_trans (by norm_num) hx)
    rw [log_pow] at h
    norm_num at h
    linarith only [h, log_two_gt_d9]
  have hl0 : 0 < log x := lt_of_lt_of_le (by norm_num) hl
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hH)).2
  rcases le_total (√x) M with h | h
  · rw [show H = √x from min_eq_left h]
    apply le_mul_of_one_le_left (sqrt_nonneg _)
    calc
      (1 : ℝ) ≤ 0.15 * 1 * 40 ^ 2 := by norm_num
      _ ≤ 0.15 * a * log x ^ 2 := by gcongr
  rw [show H = M from min_eq_right h]
  have h6 : 6 ≤ √(log x) :=
    (le_sqrt (by norm_num) hl0.le).2 (le_trans (by norm_num) hl)
  have hc : 1 ≤ 0.15 * (a * K) * √(log x) := by
    calc
      (1 : ℝ) ≤ 0.15 * 1.16 * 6 := by norm_num
      _ ≤ 0.15 * (a * K) * √(log x) := by gcongr
  have hfactor : √(x / log x ^ 3) * (log x * √(log x)) = √x := by
    rw [sqrt_div hx0, pow_succ (log x) 2, sqrt_mul (sq_nonneg _), sqrt_sq hl0.le,
      div_mul_cancel₀ _ (by positivity)]
  calc
    √x ≤ 0.15 * (a * K) * √(log x) * √x := le_mul_of_one_le_left (sqrt_nonneg x) hc
    _ = 0.15 * a * log x ^ 2 * (K * √(x / log x ^ 3)) := by
      rw [← hfactor]
      linear_combination 0.15 * a * K * √(x / log x ^ 3) * log x * (sq_sqrt hl0.le)
    _ ≤ 0.15 * a * log x ^ 2 * M :=
      mul_le_mul_of_nonneg_left (le_max_of_le_left hw) (by positivity)

end Johnston.v3
