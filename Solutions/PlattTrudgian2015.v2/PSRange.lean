/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.PlattTrudgian2015.v2.Conclusions
import IEANTN.Nodes.HiaryPatelYang.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace PT

open Complex

private theorem small_rhs {a t : ℝ} (ha : 2 ≤ a) (hat : a ≤ t) :
    0.732 * 1.12 * (0.693 + (1 - (a / 2)⁻¹)) ≤ 0.732 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  have ht : 2 ≤ t := ha.trans hat
  have ht0 : 0 < t := by linarith
  have hp : 1.12 ≤ t ^ ((1 : ℝ) / 6) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) ht0.le (by norm_num)]
    exact le_trans (by norm_num : (1.12 : ℝ) ^ (6 : ℝ) ≤ 2) ht
  have hl : 0.693 + (1 - (a / 2)⁻¹) ≤ Real.log t := by
    have ha0 : 0 < a := by linarith
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < a / 2 by positivity)
    rw [Real.log_div ha0.ne' (by norm_num)] at h
    linarith [Real.log_two_gt_d9, Real.log_le_log ha0 hat]
  exact mul_le_mul_of_nonneg_left hl (by norm_num) |>.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num))
      (Real.log_nonneg (by linarith)))

theorem assemble (h : HiaryPatelYang.v1.zeta_half_line_bound)
    (low : ∀ t : ℝ, 2 ≤ t → t ≤ 2.1 → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.568)
    (mid : ∀ t : ℝ, 2.1 ≤ t → t ≤ 2.4 → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.6)
    (high : ∀ t : ℝ, 2.4 ≤ t → t ≤ 3 → ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.7) :
    PlattTrudgian2015.v2.lemma_small_t := by
  intro t ht _
  rcases le_total t 2.1 with h₁ | h₁
  · exact (low t ht h₁).trans_lt (lt_of_lt_of_le (by norm_num) (small_rhs le_rfl ht))
  rcases le_total t 2.4 with h₂ | h₂
  · exact (mid t h₁ h₂).trans_lt (lt_of_lt_of_le (by norm_num) (small_rhs (by norm_num) h₁))
  rcases le_total t 3 with h₃ | h₃
  · exact (high t h₂ h₃).trans_lt (lt_of_lt_of_le (by norm_num) (small_rhs (by norm_num) h₂))
  refine (h t h₃).trans_lt ?_
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  gcongr
  norm_num

end PT
