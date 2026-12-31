/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Nodes.Buthe2016.v4.Conclusions
import IEANTN.Nodes.Buthe2016Psi.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962.v4.Conclusions

import Initial
import Right
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Büthe's Theorem 2 from (7.3)

Use right continuity at the jumps of ψ as in `Buthe2016Repair.v1`. For θ the
upper estimate follows at once, but the lower estimate needs all the slack
from the `−3` in (7.3), or a different estimate at small arguments.
-/

open Real Buthe2016.v4

theorem Buthe2016.v4.challenge_theorem_2_psi
    (buthe2016psi_v1_strong_psi : Buthe2016Psi.v1.strong_psi) :
    Buthe2016.v4.theorem_2_psi := by
  intro T hT x hx hr
  rcases lt_or_ge x 5000 with h | h
  · exact psi_initial hx h
  rw [abs_sub_comm]
  apply (Buthe2016Repair.v1.right_limit buthe2016psi_v1_strong_psi T hT x h hr).trans
  have hl := log_nonneg (show 1 ≤ x by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc, sq]
  gcongr
  linarith

theorem Buthe2016.v4.challenge_theorem_2_theta
    (buthe2016psi_v1_strong_psi : Buthe2016Psi.v1.strong_psi)
    (buthe_v4_theorem_2_theta : Buthe.v4.theorem_2_theta)
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36) :
    Buthe2016.v4.theorem_2_theta := by
  intro T hT x hx hr
  have hψ := challenge_theorem_2_psi buthe2016psi_v1_strong_psi T hT x (by linarith) hr
  rcases le_or_gt x 1427 with h | h
  · exact theta_initial hx h
  refine abs_le.mpr ⟨?_, (sub_le_sub_right (Chebyshev.theta_le_psi x) x).trans (abs_le.mp hψ).2⟩
  rw [neg_le, neg_sub]
  rcases le_or_gt x (10 ^ 19) with hu | hu
  · apply (buthe_v4_theorem_2_theta x h hu).trans
    have hl : 7 ≤ log x := by
      have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4 * 3 ^ 4) (show 2 ^ 4 * 3 ^ 4 ≤ x by linarith)
      rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow] at hl
      norm_num at hl
      linarith [log_two_gt_d9, log_three_gt_d9]
    rw [le_div_iff₀ (by positivity), mul_comm (1.94 : ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    nlinarith [pi_lt_d4]
  have hl : 12 ≤ log x := by
    have hl := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 19) (show 2 ^ 19 ≤ x by linarith)
    rw [log_pow] at hl
    norm_num at hl
    linarith [log_two_gt_d9]
  have hs := (abs_le.mp (Buthe2016Repair.v1.right_limit
    buthe2016psi_v1_strong_psi T hT x (by linarith) hr)).2
  have hb := rosserschoenfeld1962_v4_equation_3_36 x (by linarith)
  have hm := mul_le_mul_of_nonneg_left (show 1.42620 * (8 * π) ≤ 3 * log x by
    linarith [pi_lt_d4]) (sqrt_nonneg x)
  rw [le_div_iff₀ (by positivity)] at hs ⊢
  have hb' := mul_le_mul_of_nonneg_right hb.le (show 0 ≤ 8 * π by positivity)
  linarith
