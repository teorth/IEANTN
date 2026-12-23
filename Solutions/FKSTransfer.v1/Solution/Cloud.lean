/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Two common estimates for the near strip

The weight superlevel sets lie in open rectangles. At width two the remaining
weight is small enough to use the density estimate on the whole strip.
-/

noncomputable section
namespace FKSTransfer.v1.Cloud
open Real

/-- The right side of `FKSInputs.v1.density_bound`, with log-height cutoff `u`. -/
def density (σ u : ℝ) : ℝ :=
  17.4194 * exp (8 / 3 * (1 - σ) * u) * u ^ (5 - 2 * σ) + 2.9089 * u ^ 2

/-- Log weight of a point with real part `β` and log height `t`, after removing
`exp (-2L)`. The scale is `L = √(log x / 5.5666305)` in the application. -/
def score (L β t : ℝ) : ℝ := 2 * L + 5.5666305 * L ^ 2 * (β - 1) - t

/-- Left edge of a rectangle with top edge at `w * L`. -/
def edge (L w : ℝ) : ℝ := 1 - w / (5.5666305 * L)

/-- Outside the rectangle the score is at most this threshold. -/
def cut (L w : ℝ) : ℝ := -(w - 1) ^ 2 / w * L

/-- The zero-free boundary forces both a global maximum score of zero and
localization in a rectangle whenever the score exceeds `cut L w`. -/
lemma localize {L w β t : ℝ} (hl : 0 < L) (hw : 1 ≤ w) (ht : 0 < t)
    (hf : β ≤ 1 - 1 / (5.5666305 * t)) :
    score L β t ≤ 0 ∧ (cut L w < score L β t → edge L w < β ∧ t < w * L) := by
  have wp : 0 < w := by linarith
  have h : score L β t ≤ 2 * L - L ^ 2 / t - t := by
    unfold score
    calc
      _ ≤ 2 * L + 5.5666305 * L ^ 2 * ((1 - 1 / (5.5666305 * t)) - 1) - t := by gcongr
      _ = _ := by field_simp; ring
  constructor
  · apply h.trans
    field_simp
    nlinarith [sq_nonneg (L - t)]
  intro he
  unfold cut at he
  have h' := he.trans_le h
  field_simp at h'
  have prod : 0 < (w * L - t) * (w * t - L) := by linarith only [h']
  have h1 : 0 < w * t - L := by
    by_contra! hb
    have ha : 0 ≤ w * L - t := by nlinarith
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha hb)) prod
  refine ⟨?_, sub_pos.mp (pos_of_mul_pos_left prod h1.le)⟩
  unfold score at he
  field_simp at he
  unfold edge
  field_simp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ w * L by positivity)
  linarith only [he, h1]

lemma logSmall {L : ℝ} (hl : 180 ≤ L) : log (2 * L) ≤ 0.04 * L := by
  have he : exp 1 ≤ 360 := exp_one_lt_three.le.trans (by norm_num)
  have ht := log_div_self_antitoneOn he (he.trans (show 360 ≤ 2 * L by linarith)) (by linarith)
  have hu : log 360 ≤ 6 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := le_trans (by norm_num : (360 : ℝ) ≤ 2.7182818283 ^ 6)
      (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 6)
    rw [exp_one_pow] at h; norm_num at h; exact h
  change log (2 * L) / (2 * L) ≤ log 360 / 360 at ht
  rw [div_le_iff₀ (by linarith : 0 < 2 * L)] at ht
  nlinarith

/-- At the last threshold even the whole strip costs at most one. -/
lemma tail_bound {L : ℝ} (hl : 180 ≤ L) :
    exp (cut L 2) * density 0.99 (4 * L) ≤ 1 := by
  have hp : 0 < L := by linarith
  have ht : log (4 * L) ≤ 0.05 * L := by
    rw [show (4 : ℝ) * L = 2 * (2 * L) by ring, log_mul (by norm_num) (by positivity)]
    linarith [logSmall hl, log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  unfold density cut
  rw [show -(2 - 1 : ℝ) ^ 2 / 2 * L = -(L / 2) by ring, exp_neg,
    inv_mul_le_iff₀ (by positivity), mul_one,
    rpow_def_of_pos (by positivity), mul_assoc 17.4194, ← exp_add]
  have h1 : exp (8 / 3 * (1 - 0.99) * (4 * L) + log (4 * L) * (5 - 2 * 0.99))
    ≤ exp (0.3 * L) := exp_le_exp.mpr (by linarith)
  have h2 : (4 * L) ^ 2 ≤ exp (0.3 * L) := by
    rw [← exp_log (show 0 < 4 * L by positivity), ← exp_nat_mul, exp_le_exp]; norm_num; linarith
  have h3 : 21 * exp (0.3 * L) ≤ exp (L / 2) := by
    rw [show L / 2 = 0.2 * L + 0.3 * L by ring, exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (0.2 * L)]) (exp_pos _).le
  linarith only [h1, h2, h3, exp_pos (0.3 * L)]

end FKSTransfer.v1.Cloud
