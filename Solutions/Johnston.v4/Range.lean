/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

namespace Johnston.v4

open IEANTN Real

private lemma log_step {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : c ≤ a) :
    c * (log b - log a) ≤ b - a := by
  have hb := ha.trans_le hab
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  calc
    _ ≤ a * (log b - log a) := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (log_le_log ha hab))
    _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
    _ = _ := by rw [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one]

/-- Compare logarithms of the quotients. Each further log contracts the increment. -/
private lemma range_mono {x y : ℝ} (hx : 0 < x) (h4 : 4 ≤ log x) (hxy : x ≤ y) :
    x / (log x * log (log x) ^ 2) ≤ y / (log y * log (log y) ^ 2) := by
  have hy := hx.trans_le hxy
  have h := log_le_log hx hxy
  have lx : 0 < log x := by linarith
  have ly := lx.trans_le h
  have hh := log_le_log lx h
  have h1 : 1 ≤ log (log x) := (le_log_iff_exp_le lx).mpr (by linarith [exp_one_lt_three])
  have llx : 0 < log (log x) := by linarith
  have lly := llx.trans_le hh
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div hx.ne' (by positivity), log_div hy.ne' (by positivity),
    log_mul lx.ne' (by positivity), log_mul ly.ne' (by positivity), log_pow, log_pow]
  push_cast
  linarith [log_step lx h h4, log_step llx hh h1]

private lemma log_four_of_59 {x : ℝ} (hx : 59 ≤ x) : 4 ≤ log x := by
  apply le_trans _ (log_le_log (by norm_num : (0 : ℝ) < 59) hx)
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 ^ 6 / 59)
  rw [log_div (by norm_num) (by norm_num), log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

lemma mono {x y T : ℝ} (hx : 59 ≤ x) (hy : x ≤ y) (hw : Johnston.v1.withinRange T y) :
    Johnston.v1.withinRange T x := by
  have h0 : 0 < x := by linarith
  have hy0 := h0.trans_le hy
  have h4 := log_four_of_59 hx
  have hl : 0 < log x := by linarith
  have hy4 := h4.trans (log_le_log h0 hy)
  have hly : 0 < log y := by linarith
  unfold Johnston.v1.withinRange at *
  apply le_trans _ hw
  have : 0 < log (log y) := log_pos (by linarith)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, sq_sqrt (div_pos h0 hl).le, mul_pow, div_pow, sq_sqrt (div_pos hy0 hly).le]
  convert mul_le_mul_of_nonneg_left (range_mono h0 h4 hy) (sq_nonneg (9.06 : ℝ)) using 1 <;> ring

end Johnston.v4
