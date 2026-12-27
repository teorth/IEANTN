/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.ZeroCount.v1.Conclusions

/-!
# Examples: `ZeroCount.v1`

Consequences of Lemma B.1 (`rvm_error_small`, `rvm_error_bound`), taken as hypotheses. At
`t = 2π e^k` the main term is `e^k (k - 1) + 7/8`, so the count can be read off directly.
-/

namespace ZeroCount.v1.Examples

open Real

/-- At `t = 2π e^k` the main term is exactly `e^k (k - 1) + 7/8`. -/
private lemma rvmMain_two_pi_exp (k : ℝ) :
    ZeroCount.v1.rvmMain (2 * π * exp k) = exp k * (k - 1) + 7 / 8 := by
  have hpi : (2 * π) ≠ 0 := by positivity
  unfold ZeroCount.v1.rvmMain
  rw [show 2 * π * exp k / (2 * π) = exp k by field_simp, log_exp]
  ring

/-- The small-range half pins the count at height `2π e² ≈ 46.4` between `7.26` and `9.27`
(the true count is `8`). -/
example (h : ZeroCount.v1.rvm_error_small) :
    7.26 < ZeroCount.v1.zetaNClosed (2 * π * exp 2) ∧
      ZeroCount.v1.zetaNClosed (2 * π * exp 2) < 9.27 := by
  have h22 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have hlo := exp_one_gt_d9
  have hhi := exp_one_lt_d9
  have he2lo : 7.389 < exp 2 := by rw [h22]; nlinarith
  have he2hi : exp 2 < 7.39 := by rw [h22]; nlinarith
  have hpi := pi_lt_d2
  have ht : 2 * π * exp 2 ≤ 280 := by nlinarith [pi_pos, exp_pos 2]
  have H := abs_lt.mp (h _ (by positivity) ht)
  rw [rvmMain_two_pi_exp] at H
  constructor <;> linarith [H.1, H.2]

/-- Two applications of the small-range half: more than `5` zeroes, with multiplicity, have
ordinate in `(2π e, 2π e²]`, roughly `(17.1, 46.4]` (the true number is `7`). -/
example (h : ZeroCount.v1.rvm_error_small) :
    5.38 < ZeroCount.v1.zetaNClosed (2 * π * exp 2) -
      ZeroCount.v1.zetaNClosed (2 * π * exp 1) := by
  have h22 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
  have hlo := exp_one_gt_d9
  have hhi := exp_one_lt_d9
  have he2lo : 7.389 < exp 2 := by rw [h22]; nlinarith
  have he2hi : exp 2 < 7.39 := by rw [h22]; nlinarith
  have hpi := pi_lt_d2
  have ht2 : 2 * π * exp 2 ≤ 280 := by nlinarith [pi_pos, exp_pos 2]
  have ht1 : 2 * π * exp 1 ≤ 280 := by nlinarith [pi_pos, exp_pos 1]
  have H2 := abs_lt.mp (h _ (by positivity) ht2)
  have H1 := abs_lt.mp (h _ (by positivity) ht1)
  rw [rvmMain_two_pi_exp] at H1 H2
  linarith [H1.2, H2.1]

end ZeroCount.v1.Examples
