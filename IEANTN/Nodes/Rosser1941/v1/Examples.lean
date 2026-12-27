/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import IEANTN.Nodes.ZeroCount.v1.Conclusions

/-!
# Examples: `Rosser1941.v1`

Consequences of Theorem 19 (`theorem_19`), taken as a hypothesis: the weaker
`(1/5) log t + 2` form that Chirre and Helfgott use (`ZeroCount.v1.rvm_error_bound`) above
`exp 9`, and the lower half of the bound forcing infinitely many zeroes in the upper half-plane.
-/

namespace Rosser1941.v1.Examples

open Real IEANTN

/-- Above `exp 9`, Theorem 19 gives Chirre and Helfgott's `|Q(t)| ≤ (1/5) log t + 2`, in the
same closed-count convention as `ZeroCount.v1`. -/
example (h : Rosser1941.v1.theorem_19) (t : ℝ) (ht : exp 9 ≤ t) :
    |ZeroCount.v1.zetaNClosed t - ZeroCount.v1.rvmMain t| ≤ 1 / 5 * log t + 2 := by
  have h10 : (10 : ℝ) ≤ exp 9 := by linarith [add_one_le_exp (9 : ℝ)]
  have ht0 : 0 < t := by linarith
  have hL : 9 ≤ log t := (le_log_iff_exp_le ht0).2 ht
  have hLL : log (log t) ≤ log t / 8 + log 8 - 1 := by
    have h1 := log_le_sub_one_of_pos (show 0 < log t / 8 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h1
    linarith
  have h8 : log 8 < 2.0795 := by
    have : log (8 : ℝ) = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    rw [this]; linarith [log_two_lt_d9]
  have H := h t (by linarith)
  unfold ZeroCount.v1.zetaNClosed ZeroCount.v1.rvmMain
  linarith

/-- The lower half of Theorem 19 forces `N(T)` past any bound: `ζ` has infinitely many zeroes
with positive imaginary part. -/
example (h : Rosser1941.v1.theorem_19) (M : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ M < zetaZeroesSum Set.univ (Set.Ioc 0 T) (fun _ ↦ (1 : ℝ)) := by
  set y : ℝ := |M| + 3 with hy
  have hy3 : 3 ≤ y := by have := abs_nonneg M; linarith
  have hMy : M ≤ y - 3 := by have := le_abs_self M; linarith
  have hpi : 0 < 2 * π := by positivity
  have hey : y + 1 ≤ exp y := by linarith [add_one_le_exp y]
  set T : ℝ := 2 * π * exp y with hT
  have hTpi : T / (2 * π) = exp y := by rw [hT]; field_simp
  have h2pi : 2 * π < 7 := by linarith [pi_lt_d2]
  have h2pi' : 6 < 2 * π := by linarith [pi_gt_three]
  have hT2 : 2 ≤ T := by
    have : 6 * 1 ≤ 2 * π * exp y := by
      apply mul_le_mul h2pi'.le (by linarith) (by norm_num) hpi.le
    linarith
  have hT0 : 0 < T := by linarith
  -- `log T ≤ y + 2`, from `T < 7 exp y < exp (y + 2)`.
  have hlogT : log T ≤ y + 2 := by
    rw [log_le_iff_le_exp hT0, exp_add]
    have he2 : (7 : ℝ) ≤ exp 2 := by
      have := exp_one_gt_d9
      have h22 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
    rw [hT]
    nlinarith [exp_pos y]
  have hlogT0 : 0 < log T := log_pos (by linarith)
  have hll : log (log T) ≤ log T - 1 := log_le_sub_one_of_pos hlogT0
  have H := (abs_lt.mp (h T hT2)).1
  rw [hTpi, log_exp] at H
  refine ⟨T, hT2, ?_⟩
  have hmain : (y + 1) * (y - 1) ≤ exp y * (y - 1) :=
    mul_le_mul_of_nonneg_right hey (by linarith)
  nlinarith

end Rosser1941.v1.Examples
