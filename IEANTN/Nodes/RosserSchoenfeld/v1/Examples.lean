/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.RosserSchoenfeld.v1.Conclusions

/-!
# Examples: `RosserSchoenfeld.v1`

Consequences of Theorem 1 (`zero_free_region`) and its classical specialization
(`zero_free_region_classical`), taken as hypotheses: evaluation at the threshold `t = 21`,
evaluation at `t = 17 * exp 1` where `log (t / 17) = 1`, and containment of the classical
`1 / (R log t)` region inside the paper's wider `1 / (R log (t / 17))` region.
-/

namespace RosserSchoenfeld.v1.Examples

open IEANTN

/-- Non-vanishing on the boundary of Theorem 1 at the lower height threshold `t = 21`. -/
example (h : RosserSchoenfeld.v1.zero_free_region) :
    riemannZeta ((1 - 1 / (9.645908801 * Real.log (21 / 17)) : ℝ) +
      (21 : ℝ) * Complex.I) ≠ 0 :=
  h _ 21 le_rfl le_rfl

/-- At `t = 17 * exp 1 > 21`, `log (t / 17) = 1`, excluding zeroes with
`Re s ≥ 1 - 1 / 9.645908801`. -/
example (h : RosserSchoenfeld.v1.zero_free_region) {σ : ℝ}
    (hσ : 1 - 1 / 9.645908801 ≤ σ) :
    riemannZeta (σ + (17 * Real.exp 1 : ℝ) * Complex.I) ≠ 0 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have ht : (21 : ℝ) ≤ 17 * Real.exp 1 := by linarith
  have hlog : Real.log ((17 * Real.exp 1) / 17) = 1 := by
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.log_exp]
  refine h σ (17 * Real.exp 1) ht ?_
  simpa [hlog] using hσ

/-- Because `log (t / 17) ≤ log t` for `t ≥ 21`, any point in the classical region lies in the
paper's wider `log (t / 17)` region. -/
example (h : RosserSchoenfeld.v1.zero_free_region) {σ t : ℝ}
    (ht : 21 ≤ t) (hσ : 1 - 1 / (9.645908801 * Real.log t) ≤ σ) :
    riemannZeta (σ + t * Complex.I) ≠ 0 := by
  have hdiv_gt : (1 : ℝ) < t / 17 := by linarith
  have hlog_pos : 0 < Real.log (t / 17) := Real.log_pos hdiv_gt
  have hlog_le : Real.log (t / 17) ≤ Real.log t :=
    Real.log_le_log (by positivity) (by linarith)
  have hrec : 1 / (9.645908801 * Real.log t) ≤ 1 / (9.645908801 * Real.log (t / 17)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  exact h σ t ht (by linarith)

/-- The classical form at the lower height threshold `t = 21`. -/
example (h : RosserSchoenfeld.v1.zero_free_region_classical) :
    riemannZeta ((1 - 1 / (9.645908801 * Real.log 21) : ℝ) + (21 : ℝ) * Complex.I) ≠ 0 :=
  h _ 21 le_rfl le_rfl

end RosserSchoenfeld.v1.Examples
