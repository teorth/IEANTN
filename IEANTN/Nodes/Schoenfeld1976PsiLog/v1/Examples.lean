/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import Mathlib.Tactic.Linarith
import IEANTN.Nodes.Schoenfeld1976PsiLog.v1.Conclusions

/-!
# Examples for `Schoenfeld1976PsiLog.v1`
-/

namespace Schoenfeld1976PsiLog.v1.Examples

open IEANTN

/-- The lower estimate is already available at the smaller cutoff. -/
example (h : psi_log_lower_5_5b) (hrh : RiemannHypothesisUpTo 1894438.5122) :
    89909 - 0.0220646 * 89909 / Real.log 89909 < Chebyshev.psi 89909 := by
  have hb := h hrh 89909 le_rfl
  linarith

/-- Both endpoints of the resulting interval are strict. -/
example (h : psi_log_5_5a) (hrh : RiemannHypothesisUpTo 1894438.5122)
    (x : ℝ) (hx : 161971 ≤ x) :
    Chebyshev.psi x ∈ Set.Ioo (x - 0.0220646 * x / Real.log x)
      (x + 0.0220646 * x / Real.log x) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp (h hrh x hx)
  constructor <;> linarith

end Schoenfeld1976PsiLog.v1.Examples
