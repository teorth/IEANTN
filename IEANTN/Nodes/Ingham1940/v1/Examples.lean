/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import Mathlib.Tactic.NormNum
import IEANTN.Nodes.Ingham1940.v1.Conclusions

/-!
# Examples for `Ingham1940.v1`
-/

namespace Ingham1940.v1.Examples

open IEANTN

/-- The constant is uniform in the abscissa as well as in the height. -/
example (h : zero_density) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zetaN' (1 / 2) T ≤ C * T * (Real.log T) ^ 5 ∧
      zetaN' (3 / 4) T ≤ C * T ^ (3 / 5 : ℝ) * (Real.log T) ^ 5 := by
  obtain ⟨C, hpos, bound⟩ := h
  refine ⟨C, hpos, fun T ht => ?_⟩
  constructor
  · have hb := bound (1 / 2) T le_rfl (by norm_num) ht
    rw [show 3 * (1 - (1 / 2 : ℝ)) / (2 - 1 / 2) = 1 by norm_num, Real.rpow_one] at hb
    exact hb
  · have hb := bound (3 / 4) T (by norm_num) (by norm_num) ht
    rw [show 3 * (1 - (3 / 4 : ℝ)) / (2 - 3 / 4) = 3 / 5 by norm_num] at hb
    exact hb

end Ingham1940.v1.Examples
