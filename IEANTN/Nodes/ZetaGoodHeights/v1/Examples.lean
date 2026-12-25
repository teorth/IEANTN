/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import Mathlib.Tactic.NormNum
import IEANTN.Nodes.ZetaGoodHeights.v1.Conclusions

/-!
# Examples for `ZetaGoodHeights.v1`
-/

namespace ZetaGoodHeights.v1.Examples

/-- The two ends of the horizontal segment share the ordinate and the implied constant. -/
example (h : lemma_12_2) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∃ y ∈ Set.Icc T (T + 1),
      ∀ σ : ℝ, σ = -1 ∨ σ = 2 →
        riemannZeta (σ + y * Complex.I) ≠ 0 ∧
          ‖deriv riemannZeta (σ + y * Complex.I) / riemannZeta (σ + y * Complex.I)‖ ≤
            C * Real.log T ^ 2 := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun T hT => ?_⟩
  obtain ⟨y, hy, hseg⟩ := hC T hT
  refine ⟨y, hy, fun σ hσ => hseg σ ?_⟩
  rcases hσ with rfl | rfl <;> norm_num [Set.mem_Icc]

end ZetaGoodHeights.v1.Examples
