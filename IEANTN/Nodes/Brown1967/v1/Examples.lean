/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Brown1967.v1.Conclusions

/-!
# Examples: `Brown1967.v1`

A zero tail forces the limit in Theorem 1 to equal the inverse transform.
This checks that the error estimate controls the same limit as the convergence claim.
-/

namespace Brown1967.v1.Examples

open Filter Topology

example (h : theorem_1) (F : ℝ → ℂ) (W t : ℝ) (hi : MeasureTheory.Integrable F)
    (hw : 0 < W) (htail : (∫ ω in {ω : ℝ | 2 * Real.pi * W < |ω|}, ‖F ω‖) = 0) :
    Tendsto (samplingPartialSum F W t) atTop (𝓝 (inverseTransform F t)) := by
  obtain ⟨L, hlim, herr⟩ := h F W hi hw t
  rw [htail, mul_zero] at herr
  have heq : inverseTransform F t = L :=
    sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm herr (norm_nonneg _)))
  rw [heq]
  exact hlim

end Brown1967.v1.Examples
