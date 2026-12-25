/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Patel2020.v1.Conclusions

/-!
# Examples for `Patel2020.v1`
-/

namespace Patel2020.v1.Examples

/-- Any of the three estimates can be used without locating the crossover points. -/
example (h : zeta_one_bound) (t : ℝ) (ht : 3 ≤ t) :
    ‖riemannZeta (1 + t * Complex.I)‖ ≤ Real.log t ∧
    ‖riemannZeta (1 + t * Complex.I)‖ ≤ Real.log t / 2 + 1.93 ∧
    ‖riemannZeta (1 + t * Complex.I)‖ ≤ Real.log t / 5 + 44.02 := by
  have bounds := le_min_iff.mp (h t ht)
  exact ⟨bounds.1, le_min_iff.mp bounds.2⟩

end Patel2020.v1.Examples
