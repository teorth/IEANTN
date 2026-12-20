/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-!
# Büthe's intermediate ψ estimate in the proof of Theorem 2

Restrict to nonintegers so the endpoint convention for ψ is immaterial. This is not the
weaker `Buthe2016.v1.theorem_2_psi`, which lacks the saving of 3.
-/

namespace Buthe2016Psi.v1
open IEANTN Real

def strong_psi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 5000 ≤ x →
    (∀ n : ℕ, x ≠ (n : ℝ)) → Buthe2016.v1.withinRange T x →
    |x - Chebyshev.psi x| ≤ √x * log x * (log x - 3) / (8 * π)

end Buthe2016Psi.v1
