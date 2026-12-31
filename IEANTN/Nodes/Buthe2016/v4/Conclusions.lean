/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-! # Büthe's Theorem 2 from the intermediate ψ estimate (7.3) -/

namespace Buthe2016.v4

/-- **Theorem 2, the `ψ` estimate.** If the Riemann hypothesis holds up to height `T`, then
`|ψ(x) − x| ≤ √x (log x)² / (8π)` for every `x > 59` within range.

This is Schoenfeld's bound, obtained from a partial verification rather than from the full Riemann
hypothesis. -/
def theorem_2_psi : Prop :=
  ∀ T : ℝ, IEANTN.RiemannHypothesisUpTo T → ∀ x : ℝ, 59 < x → Buthe2016.v1.withinRange T x →
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- **Theorem 2, the `θ` estimate.** `|θ(x) − x| ≤ √x (log x)² / (8π)` for every `x > 599` within
range, under a verification to height `T`.

Note the threshold is `599`, not the `59` of the `ψ` estimate. -/
def theorem_2_theta : Prop :=
  ∀ T : ℝ, IEANTN.RiemannHypothesisUpTo T → ∀ x : ℝ, 599 < x → Buthe2016.v1.withinRange T x →
    |Chebyshev.theta x - x| ≤ Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

end Buthe2016.v4
