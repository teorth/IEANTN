/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v2.Conclusions

/-!
# Four strict bounds in Johnston's Theorem 3.2

Use the corrected π* threshold from `Johnston.v2`. For ψ, θ and π the
statements are unchanged from `Johnston.v1`.
-/

namespace Johnston.v4
open IEANTN Johnston.v1

/-- Theorem 3.2, the strict ψ estimate. -/
def theorem_3_2_psi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 59 ≤ x → withinRange T x →
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- Theorem 3.2, the strict θ estimate. -/
def theorem_3_2_theta : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 599 ≤ x → withinRange T x →
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ (2 : ℕ) / (8 * Real.pi)

/-- Theorem 3.2, the strict π* estimate. -/
def theorem_3_2_li_minus_riemann_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 97 ≤ x → Johnston.v1.withinRange T x →
    |riemannPrimeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

/-- Theorem 3.2, the strict π estimate. -/
def theorem_3_2_li_minus_pi : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 2657 ≤ x → withinRange T x →
    |primeCounting x - li x| < Real.sqrt x * Real.log x / (8 * Real.pi)

end Johnston.v4
