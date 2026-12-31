/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v1.Conclusions

/-!
# Johnston, Theorem 4.1 for ψ, θ, π* and π

These four lines of `Johnston.v1` admit another proof. The first two columns
of Table 2 satisfy `a ≥ 1` and `a K ≥ 1.16`. In the large range this lets us
absorb the term `π x / (H - 1)` in Chirre and Helfgott's Corollary 1.2.
Capping `H` at `√x` keeps the logarithmic term small too.
-/

namespace Johnston.v3

open IEANTN Johnston.v1

/-- Theorem 4.1, the ψ bound for every row of Table 2. -/
def theorem_4_1_psi : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 3 ≤ x →
    withinWeakRange K T x →
      |Chebyshev.psi x - x| < a * Real.sqrt x * (Real.log x) ^ (2 : ℕ)

/-- Theorem 4.1, the θ bound for every row of Table 2. -/
def theorem_4_1_theta : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 3 ≤ x →
    withinWeakRange K T x →
      |Chebyshev.theta x - x| < a * Real.sqrt x * (Real.log x) ^ (2 : ℕ)

/-- Theorem 4.1, the π* bound for every row of Table 2. -/
def theorem_4_1_li_minus_riemann_pi : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 2 ≤ x →
    withinWeakRange K T x →
      |riemannPrimeCounting x - li x| < a * Real.sqrt x * Real.log x

/-- Theorem 4.1, the π bound for every row of Table 2. -/
def theorem_4_1_li_minus_pi : Prop :=
  ∀ a K : ℝ, (a, K) ∈ table2 → ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 2 ≤ x →
    withinWeakRange K T x →
      |primeCounting x - li x| < a * Real.sqrt x * Real.log x

end Johnston.v3
