/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5.v1.Conclusions

/-!
# The small upper range in Rosser–Schoenfeld (1962), Theorem 5

The numerical bound with the explicit rational `653/2500 = 0.2612` is unconditional.
Its use for the historical Theorem 5 still requires a lower bound on the same constant `B`
as in Theorem 20 and Lemma 13. No such bound on B, limit identification, or series identity
is assumed silently or established by this node. The inclusive prime sum is exactly the
definition used by the completed Theorem 5 reductions.
-/

open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)

namespace RosserSchoenfeld1962Theorem5Finite.v1

/-- The nonconstant part of the upper bound in (3.18). -/
noncomputable def upperMain (x : ℝ) : ℝ :=
  Real.log (Real.log x) + 1 / (2 * Real.log x ^ 2)

/-- The upper comparison function is strictly increasing throughout `3 ≤ x`. -/
def upper_main_strictMonoOn : Prop := StrictMonoOn upperMain (Set.Ici 3)

/-- A reusable reduction to the left endpoint and the primes. Nonprime integer endpoints
and the real intervals between integers require no additional numerical checks. -/
def endpoint_reduction : Prop :=
  ∀ a b : ℕ, 3 ≤ a → ∀ B : ℝ,
    (∀ n : ℕ, a ≤ n → n ≤ b → (n = a ∨ n.Prime) →
      primeReciprocalSum n < upperMain n + B) →
    ∀ x : ℝ, a ≤ x → x < b + 1 → primeReciprocalSum x < upperMain x + B

/-- An unconditional numerical bound on the small interval needed for Theorem 5 (3.18).
The rational 0.2612 is a comparison constant, not a definition or approximation axiom for B. -/
def numerical_upper_bound : Prop :=
  ∀ x : ℝ, 286 ≤ x → x < 681 →
    primeReciprocalSum x < Real.log (Real.log x) + 653 / 2500 + 1 / (2 * Real.log x ^ 2)

/-- The missing small upper range in the Theorem 5 assembly, conditional only on the
explicit lower bound `0.2612 ≤ B`. The supplied B is unchanged in the conclusion. -/
def upper_bound_from_constant_lower : Prop :=
  ∀ B : ℝ, 653 / 2500 ≤ B → ∀ x : ℝ, 286 ≤ x → x < 681 →
    primeReciprocalSum x < Real.log (Real.log x) + B + 1 / (2 * Real.log x ^ 2)

end RosserSchoenfeld1962Theorem5Finite.v1
