/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.KadiriLumley.v2.Conclusions

/-!
# Examples: `KadiriLumley.v2`

Consequences of `prime_in_interval_above_exp_59`, taken as a hypothesis.
The interval is open on the right: the prime is strictly below `x`.
-/

namespace KadiriLumley.v2.Examples

open Real

/-- At the threshold itself there is a prime in
`(exp 59 * (1 - 1/1946282821), exp 59)`. -/
example (h : KadiriLumley.v2.prime_in_interval_above_exp_59) :
    ∃ p : ℕ, Nat.Prime p ∧
      exp 59 * (1 - 1 / 1946282821) < p ∧ (p : ℝ) < exp 59 :=
  h (exp 59) le_rfl

/-- The same open interval at a general `x ≥ exp 59`. -/
example (h : KadiriLumley.v2.prime_in_interval_above_exp_59) (x : ℝ)
    (hx : exp 59 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 1946282821) < p ∧ (p : ℝ) < x :=
  h x hx

/-- In particular every such `x` has a prime strictly below it. -/
example (h : KadiriLumley.v2.prime_in_interval_above_exp_59) (x : ℝ)
    (hx : exp 59 ≤ x) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : ℝ) < x := by
  obtain ⟨p, hp, -, hlt⟩ := h x hx
  exact ⟨p, hp, hlt⟩

end KadiriLumley.v2.Examples
