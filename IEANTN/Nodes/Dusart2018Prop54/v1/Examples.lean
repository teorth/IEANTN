/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Dusart2018Prop54.v1.Conclusions

/-!
# Examples: `Dusart2018Prop54.v1`

Consequences of `proposition_5_4`, taken as a hypothesis: for `x ≥ 89693`,
there is a prime `p` with `x < p ≤ x + x / (log x) ^ 3`.
-/

namespace Dusart2018Prop54.v1.Examples

/-- At the threshold `89693`. -/
example (h : Dusart2018Prop54.v1.proposition_5_4) :
    ∃ p : ℕ, Nat.Prime p ∧ (89693 : ℝ) < p ∧
      (p : ℝ) ≤ 89693 + 89693 / (Real.log 89693) ^ (3 : ℝ) :=
  h 89693 le_rfl

/-- Unpacked form at a general `x ≥ 89693`. -/
example (h : Dusart2018Prop54.v1.proposition_5_4) (x : ℝ) (hx : x ≥ 89693) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p : ℝ) ≤ x + x / (Real.log x) ^ (3 : ℝ) :=
  h x hx

/-- Existence of a prime strictly above any `x ≥ 89693`. -/
example (h : Dusart2018Prop54.v1.proposition_5_4) (x : ℝ) (hx : x ≥ 89693) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p := by
  obtain ⟨p, hp, hlt, -⟩ := h x hx
  exact ⟨p, hp, hlt⟩

end Dusart2018Prop54.v1.Examples
