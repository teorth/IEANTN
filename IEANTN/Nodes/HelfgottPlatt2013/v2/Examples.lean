/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.HelfgottPlatt2013.v2.Conclusions

/-!
# Examples: `HelfgottPlatt2013.v2`

Consequences of `odd_up_to_8_875e30`, taken as a hypothesis.
-/

namespace HelfgottPlatt2013.v2.Examples

/-- The general form: an odd `n` in `[7, T]` is a sum of three primes. -/
example (h : HelfgottPlatt2013.v2.odd_up_to_8_875e30) (n : ℕ)
    (hn : n ∈ Finset.Icc 7 8875694145621773516800000000000) (hodd : Odd n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r :=
  h n hn hodd

/-- At the lower endpoint `n = 7`. -/
example (h : HelfgottPlatt2013.v2.odd_up_to_8_875e30) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 7 = p + q + r :=
  h 7 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ⟨3, rfl⟩

end HelfgottPlatt2013.v2.Examples
