/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Saouter1998.v2.Conclusions

/-!
# Examples: `Saouter1998.v2`

Consequences of `odd_up_to_1e20`, taken as a hypothesis: every odd `n` in
`[7, 10 ^ 20]` is a sum of three primes.
-/

namespace Saouter1998.v2.Examples

/-- The general form: an odd `n` in `[7, 10 ^ 20]` is a sum of three primes. -/
example (h : Saouter1998.v2.odd_up_to_1e20) (n : ℕ)
    (hn : n ∈ Finset.Icc 7 (10 ^ 20)) (hodd : Odd n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r :=
  h n hn hodd

/-- At the lower endpoint `n = 7`. -/
example (h : Saouter1998.v2.odd_up_to_1e20) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 7 = p + q + r :=
  h 7 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ⟨3, rfl⟩

/-- At the largest odd integer in range, `10 ^ 20 - 1`. -/
example (h : Saouter1998.v2.odd_up_to_1e20) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      10 ^ 20 - 1 = p + q + r :=
  h (10 ^ 20 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    ⟨(10 ^ 20 - 2) / 2, by omega⟩

end Saouter1998.v2.Examples
