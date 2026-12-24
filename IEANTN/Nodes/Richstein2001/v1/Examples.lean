/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Richstein2001.v1.Conclusions

/-!
# Examples: `Richstein2001.v1`

Consequences of `even_up_to_4e14`, taken as a hypothesis: every even `n` in
`[4, 4 * 10 ^ 14]` is a sum of two primes.
-/

namespace Richstein2001.v1.Examples

/-- The general form: an even `n` in `[4, 4 * 10 ^ 14]` is a sum of two primes. -/
example (h : Richstein2001.v1.even_up_to_4e14) (n : ℕ)
    (hn : n ∈ Finset.Icc 4 (4 * 10 ^ 14)) (heven : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q :=
  h n hn heven

/-- At the lower endpoint `n = 4`. -/
example (h : Richstein2001.v1.even_up_to_4e14) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 4 = p + q :=
  h 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ⟨2, rfl⟩

/-- At the upper endpoint `n = 4 * 10 ^ 14`. -/
example (h : Richstein2001.v1.even_up_to_4e14) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 4 * 10 ^ 14 = p + q :=
  h (4 * 10 ^ 14) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ⟨2 * 10 ^ 14, by omega⟩

end Richstein2001.v1.Examples
