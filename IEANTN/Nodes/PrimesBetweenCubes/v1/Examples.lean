/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chengxi Wu (AI-assisted)
-/
import IEANTN.Nodes.PrimesBetweenCubes.v1.Conclusions

/-!
# Examples: `PrimesBetweenCubes.v1`

Consequences of `prime_between_successive_cubes`, taken as a hypothesis, to
show what the statement buys. Both endpoints are strict: the prime `p`
satisfies `n ^ 3 < p < (n + 1) ^ 3`, so neither cube itself counts, and the
threshold `exp (exp 32.76) ≤ n` is non-strict, so an `n` exactly at the
threshold is included.
-/

namespace PrimesBetweenCubes.v1.Examples

/-- The unpacked form at a general `n` at or above the threshold: a prime
strictly between the two successive cubes. -/
example (h : PrimesBetweenCubes.v1.prime_between_successive_cubes) (n : ℕ)
    (hn : Real.exp (Real.exp 32.76) ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 :=
  h n hn

/-- In particular there is always a prime strictly above `n ^ 3`: the left
endpoint being strict is what makes this a strict inequality. -/
example (h : PrimesBetweenCubes.v1.prime_between_successive_cubes) (n : ℕ)
    (hn : Real.exp (Real.exp 32.76) ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 3 < p := by
  obtain ⟨p, hp, hlt, -⟩ := h n hn
  exact ⟨p, hp, hlt⟩

/-- The prime is also distinct from both cubes: `p ≠ n ^ 3` and
`p ≠ (n + 1) ^ 3`, since both endpoint inequalities are strict. -/
example (h : PrimesBetweenCubes.v1.prime_between_successive_cubes) (n : ℕ)
    (hn : Real.exp (Real.exp 32.76) ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ n ^ 3 ∧ p ≠ (n + 1) ^ 3 := by
  obtain ⟨p, hp, hlt, hgt⟩ := h n hn
  exact ⟨p, hp, ne_of_gt hlt, ne_of_lt hgt⟩

/-- The prime-gap consequence: above `n ^ 3` there is a prime at distance
less than `3 * n ^ 2 + 3 * n + 1`, the gap between successive cubes. -/
example (h : PrimesBetweenCubes.v1.prime_between_successive_cubes) (n : ℕ)
    (hn : Real.exp (Real.exp 32.76) ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 3 < p ∧ p - n ^ 3 < 3 * n ^ 2 + 3 * n + 1 := by
  obtain ⟨p, hp, hlt, hgt⟩ := h n hn
  refine ⟨p, hp, hlt, ?_⟩
  have hexp : (n + 1) ^ 3 = n ^ 3 + (3 * n ^ 2 + 3 * n + 1) := by ring
  omega

end PrimesBetweenCubes.v1.Examples
