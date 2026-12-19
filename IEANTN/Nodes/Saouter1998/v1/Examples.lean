/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chengxi Wu (AI-assisted)
-/
import IEANTN.Nodes.Saouter1998.v1.Conclusions

/-!
# Examples: `Saouter1998.v1`

Hypothesis-style examples unfolding `odd_up_to_1e20` and `prime_ladder`, to
show what each statement buys: every odd `n` in `[7, 10 ^ 20]` is a sum of
three primes, and the ladder's first and last rungs are prime with steps
shorter than `4 * 10 ^ 11`.
-/

namespace Saouter1998.v1.Examples

/-- The general form: an odd `n` in range is a sum of three primes. -/
example (h : Saouter1998.v1.odd_up_to_1e20) (n : ℕ)
    (hn : n ∈ Finset.Icc 7 (10 ^ 20)) (hodd : Odd n) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r :=
  h n hn hodd

/-- Near the endpoint: `10 ^ 20 - 1` is odd and in range, so it is a sum of
three primes. The top of the range `10 ^ 20` itself is even, so the largest
case the statement covers is one below it. -/
example (h : Saouter1998.v1.odd_up_to_1e20) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      10 ^ 20 - 1 = p + q + r :=
  h (10 ^ 20 - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    ⟨(10 ^ 20 - 2) / 2, by omega⟩

/-- The first case: `7 = 3 + 2 + 2`, the lower endpoint of the range. -/
example (h : Saouter1998.v1.odd_up_to_1e20) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ 7 = p + q + r :=
  h 7 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ⟨3, rfl⟩

/-- The ladder's endpoints are prime: the first rung `138412033` and the last
rung `100000000209366024193`, which exceeds `10 ^ 20`. -/
example (h : Saouter1998.v1.prime_ladder) :
    Nat.Prime 138412033 ∧ Nat.Prime 100000000209366024193 := by
  obtain ⟨l, hprime, hhead, hlast, -⟩ := h
  constructor
  · apply hprime
    cases l with
    | nil => simp at hhead
    | cons a l =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      rw [← hhead]
      exact List.mem_cons_self
  · apply hprime
    have hsuff := List.singleton_suffix_iff_getLast?_eq_some.mpr hlast
    obtain ⟨t, ht⟩ := hsuff
    rw [← ht]
    simp

/-- Consecutive rungs increase by less than `4 * 10 ^ 11`, Sinisalo's even
verification height: the step bound is strict. -/
example (h : Saouter1998.v1.prime_ladder) :
    ∃ l : List ℕ, l.IsChain (fun a b => a < b ∧ b - a < 4 * 10 ^ 11) := by
  obtain ⟨l, -, -, -, hchain⟩ := h
  exact ⟨l, hchain⟩

end Saouter1998.v1.Examples
