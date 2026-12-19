/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chengxi Wu (AI-assisted)
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions

/-!
# Examples: `OliveiraESilva2014.v1`

Hypothesis-style examples unfolding `even_up_to_4e18`, to show what the
statement buys: every even `n` in `[4, 4 * 10 ^ 18]` is a sum of two primes,
the endpoint included, and the verification restricts to any smaller height.
-/

namespace OliveiraESilva2014.v1.Examples

/-- The general form: an even `n` in range is a sum of two primes. -/
example (h : OliveiraESilva2014.v1.even_up_to_4e18) (n : ℕ)
    (hn : n ∈ Finset.Icc 4 (4 * 10 ^ 18)) (heven : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q :=
  h n hn heven

/-- The endpoint itself: `4 * 10 ^ 18` is a sum of two primes. The range is
closed at the top, so the verification height is included. -/
example (h : OliveiraESilva2014.v1.even_up_to_4e18) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 4 * 10 ^ 18 = p + q :=
  h (4 * 10 ^ 18) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) ⟨2 * 10 ^ 18, by omega⟩

/-- The first case: `4 = 2 + 2`, the lower endpoint of the range. -/
example (h : OliveiraESilva2014.v1.even_up_to_4e18) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 4 = p + q :=
  h 4 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) ⟨2, rfl⟩

/-- Monotonicity in the height: verification to `4 * 10 ^ 18` restricts to
verification to any smaller height `H`. -/
example (h : OliveiraESilva2014.v1.even_up_to_4e18) (H : ℕ)
    (hH : H ≤ 4 * 10 ^ 18) : IEANTN.GoldbachEvenUpTo H := by
  intro n hn heven
  exact h n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
    le_trans (Finset.mem_Icc.mp hn).2 hH⟩) heven

end OliveiraESilva2014.v1.Examples
