/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Ramare1995.v1.Conclusions

/-!
# Examples for `Ramare1995.v1`
-/

namespace Ramare1995.v1.Examples

/-- The corollary follows from Theorem 1 the way the paper says, by subtracting `3` from an odd
integer. -/
example (h : theorem_1) : corollary := by
  intro N hN
  rcases Nat.even_or_odd N with he | ho
  · obtain ⟨s, hc, hp, hs⟩ := h N he
    exact ⟨s, by omega, hp, hs⟩
  · obtain ⟨k, rfl⟩ := ho
    obtain ⟨s, hc, hp, hs⟩ := h (2 * k + 1 - 3) ⟨k - 1, by omega⟩
    refine ⟨3 ::ₘ s, by simp; omega, ?_, by simp [hs]; omega⟩
    intro p hp'
    rcases Multiset.mem_cons.mp hp' with rfl | hp'
    · exact Nat.prime_three
    · exact hp p hp'

/-- Theorem 2 puts a sum of two primes in `]X, 2X]` for every `X ≥ exp 67`. -/
example (h : theorem_2) (X : ℝ) (hX : Real.exp 67 ≤ X) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ X < (p₁ + p₂ : ℕ) ∧ ((p₁ + p₂ : ℕ) : ℝ) ≤ 2 * X := by
  have hpos : (0 : ℝ) < Set.ncard {N : ℕ | X < N ∧ (N : ℝ) ≤ 2 * X ∧
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂} :=
    lt_of_lt_of_le (by linarith [Real.exp_pos 67]) (h X hX)
  obtain ⟨N, hl, hr, p₁, p₂, h₁, h₂, rfl⟩ :=
    Set.nonempty_of_ncard_ne_zero (by exact_mod_cast hpos.ne')
  exact ⟨p₁, p₂, h₁, h₂, hl, hr⟩

end Ramare1995.v1.Examples
