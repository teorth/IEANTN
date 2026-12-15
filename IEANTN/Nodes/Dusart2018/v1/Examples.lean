/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chengxi Wu (AI-assisted)
-/
import IEANTN.Nodes.Dusart2018.v1.Conclusions

/-!
# Examples: `Dusart2018.v1`

Consequences of `proposition_5_4`, taken as a hypothesis, to show what the
statement buys. The interval is open on the left and closed on the right:
the prime `p` satisfies `x < p ≤ x + x / (log x) ^ 3`, with a strict
inequality at the left endpoint and a non-strict one at the right.
-/

namespace Dusart2018.v1.Examples

/-- At the threshold itself: there is a prime strictly above `89693` and at
most `89693 + 89693 / (log 89693) ^ 3`. The left inequality is strict, so
`p = 89693` would not count even if it were prime; the right inequality is
non-strict, so a prime exactly at the right endpoint does count. -/
example (h : Dusart2018.v1.proposition_5_4) :
    ∃ p : ℕ, Nat.Prime p ∧ (89693 : ℝ) < p ∧
      (p : ℝ) ≤ 89693 + 89693 / (Real.log 89693) ^ (3 : ℝ) :=
  h 89693 le_rfl

/-- The unpacked form at a general `x` above the threshold. -/
example (h : Dusart2018.v1.proposition_5_4) (x : ℝ) (hx : x ≥ 89693) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ (p : ℝ) ≤ x + x / (Real.log x) ^ (3 : ℝ) :=
  h x hx

/-- In particular there is always a prime strictly above any `x ≥ 89693`:
the left endpoint being open is what makes this a strict inequality. -/
example (h : Dusart2018.v1.proposition_5_4) (x : ℝ) (hx : x ≥ 89693) :
    ∃ p : ℕ, Nat.Prime p ∧ x < p := by
  obtain ⟨p, hp, hlt, -⟩ := h x hx
  exact ⟨p, hp, hlt⟩

/-- The natural-number form: above any `n ≥ 89693` there is a prime in
`(n, n + n / (log n) ^ 3]`. -/
example (h : Dusart2018.v1.proposition_5_4) (n : ℕ) (hn : n ≥ 89693) :
    ∃ p : ℕ, Nat.Prime p ∧ n < p ∧
      (p : ℝ) ≤ n + n / (Real.log n) ^ (3 : ℝ) := by
  obtain ⟨p, hp, hlt, hle⟩ := h n (by exact_mod_cast hn)
  exact ⟨p, hp, by exact_mod_cast hlt, hle⟩

end Dusart2018.v1.Examples
