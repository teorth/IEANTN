/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chengxi Wu (AI-assisted)
-/
import IEANTN.Nodes.RamareSaouter2003.v1.Conclusions

/-!
# Examples: `RamareSaouter2003.v1`

Consequences of `prime_in_short_interval`, taken as a hypothesis, to show
what the statement buys. The interval is half-open, `(x(1 - 1/28314000), x]`:
open on the left and closed on the right, so a prime exactly at `x` counts
but one exactly at the left endpoint does not. The threshold is strict,
`10726905041 < x`, so the threshold value itself is not included.
-/

namespace RamareSaouter2003.v1.Examples

/-- The unpacked form at a general `x` above the threshold: a prime in
`(x(1 - 1/28314000), x]`, with the right endpoint attained. -/
example (h : RamareSaouter2003.v1.prime_in_short_interval) (x : ℝ)
    (hx : 10726905041 < x) :
    ∃ p : ℕ, Nat.Prime p ∧ x * (1 - 1 / 28314000) < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, hlt, hle⟩ := h x hx
  refine ⟨p, hp, hlt, ?_⟩
  have heq : x * (1 - 1 / 28314000) + x / 28314000 = x := by ring
  rwa [heq] at hle

/-- Just above the exact threshold: at `x = 10726905042` there is already a
prime in `(x(1 - 1/28314000), x]`. The threshold itself, `10726905041`, is
excluded, since the hypothesis requires `10726905041 < x` strictly. -/
example (h : RamareSaouter2003.v1.prime_in_short_interval) :
    ∃ p : ℕ, Nat.Prime p ∧ (10726905042 : ℝ) * (1 - 1 / 28314000) < p ∧
      (p : ℝ) ≤ 10726905042 := by
  obtain ⟨p, hp, hlt, hle⟩ := h 10726905042 (by norm_num)
  refine ⟨p, hp, hlt, ?_⟩
  have heq : (10726905042 : ℝ) * (1 - 1 / 28314000) + 10726905042 / 28314000
      = 10726905042 := by ring
  rwa [heq] at hle

/-- The same interval written as `(x - x/28314000, x]`: the prime lies
within a proportion `1/28314000` below `x`. -/
example (h : RamareSaouter2003.v1.prime_in_short_interval) (x : ℝ)
    (hx : 10726905041 < x) :
    ∃ p : ℕ, Nat.Prime p ∧ x - x / 28314000 < p ∧ (p : ℝ) ≤ x := by
  obtain ⟨p, hp, hlt, hle⟩ := h x hx
  have heq : x * (1 - 1 / 28314000) + x / 28314000 = x := by ring
  have heq' : x * (1 - 1 / 28314000) = x - x / 28314000 := by ring
  exact ⟨p, hp, heq' ▸ hlt, heq ▸ hle⟩

/-- The natural-number form: for `n > 10726905041` there is a prime
`p ≤ n` with `n(1 - 1/28314000) < p`. -/
example (h : RamareSaouter2003.v1.prime_in_short_interval) (n : ℕ)
    (hn : 10726905041 < n) :
    ∃ p : ℕ, Nat.Prime p ∧ (n : ℝ) * (1 - 1 / 28314000) < p ∧ p ≤ n := by
  obtain ⟨p, hp, hlt, hle⟩ := h n (by exact_mod_cast hn)
  refine ⟨p, hp, hlt, ?_⟩
  have heq : (n : ℝ) * (1 - 1 / 28314000) + n / 28314000 = n := by ring
  rw [heq] at hle
  exact_mod_cast hle

end RamareSaouter2003.v1.Examples
