/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions
import IEANTN.Nodes.Ramare1995.v1.Conclusions
import IEANTN.Nodes.Ramare1995.v2.Conclusions
import IEANTN.Nodes.RamareSaouter2003.v1.Conclusions
import LeanLab.Ramare1995.Greedy

/-!
# Solution: `Ramare1995.v2`

Section 9 of the paper: Theorem 1 from Theorem 2, the even Goldbach verification and short intervals
containing primes. The development is in `LeanLab/`; this file converts the hypotheses.

- `Section9.lean` takes Theorem 2 as printed, over all `N`, and removes the odd `N` by a bound for
  the primes in `]m, 2m]`.
- `Theorem91.lean` proves Theorem 9.1, Deshouillers' effective form of Ostmann's theorem.
- `HypB.lean` is the direct computation of page 704, as Lucas certificates.
- `Greedy.lean` treats even `N` up to `4·10³²` and assembles the results.
-/

namespace Ramare1995Sol

open Finset LeanLab LeanLab.Ramare1995
open scoped Classical in
/-- Theorem 2 of the node, a count over a set, in the finite form of the development. -/
theorem theorem2_of (h : Ramare1995.v1.theorem_2) : Section9.Theorem2 := by
  intro X hX
  refine (h X hX).trans (le_of_eq ?_)
  have hX0 : 0 ≤ X := (Real.exp_pos 67).le.trans hX
  rw [← Set.ncard_coe_finset]
  congr 2
  ext N
  rw [Finset.mem_coe, mem_filter, mem_Ioc, Nat.floor_lt hX0,
    Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * X), and_assoc]
  simp only [IsGoldbachSum, eq_comm (b := N)]
  exact Iff.rfl

/-- The even verification to `4·10¹⁸` contains the range to `2·10¹⁰`. -/
theorem even_of (h : OliveiraESilva2014.v1.even_up_to_4e18) :
    EvenGoldbachUpTo (2 * 10 ^ 10) := by
  intro n hn h4 hle
  obtain ⟨p, q, hp, hq, rfl⟩ := h n (mem_Icc.mpr ⟨h4, by omega⟩) hn
  exact ⟨p, q, hp, hq, rfl⟩

/-- The interval `(x(1 − 1/Δ), x]` at a natural `x`: open at the left, closed at the right. -/
theorem short_of (h : RamareSaouter2003.v1.prime_in_short_interval) :
    Greedy.RSShortIntervals := by
  intro y hy
  obtain ⟨p, hp, hl, hr⟩ := h y (by exact_mod_cast hy)
  have hpy : p ≤ y := by
    have : (p : ℝ) ≤ y := by linarith
    exact_mod_cast this
  refine ⟨p, hp, hpy, ?_⟩
  have : (28314000 : ℝ) * ((y : ℝ) - p) < y := by linarith
  rw [← Nat.cast_sub hpy] at this
  simp only [Greedy.Δ]
  exact_mod_cast this

/-- Sums of at most `k` primes, as lists and as multisets. -/
theorem atMostPrimes_iff (k N : ℕ) : SchnirelmannConstant.AtMostPrimes k N ↔
    ∃ s : Multiset ℕ, s.card ≤ k ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = N := by
  constructor
  · rintro ⟨l, hl, hp, hs⟩
    exact ⟨l, by simpa using hl, by simpa using hp, by simpa using hs⟩
  · rintro ⟨s, hl, hp, hs⟩
    exact ⟨s.toList, by simpa using hl, by simpa using hp, by simpa using hs⟩

end Ramare1995Sol

theorem Ramare1995.v2.challenge_theorem_1
    (ramare1995_v1_theorem_2 : Ramare1995.v1.theorem_2)
    (oliveiraesilva2014_v1_even_up_to_4e18 : OliveiraESilva2014.v1.even_up_to_4e18)
    (ramaresaouter2003_v1_prime_in_short_interval : RamareSaouter2003.v1.prime_in_short_interval) :
    Ramare1995.v2.theorem_1 := fun N hN =>
  (Ramare1995Sol.atMostPrimes_iff 6 N).mp <|
    LeanLab.Ramare1995.Greedy.theorem1_of (Ramare1995Sol.theorem2_of ramare1995_v1_theorem_2)
      (Ramare1995Sol.even_of oliveiraesilva2014_v1_even_up_to_4e18)
      (Ramare1995Sol.short_of ramaresaouter2003_v1_prime_in_short_interval) N hN

theorem Ramare1995.v2.challenge_corollary
    (ramare1995_v2_theorem_1 : Ramare1995.v2.theorem_1) :
    Ramare1995.v2.corollary := fun N hN =>
  (Ramare1995Sol.atMostPrimes_iff 7 N).mp <|
    LeanLab.Ramare1995.Greedy.corollary_of
      (fun n hn => (Ramare1995Sol.atMostPrimes_iff 6 n).mpr (ramare1995_v2_theorem_1 n hn)) N hN
