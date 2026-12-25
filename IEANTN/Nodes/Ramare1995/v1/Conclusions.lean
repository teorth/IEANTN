/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card

/-!
# Node `Ramare1995.v1`: every even integer is a sum of at most six primes

O. Ramaré, *On Šnirel'man's constant*, Annali della Scuola Normale Superiore di Pisa **22** (1995),
645 to 706.

## The argument, in one line

Theorem 2 gives the sums of two primes a lower density large enough that, by an effective form of
Ostmann's theorem due to Deshouillers, every large even integer is a sum of three of them. Smaller
even integers are reached by subtracting primes found in short intervals until the even Goldbach
verification applies.

## What is stated

Three conclusions: `theorem_2`, the density estimate that most of the paper proves; `theorem_1`,
the main result; and `corollary`, which the paper draws from it at once.

`theorem_1` is imported against `theorem_2` and two nodes that stand in for the paper's references.
The paper uses the even Goldbach verification to `2·10¹⁰` of Granville, van de Lune and te Riele,
its reference [2], and a preprint on short intervals containing primes, its reference [9]. Here
these are `OliveiraESilva2014.v1.even_up_to_4e18` and
`RamareSaouter2003.v1.prime_in_short_interval`.

## Later work

The constants are no longer the best known. Tao proved in 2012 that every odd integer larger than
`1` is a sum of at most five primes, which gives `theorem_1` on subtracting `3` from an even integer of at least `6`;
the smaller cases are immediate. Helfgott's work on the ternary Goldbach conjecture gives four
primes for even integers.
-/

namespace Ramare1995.v1

/-- **Theorem 2.** For real `X ≥ exp 67`, at least `X/5` integers `N` in `]X, 2X]` are sums of two
primes.

Page 646: "For `X ≥ exp(67)`, we have `Card{N ∈ ]X, 2X], ∃ p₁, p₂ primes : N = p₁ + p₂} ≥ X/5`."

**This is the display as printed: `N` runs over all integers, odd ones included.** The paper's
discussion is about even `N`. Page 646 says that the cardinal is asymptotically `X/2`, and Section
2.3, page 652, compares it with the number of even integers in `]X, 2X]`. Section 9 also uses the
bound for even `N`. The even count is the stronger claim, since an odd `N` counts here whenever
`N − 2` is prime. The printed form is recorded because it is what the theorem says and because it is
enough for `theorem_1`: the odd `N` are too few to matter.

The set is finite, so `Set.ncard` is its number of elements. -/
def theorem_2 : Prop :=
  ∀ X : ℝ, Real.exp 67 ≤ X →
    X / 5 ≤ (Set.ncard {N : ℕ | X < N ∧ (N : ℝ) ≤ 2 * X ∧
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂} : ℝ)

/-- **Theorem 1.** Every even natural number is a sum of at most `6` primes, repetitions allowed.

Page 645: "Every even integer is a sum of at most 6 primes."

The sum is that of a multiset of at most six primes. Negative integers are not sums of primes, so
"integer" is read as natural number. `N = 0` is included and holds as the empty sum, which is the
only case where no prime is used; for `N = 2` the sum is the single prime `2`. -/
def theorem_1 : Prop :=
  ∀ N : ℕ, Even N →
    ∃ s : Multiset ℕ, s.card ≤ 6 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = N

/-- **Corollary.** Every integer larger than `1` is a sum of at most `7` primes, repetitions
allowed.

Page 645: "Every integer larger than 1 is a sum of at most 7 primes." It follows from `theorem_1`
by subtracting `3` from an odd integer. For `N = 3` what is left is `0`, the empty sum. -/
def corollary : Prop :=
  ∀ N : ℕ, 1 < N →
    ∃ s : Multiset ℕ, s.card ≤ 7 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = N

end Ramare1995.v1
