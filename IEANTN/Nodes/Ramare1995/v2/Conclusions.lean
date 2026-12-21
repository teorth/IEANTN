/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs

/-!
# Node `Ramare1995.v2`

`Ramare1995.v1.theorem_1` and `Ramare1995.v1.corollary`, split out so that they can be proved on
their own. A node is verified all at once, and the other conclusion of `Ramare1995.v1`, `theorem_2`,
stays a citation there, so a proof of these two could not be a receipt on `Ramare1995.v1`.

The statements are copied unchanged. `theorem_1` has the same imports as in v1: the density estimate
`Ramare1995.v1.theorem_2`, the even verification `OliveiraESilva2014.v1.even_up_to_4e18` and the
short intervals of `RamareSaouter2003.v1.prime_in_short_interval`. The challenge carries all three
as hypotheses, so what is proved here is the paper's Section 9, the deduction of Theorem 1 from
Theorem 2. `corollary` imports `theorem_1`. The module docstring of `Ramare1995.v1` explains the
argument and names the later work that improves on these constants.
-/

namespace Ramare1995.v2

/-- **Theorem 1**, copied from `Ramare1995.v1.theorem_1`. Every even natural number is a sum of at
most `6` primes, repetitions allowed.

Page 645: "Every even integer is a sum of at most 6 primes." `N = 0` is included and holds as the
empty sum. -/
def theorem_1 : Prop :=
  ∀ N : ℕ, Even N →
    ∃ s : Multiset ℕ, s.card ≤ 6 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = N

/-- **Corollary**, copied from `Ramare1995.v1.corollary`. Every integer larger than `1` is a sum of
at most `7` primes, repetitions allowed.

Page 645: "Every integer larger than 1 is a sum of at most 7 primes." -/
def corollary : Prop :=
  ∀ N : ℕ, 1 < N →
    ∃ s : Multiset ℕ, s.card ≤ 7 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = N

end Ramare1995.v2
