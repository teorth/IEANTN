/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Node `Dudek2017.v1`: every integer greater than two is a prime plus a square-free number

A. W. Dudek, *On the sum of a prime and a square-free number*, Ramanujan J. 42 (2017), no. 1,
233–240; arXiv:1410.7459v1, Theorem 1 on page 2.

The paper calls a positive integer square-free if it is not divisible by the square of any prime
(page 1). So `1` is square-free, and `3 = 2 + 1` is the first case. Mathlib's `Squarefree` agrees
on positive integers and is false at `0`, so the square-free summand below is positive.
-/

namespace Dudek2017.v1

/-- **Theorem 1**, page 2 of arXiv:1410.7459v1. "Every integer greater than two is the sum of a
prime and a square-free number." -/
def theorem_1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ p m : ℕ, p.Prime ∧ Squarefree m ∧ n = p + m

end Dudek2017.v1
