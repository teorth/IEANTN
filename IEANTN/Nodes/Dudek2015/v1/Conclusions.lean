/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Node `Dudek2015.v1`: a prime in `(x - (4/π) √x log x, x]` on the Riemann hypothesis

A. W. Dudek, *On the Riemann hypothesis and the difference between primes*, Int. J. Number
Theory 11 (2015), no. 3, 771–778; arXiv:1402.6417v2, Theorem 2 on page 2.
-/

namespace Dudek2015.v1

open Real

/-- **Theorem 2**, page 2 of arXiv:1402.6417v2. "Suppose the Riemann hypothesis is true. Then there
is a prime in the interval `(x - (4/π) √x log x, x]` for all `x ≥ 2`."

The interval is open on the left and closed on the right, and `x` is real. The hypothesis is the
full `RiemannHypothesis`, not a verification to a finite height. -/
def theorem_2 : Prop :=
  RiemannHypothesis →
    ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x - 4 / π * √x * log x < p ∧ (p : ℝ) ≤ x

end Dudek2015.v1
