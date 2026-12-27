/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Node `Pomerance2011.v1`: an explicit Pólya–Vinogradov inequality

C. Pomerance, *Remarks on the Pólya–Vinogradov inequality*, Integers 11A (2011) (Proceedings of
Integers Conference 2009), Article 19, Theorem 1 on page 3.

The paper bounds `S(χ) = max_{M,N} |∑_{a=M}^{N} χ(a)|`, defined on page 1. A bound on the maximum
is stated here as the same bound on the sum for every pair of integers `M`, `N`; the sum is empty
when `M > N`. A character is even or odd according as `χ(-1)` is `1` or `-1` (page 2).

When `q = 3` or `q = 4`, `log (log q)` is positive but small; `log (log 2)` would be negative, and
there is no primitive character modulo `2`.
-/

namespace Pomerance2011.v1

open Real

/-- **Theorem 1, even characters**, page 3. For a primitive even character `χ` modulo `q > 1`,
`S(χ) ≤ (2/π²) √q log q + (4/π²) √q log log q + (3/2) √q`. -/
def theorem_1_even : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.Even →
    ∀ M N : ℤ, ‖∑ a ∈ Finset.Icc M N, χ (a : ZMod q)‖ ≤
      2 / π ^ 2 * √q * log q + 4 / π ^ 2 * √q * log (log q) + 3 / 2 * √q

/-- **Theorem 1, odd characters**, page 3. For a primitive odd character `χ` modulo `q > 1`,
`S(χ) ≤ (1/(2π)) √q log q + (1/π) √q log log q + √q`. -/
def theorem_1_odd : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ.Odd →
    ∀ M N : ℤ, ‖∑ a ∈ Finset.Icc M N, χ (a : ZMod q)‖ ≤
      1 / (2 * π) * √q * log q + 1 / π * √q * log (log q) + √q

end Pomerance2011.v1
