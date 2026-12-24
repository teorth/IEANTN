/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Goldbach.v1.Conclusions

/-!
# Examples: `Goldbach.v1`

Consequences of the Goldbach reductions, taken as hypotheses. The examples
unfold the even and odd predicates at concrete heights.
-/

namespace Goldbach.v1.Examples

open IEANTN

/-- Even Goldbach to 30 includes the first case `4 = 2 + 2`. -/
example (h : Goldbach.v1.even_up_to_30) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 4 = p + q :=
  h 4 (by decide) (by decide)

/-- Even Goldbach to 30 also covers the endpoint `30`. -/
example (h : Goldbach.v1.even_up_to_30) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 30 = p + q :=
  h 30 (by decide) (by decide)

/-- Subtracting three turns even Goldbach to `H` into odd Goldbach to `H + 3`. -/
example (h : Goldbach.v1.even_implies_odd) (hEven : GoldbachEvenUpTo 30) :
    GoldbachOddUpTo 33 :=
  h 30 hEven

/-- The same reduction at a general height. -/
example (h : Goldbach.v1.even_implies_odd) (H : ℕ) (hEven : GoldbachEvenUpTo H) :
    GoldbachOddUpTo (H + 3) :=
  h H hEven

end Goldbach.v1.Examples
