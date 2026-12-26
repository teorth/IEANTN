/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.MontgomeryVaughan1973.v1.Conclusions

/-!
# Examples: `MontgomeryVaughan1973.v1`

Consequences of `theorem_2`, taken as a hypothesis: for `x > 0` and `y > 1`,
`π(x + y) - π(x) < 2y / log y`.
-/

namespace MontgomeryVaughan1973.v1.Examples

open Real IEANTN

/-- The strict Brun-Titchmarsh bound at general `x > 0`, `y > 1`. -/
example (h : MontgomeryVaughan1973.v1.theorem_2) (x y : ℝ) (hx : 0 < x) (hy : 1 < y) :
    primeCounting (x + y) - primeCounting x < 2 * y / log y :=
  h x y hx hy

/-- Weakened non-strict form for `x > 0`, `y > 1`. -/
example (h : MontgomeryVaughan1973.v1.theorem_2) (x y : ℝ) (hx : 0 < x) (hy : 1 < y) :
    primeCounting (x + y) - primeCounting x ≤ 2 * y / log y :=
  (h x y hx hy).le

/-- Symmetric interval `(x, 2x]` for `x > 1`. -/
example (h : MontgomeryVaughan1973.v1.theorem_2) (x : ℝ) (hx : 1 < x) :
    primeCounting (2 * x) - primeCounting x < 2 * x / log x := by
  simpa [two_mul] using h x x (by linarith) hx

end MontgomeryVaughan1973.v1.Examples
