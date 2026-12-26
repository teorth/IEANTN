/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Dusart2010.v1.Conclusions

/-!
# Examples: `Dusart2010.v1`

Consequences of `theorem_5_2_k2_005`, taken as a hypothesis. The bound is
strict, and it applies at the threshold `122568683` itself.
-/

namespace Dusart2010.v1.Examples

open Real

/-- At the printed threshold, `|θ(x) - x|` is strictly below `0.05 x / (log x)²`. -/
example (h : Dusart2010.v1.theorem_5_2_k2_005) :
    |Chebyshev.theta 122568683 - 122568683| <
      0.05 * 122568683 / log 122568683 ^ 2 :=
  h 122568683 le_rfl

/-- The same strict bound at a general `x` above the threshold. -/
example (h : Dusart2010.v1.theorem_5_2_k2_005) (x : ℝ) (hx : 122568683 ≤ x) :
    |Chebyshev.theta x - x| < 0.05 * x / log x ^ 2 :=
  h x hx

/-- In particular `θ(x)` stays strictly below `x` plus the error term. -/
example (h : Dusart2010.v1.theorem_5_2_k2_005) (x : ℝ) (hx : 122568683 ≤ x) :
    Chebyshev.theta x < x + 0.05 * x / log x ^ 2 := by
  have := h x hx
  have := abs_lt.mp this
  linarith

end Dusart2010.v1.Examples
