/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v6.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v6`

Consequences of `theorem_25`, taken as a hypothesis: for `x ≥ 1`,
`θ(x) ≤ ψ(x) < (6/5) a x + (3 log x + 5)(log x + 1)`.
-/

namespace RosserSchoenfeld1962.v6.Examples

/-- The comparison `θ(x) ≤ ψ(x)` for `x ≥ 1`. -/
example (h : RosserSchoenfeld1962.v6.theorem_25) (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.theta x ≤ Chebyshev.psi x :=
  (h x hx).1

/-- The upper bound on `ψ(x)` for `x ≥ 1`. -/
example (h : RosserSchoenfeld1962.v6.theorem_25) (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x <
      (6 / 5) * ((7 / 15) * Real.log 2 + (3 / 10) * Real.log 3 +
        (1 / 6) * Real.log 5) * x + (3 * Real.log x + 5) * (Real.log x + 1) :=
  (h x hx).2

/-- Combining both halves gives the strict upper bound on `θ(x)`. -/
example (h : RosserSchoenfeld1962.v6.theorem_25) (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.theta x <
      (6 / 5) * ((7 / 15) * Real.log 2 + (3 / 10) * Real.log 3 +
        (1 / 6) * Real.log 5) * x + (3 * Real.log x + 5) * (Real.log x + 1) :=
  lt_of_le_of_lt (h x hx).1 (h x hx).2

end RosserSchoenfeld1962.v6.Examples
