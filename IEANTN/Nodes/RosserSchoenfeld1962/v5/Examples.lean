/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v5.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v5`

Consequences of `equation_5_4`, taken as a hypothesis: `θ(x) < 1.11 x` for all `x > 0`.
-/

namespace RosserSchoenfeld1962.v5.Examples

/-- The strict bound at a general positive real `x`. -/
example (h : RosserSchoenfeld1962.v5.equation_5_4) (x : ℝ) (hx : 0 < x) :
    Chebyshev.theta x < 1.11 * x :=
  h x hx

/-- At `x = 1`: `θ(1) < 1.11`. -/
example (h : RosserSchoenfeld1962.v5.equation_5_4) :
    Chebyshev.theta 1 < 1.11 := by
  simpa using h 1 one_pos

/-- Weakened non-strict form for any positive real `x`. -/
example (h : RosserSchoenfeld1962.v5.equation_5_4) (x : ℝ) (hx : 0 < x) :
    Chebyshev.theta x ≤ 1.11 * x :=
  (h x hx).le

end RosserSchoenfeld1962.v5.Examples
