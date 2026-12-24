/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v1.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v1`

Consequences of `equation_3_35`, taken as a hypothesis: `ψ(x) < 1.03883 x` for `x > 0`.
-/

namespace RosserSchoenfeld1962.v1.Examples

/-- The strict bound at a general positive real `x`. -/
example (h : RosserSchoenfeld1962.v1.equation_3_35) (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x < 1.03883 * x :=
  h x hx

/-- At `x = 113`: `ψ(113) < 1.03883 * 113`. -/
example (h : RosserSchoenfeld1962.v1.equation_3_35) :
    Chebyshev.psi 113 < 1.03883 * 113 :=
  h 113 (by norm_num)

/-- Weakened non-strict form for any positive real `x`. -/
example (h : RosserSchoenfeld1962.v1.equation_3_35) (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x ≤ 1.03883 * x :=
  (h x hx).le

end RosserSchoenfeld1962.v1.Examples
