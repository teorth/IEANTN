/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v4.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v4`

Consequences of `psi_sub_theta_ratio_maximum_at_361` and `equation_3_36`, taken as hypotheses.
-/

namespace RosserSchoenfeld1962.v4.Examples

/-- The ratio `(ψ(x) - θ(x)) / √x` is maximized at `361` among positive reals. -/
example (h : RosserSchoenfeld1962.v4.psi_sub_theta_ratio_maximum_at_361) (x : ℝ) (hx : 0 < x) :
    (Chebyshev.psi x - Chebyshev.theta x) / Real.sqrt x ≤
      (Chebyshev.psi 361 - Chebyshev.theta 361) / Real.sqrt 361 :=
  h x hx

/-- The strict upper bound `ψ(x) - θ(x) < 1.42620 √x` for any `x > 0`. -/
example (h : RosserSchoenfeld1962.v4.equation_3_36) (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x - Chebyshev.theta x < 1.42620 * Real.sqrt x :=
  h x hx

/-- At `x = 361`, `ψ(361) - θ(361) < 1.42620 √361`. -/
example (h : RosserSchoenfeld1962.v4.equation_3_36) :
    Chebyshev.psi 361 - Chebyshev.theta 361 < 1.42620 * Real.sqrt 361 :=
  h 361 (by norm_num)

end RosserSchoenfeld1962.v4.Examples
