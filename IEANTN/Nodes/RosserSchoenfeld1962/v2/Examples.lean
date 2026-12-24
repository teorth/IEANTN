/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v2.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v2`

Consequences of `psi_ratio_maximum_at_113` and `psi_ratio_unique_maximum_at_113`.
-/

namespace RosserSchoenfeld1962.v2.Examples

/-- The global maximum bound for any positive real `x`. -/
example (h : RosserSchoenfeld1962.v2.psi_ratio_maximum_at_113) (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x / x ≤ Chebyshev.psi (113 : ℝ) / 113 :=
  h x hx

/-- Uniqueness implies that any positive maximizer equals `113`. -/
example (h : RosserSchoenfeld1962.v2.psi_ratio_unique_maximum_at_113) (x : ℝ) (hx : 0 < x)
    (heq : Chebyshev.psi x / x = Chebyshev.psi (113 : ℝ) / 113) :
    x = 113 :=
  (h x hx).mp heq

end RosserSchoenfeld1962.v2.Examples
