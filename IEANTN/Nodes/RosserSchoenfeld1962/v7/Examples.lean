/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v7.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v7`

Consequences of `equation_3_9`, taken as a hypothesis: for `x > 1`,
`0 < π(2x) - π(x) < 7x / (5 log x)`.
-/

namespace RosserSchoenfeld1962.v7.Examples

/-- The lower bound alone: `π(x) < π(2x)` for all `x > 1`. -/
example (h : RosserSchoenfeld1962.v7.equation_3_9) (x : ℝ) (hx : 1 < x) :
    0 < IEANTN.primeCounting (2 * x) - IEANTN.primeCounting x :=
  (h x hx).1

/-- The upper bound alone: `π(2x) - π(x) < 7x / (5 log x)` for all `x > 1`. -/
example (h : RosserSchoenfeld1962.v7.equation_3_9) (x : ℝ) (hx : 1 < x) :
    IEANTN.primeCounting (2 * x) - IEANTN.primeCounting x < 7 * x / (5 * Real.log x) :=
  (h x hx).2

/-- At `x = 2`: `0 < π(4) - π(2) < 14 / (5 log 2)`. -/
example (h : RosserSchoenfeld1962.v7.equation_3_9) :
    0 < IEANTN.primeCounting (2 * (2 : ℝ)) - IEANTN.primeCounting 2 ∧
      IEANTN.primeCounting (2 * (2 : ℝ)) - IEANTN.primeCounting 2 <
        7 * (2 : ℝ) / (5 * Real.log 2) :=
  h 2 (by norm_num)

end RosserSchoenfeld1962.v7.Examples
