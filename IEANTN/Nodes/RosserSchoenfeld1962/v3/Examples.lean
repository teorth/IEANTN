/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962.v3.Conclusions

/-!
# Examples: `RosserSchoenfeld1962.v3`

Consequences of `equation_3_8`, taken as a hypothesis: for `x ≥ 41 / 2`,
`3x / (5 log x) < π(2x) - π(x)`.
-/

namespace RosserSchoenfeld1962.v3.Examples

/-- At the threshold `x = 41 / 2`. -/
example (h : RosserSchoenfeld1962.v3.equation_3_8) :
    3 * ((41 : ℝ) / 2) / (5 * Real.log ((41 : ℝ) / 2)) <
      IEANTN.primeCounting (2 * ((41 : ℝ) / 2)) - IEANTN.primeCounting ((41 : ℝ) / 2) :=
  h ((41 : ℝ) / 2) le_rfl

/-- At a general `x ≥ 41 / 2`. -/
example (h : RosserSchoenfeld1962.v3.equation_3_8) (x : ℝ) (hx : (41 : ℝ) / 2 ≤ x) :
    3 * x / (5 * Real.log x) <
      IEANTN.primeCounting (2 * x) - IEANTN.primeCounting x :=
  h x hx

/-- Weakened non-strict lower bound for `x ≥ 41 / 2`. -/
example (h : RosserSchoenfeld1962.v3.equation_3_8) (x : ℝ) (hx : (41 : ℝ) / 2 ≤ x) :
    3 * x / (5 * Real.log x) ≤
      IEANTN.primeCounting (2 * x) - IEANTN.primeCounting x :=
  (h x hx).le

end RosserSchoenfeld1962.v3.Examples
