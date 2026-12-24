/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.RosserSchoenfeld1962Theorem5Middle.v1.Conclusions

/-!
# Examples: `RosserSchoenfeld1962Theorem5Middle.v1`

Consequences of `series_constant_lt` and `middle_band`, taken as hypotheses.
-/

open RosserSchoenfeld1962Theorem5.v1 (primeReciprocalSum)
open RosserSchoenfeld1962MertensConstant.v1 (seriesConstant)

namespace RosserSchoenfeld1962Theorem5Middle.v1.Examples

/-- Non-strict upper bound on `seriesConstant`. -/
example (h : RosserSchoenfeld1962Theorem5Middle.v1.series_constant_lt) :
    seriesConstant ≤ (2617 : ℝ) / 10000 :=
  h.le

/-- Lower bound projection from `middle_band` at a general `x ∈ [681, 10 ^ 5]`. -/
example (h : RosserSchoenfeld1962Theorem5Middle.v1.middle_band) (x : ℝ)
    (hx1 : 681 ≤ x) (hx2 : x ≤ (10 : ℝ) ^ (5 : ℕ)) :
    Real.log (Real.log x) + seriesConstant - 1 / (2 * Real.log x ^ 2) <
      primeReciprocalSum x :=
  (h x hx1 hx2).1

/-- Upper bound projection from `middle_band` at a general `x ∈ [681, 10 ^ 5]`. -/
example (h : RosserSchoenfeld1962Theorem5Middle.v1.middle_band) (x : ℝ)
    (hx1 : 681 ≤ x) (hx2 : x ≤ (10 : ℝ) ^ (5 : ℕ)) :
    primeReciprocalSum x <
      Real.log (Real.log x) + seriesConstant + 1 / (2 * Real.log x ^ 2) :=
  (h x hx1 hx2).2

end RosserSchoenfeld1962Theorem5Middle.v1.Examples
