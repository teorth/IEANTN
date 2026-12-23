/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.FKSRescaling.v1.Conclusions

/-!
# Examples: `FKSRescaling.v1`

Consequences of `rescaled_A_exceeds_printed` and `rescaled_C_is_short_of_two`.
-/

namespace FKSRescaling.v1.Examples

/-- The strict overshoot in `A` written with `<`. -/
example (h : FKSRescaling.v1.rescaled_A_exceeds_printed) :
    (121.096 : ℝ) < 9.22022 * (5.5666305 : ℝ) ^ ((3 : ℝ) / 2) :=
  h

/-- The non-strict upper bound on `C`. -/
example (h : FKSRescaling.v1.rescaled_C_is_short_of_two) :
    (0.8476836 : ℝ) * Real.sqrt 5.5666305 ≤ 2 :=
  h.le

end FKSRescaling.v1.Examples
