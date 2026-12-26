/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.FKS2ThetaFloor.v1.Conclusions

/-!
# Examples: `FKS2ThetaFloor.v1`

Consequences of `theta_asymp_ge_one_below_e30`, taken as a hypothesis, on `[2, exp 30]`.
-/

namespace FKS2ThetaFloor.v1.Examples

open IEANTN

/-- At a general `x` in `[2, exp 30]`. -/
example (h : FKS2ThetaFloor.v1.theta_asymp_ge_one_below_e30) (x : ℝ)
    (hx1 : (2 : ℝ) ≤ x) (hx2 : x ≤ Real.exp 30) :
    1 ≤ margin 0 * admissibleBound 121.0961 (3 / 2) 2 5.5666305 x :=
  h x ⟨hx1, hx2⟩

/-- At the right endpoint `exp 30`. -/
example (h : FKS2ThetaFloor.v1.theta_asymp_ge_one_below_e30) :
    1 ≤ margin 0 * admissibleBound 121.0961 (3 / 2) 2 5.5666305 (Real.exp 30) :=
  h (Real.exp 30) ⟨by linarith [Real.add_one_le_exp (30 : ℝ)], le_rfl⟩

end FKS2ThetaFloor.v1.Examples
