/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962.v1.Conclusions

/-!
# Bridge: `BKLNW.v1.theta_error_le_one` from `RosserSchoenfeld1962.v1.equation_3_35`

`BKLNW.v1.theta_error_le_one` states `Eθ(x) = |θ(x) − x| / x ≤ 1` for every `2 ≤ x ≤ e³⁰`.
Equivalently `0 ≤ θ(x) ≤ 2 x` throughout the range.

`Chebyshev.theta_nonneg` gives `0 ≤ θ(x)` unconditionally, and `Chebyshev.theta_le_psi` combined
with the Comparator-verified, zero-import bound `RosserSchoenfeld1962.v1.equation_3_35`
(`ψ(x) < 1.03883 x` for all `x > 0`) gives `θ(x) ≤ ψ(x) < 1.03883 x ≤ 2 x`. Thus
`|θ(x) − x| ≤ x` and `Eθ(x) ≤ 1` for all `x > 0` without relying on Büthe's Theorem 2 (1.7) or
Tables 13–14.

Designating this bridge removes `BKLNW.v1.theta_error_le_one` from the unproved leaf set of all
seven downstream dependants (`FKS2.v1.corollary_14`, `corollary_22`, `corollary_23`,
`corollary_26`, `DudekPlattNumerics.v2.pi_lower_pnt`, `pi_upper_pnt`, and
`DudekPlatt.v2.ramanujan_inequality_3915`) without adding any unproved assumptions.
-/

namespace IEANTN.Bridges.BKLNW

open IEANTN

/-- `RosserSchoenfeld1962.v1.equation_3_35` (`ψ(x) < 1.03883 x` for `x > 0`) implies
`BKLNW.v1.theta_error_le_one` (`Eθ(x) ≤ 1` on `[2, e³⁰]`) unconditionally. -/
theorem theta_error_le_one_of_equation_3_35
    (hψ : RosserSchoenfeld1962.v1.equation_3_35) :
    BKLNW.v1.theta_error_le_one := by
  intro x hx2 _
  have hx_pos : 0 < x := by linarith
  have hθ_nonneg : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
  have hθ_le_ψ : Chebyshev.theta x ≤ Chebyshev.psi x := Chebyshev.theta_le_psi x
  have hψ_lt : Chebyshev.psi x < 1.03883 * x := hψ x hx_pos
  have habs : |Chebyshev.theta x - x| ≤ x :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [IEANTN.Eθ]
  exact (div_le_one hx_pos).mpr habs

end IEANTN.Bridges.BKLNW
