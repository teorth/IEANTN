/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.ButheTheorem2.v1.Conclusions
import IEANTN.Nodes.ButheTheorem2Pi.v2.Conclusions
import IEANTN.Nodes.ButheTheorem2RiemannPi.v1.Conclusions
import IEANTN.Nodes.ButheTable2.v1.Conclusions

/-!
# Bridges: verified `Buthe` pipeline nodes → `Buthe.v1`

Five conclusions of `Buthe.v1` have verbatim counterparts with `lean-comparator` receipts:
Theorem 2's `(1.5)` and `(1.7)` in `ButheTheorem2.v1`, `(1.9)` in `ButheTheorem2Pi.v2`, `(1.8)` in
`ButheTheorem2RiemannPi.v1`, and Table 2's interval reading in `ButheTable2.v1`. Each statement
coincides definitionally with `Buthe.v1`'s, so every bridge is the identity.

All four pipeline nodes are proved from `Buthe.v1.table_1_interval_bounds` and
`ButheNumerics.v1.eq_6_2` (`ButheTheorem2RiemannPi.v1` also uses
`ButheNumerics.v1.li_minus_riemann_pi_below_1e7`), so these bridges say that four of Theorem 2's
displays and Table 2 follow from Table 1 and the Section 6 sieve bound.
-/

namespace IEANTN.Bridges.Buthe

/-- `ButheTheorem2.v1.theorem_2_psi` implies `Buthe.v1.theorem_2_psi`. -/
theorem theorem_2_psi_of_pipeline (h : ButheTheorem2.v1.theorem_2_psi) :
    Buthe.v1.theorem_2_psi :=
  h

/-- `ButheTheorem2.v1.theorem_2_theta_lower` implies `Buthe.v1.theorem_2_theta_lower`. -/
theorem theorem_2_theta_lower_of_pipeline (h : ButheTheorem2.v1.theorem_2_theta_lower) :
    Buthe.v1.theorem_2_theta_lower :=
  h

/-- `ButheTheorem2Pi.v2.theorem_2_li_minus_pi` implies `Buthe.v1.theorem_2_li_minus_pi`. -/
theorem theorem_2_li_minus_pi_of_pipeline (h : ButheTheorem2Pi.v2.theorem_2_li_minus_pi) :
    Buthe.v1.theorem_2_li_minus_pi :=
  h

/-- `ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi` implies
`Buthe.v1.theorem_2_li_minus_riemann_pi`. -/
theorem theorem_2_li_minus_riemann_pi_of_pipeline
    (h : ButheTheorem2RiemannPi.v1.theorem_2_li_minus_riemann_pi) :
    Buthe.v1.theorem_2_li_minus_riemann_pi :=
  h

/-- `ButheTable2.v1.table_2_interval_bounds` implies `Buthe.v1.table_2_interval_bounds`. -/
theorem table_2_interval_bounds_of_pipeline (h : ButheTable2.v1.table_2_interval_bounds) :
    Buthe.v1.table_2_interval_bounds :=
  h

end IEANTN.Bridges.Buthe
