/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Yuze
-/
import IEANTN.Nodes.ButheNumerics.v1.Conclusions
import IEANTN.Nodes.ButheNumericsPi.v1.Conclusions
import IEANTN.Nodes.ButheNumericsRiemannPi.v1.Conclusions

/-!
# Bridge: verified `ButheNumericsPi` and `ButheNumericsRiemannPi` nodes to `ButheNumerics.v1`

Both source nodes derive verbatim counterparts of `ButheNumerics.v1.li_minus_pi_below_1e7` and
`ButheNumerics.v1.li_minus_riemann_pi_below_1e7` from `ButheNumerics.v1.eq_6_2`, so each
implication is the identity. Both are recorded as spare justifications on `ButheNumerics.v1`,
leaving the existing `buthe-computation` justifications designated.
-/

namespace ButheNumerics

/-- `ButheNumericsPi.v1.li_minus_pi_below_1e7` is verbatim
`ButheNumerics.v1.li_minus_pi_below_1e7`. -/
theorem li_minus_pi_below_1e7_from_verified (h : ButheNumericsPi.v1.li_minus_pi_below_1e7) :
    ButheNumerics.v1.li_minus_pi_below_1e7 :=
  h

/-- `ButheNumericsRiemannPi.v1.li_minus_riemann_pi_below_1e7` is verbatim
`ButheNumerics.v1.li_minus_riemann_pi_below_1e7`. -/
theorem li_minus_riemann_pi_below_1e7_from_verified
    (h : ButheNumericsRiemannPi.v1.li_minus_riemann_pi_below_1e7) :
    ButheNumerics.v1.li_minus_riemann_pi_below_1e7 :=
  h

end ButheNumerics
