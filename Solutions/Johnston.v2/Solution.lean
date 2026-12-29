/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v2.Conclusions
import IEANTN.Nodes.Johnston.v1.Conclusions
import IEANTN.Nodes.Johnston.v2.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import JohnstonRange

/-!
# Partial solution: `Johnston.v2`

Corollary 3.3 follows from the supplied Theorem 3.2 at the Platt-Trudgian height.
Theorem 3.2 remains open: the Büthe input gives only a non-strict inequality in
its range, and extending the estimate requires a partial summation argument.
-/

theorem Johnston.v2.challenge_theorem_3_2_li_minus_riemann_pi
    (johnston_v1_theorem_3_2_psi : Johnston.v1.theorem_3_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (buthe2016_v2_theorem_2_li_minus_riemann_pi : Buthe2016.v2.theorem_2_li_minus_riemann_pi) :
    Johnston.v2.theorem_3_2_li_minus_riemann_pi := by
  sorry

theorem Johnston.v2.challenge_corollary_3_3_li_minus_riemann_pi
    (johnston_v2_theorem_3_2_li_minus_riemann_pi : Johnston.v2.theorem_3_2_li_minus_riemann_pi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v2.corollary_3_3_li_minus_riemann_pi := by
  intro x hx hX
  exact johnston_v2_theorem_3_2_li_minus_riemann_pi (3 * 10 ^ (12 : ℕ))
    platttrudgian_v1_rh_up_to x hx (Johnston.v2.withinRange_of_le hx hX)
