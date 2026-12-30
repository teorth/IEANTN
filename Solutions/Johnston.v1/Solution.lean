/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Johnston.v1.Conclusions
import IEANTN.Nodes.Johnston.v2.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import JRange

theorem Johnston.v1.challenge_theorem_3_2_psi
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (buthe2016_v1_theorem_2_psi : Buthe2016.v1.theorem_2_psi) :
    Johnston.v1.theorem_3_2_psi := by
  sorry

theorem Johnston.v1.challenge_theorem_3_2_theta
    (johnston_v1_theorem_3_2_psi : Johnston.v1.theorem_3_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (buthe2016_v1_theorem_2_theta : Buthe2016.v1.theorem_2_theta)
    (bklnw_v1_corollary_5_1 : BKLNW.v1.corollary_5_1) :
    Johnston.v1.theorem_3_2_theta := by
  sorry

theorem Johnston.v1.challenge_theorem_3_2_li_minus_riemann_pi
    (johnston_v1_theorem_3_2_psi : Johnston.v1.theorem_3_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v1.theorem_3_2_li_minus_riemann_pi := by
  sorry

theorem Johnston.v1.challenge_theorem_3_2_li_minus_pi
    (johnston_v1_theorem_3_2_theta : Johnston.v1.theorem_3_2_theta)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (buthe2016_v1_theorem_2_li_minus_pi : Buthe2016.v1.theorem_2_li_minus_pi) :
    Johnston.v1.theorem_3_2_li_minus_pi := by
  sorry

theorem Johnston.v1.challenge_corollary_3_3_psi
    (johnston_v1_theorem_3_2_psi : Johnston.v1.theorem_3_2_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v1.corollary_3_3_psi := by
  intro x hx hX
  exact johnston_v1_theorem_3_2_psi _ platttrudgian_v1_rh_up_to x hx
    (JBounds.john_range hx hX)

theorem Johnston.v1.challenge_corollary_3_3_theta
    (johnston_v1_theorem_3_2_theta : Johnston.v1.theorem_3_2_theta)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v1.corollary_3_3_theta := by
  intro x hx hX
  exact johnston_v1_theorem_3_2_theta _ platttrudgian_v1_rh_up_to x hx
    (JBounds.john_range (by linarith) hX)

theorem Johnston.v1.challenge_corollary_3_3_li_minus_riemann_pi
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v1.corollary_3_3_li_minus_riemann_pi := by
  sorry

theorem Johnston.v1.challenge_corollary_3_3_li_minus_pi
    (johnston_v1_theorem_3_2_li_minus_pi : Johnston.v1.theorem_3_2_li_minus_pi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v1.corollary_3_3_li_minus_pi := by
  intro x hx hX
  exact johnston_v1_theorem_3_2_li_minus_pi _ platttrudgian_v1_rh_up_to x hx
    (JBounds.john_range (by linarith) hX)

theorem Johnston.v1.challenge_theorem_4_1_psi
    (johnston_v1_corollary_3_3_psi : Johnston.v1.corollary_3_3_psi) :
    Johnston.v1.theorem_4_1_psi := by
  sorry

theorem Johnston.v1.challenge_theorem_4_1_theta
    (johnston_v1_corollary_3_3_theta : Johnston.v1.corollary_3_3_theta)
    (johnston_v1_theorem_4_1_psi : Johnston.v1.theorem_4_1_psi)
    (bklnw_v1_corollary_5_1 : BKLNW.v1.corollary_5_1) :
    Johnston.v1.theorem_4_1_theta := by
  sorry

theorem Johnston.v1.challenge_theorem_4_1_li_minus_riemann_pi
    (johnston_v1_theorem_4_1_psi : Johnston.v1.theorem_4_1_psi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to)
    (johnston_v2_corollary_3_3_li_minus_riemann_pi : Johnston.v2.corollary_3_3_li_minus_riemann_pi) :
    Johnston.v1.theorem_4_1_li_minus_riemann_pi := by
  sorry

theorem Johnston.v1.challenge_theorem_4_1_li_minus_pi
    (johnston_v1_corollary_3_3_li_minus_pi : Johnston.v1.corollary_3_3_li_minus_pi)
    (johnston_v1_theorem_4_1_theta : Johnston.v1.theorem_4_1_theta) :
    Johnston.v1.theorem_4_1_li_minus_pi := by
  sorry

theorem Johnston.v1.challenge_theorem_5_1
    (johnston_v1_corollary_3_3_li_minus_pi : Johnston.v1.corollary_3_3_li_minus_pi)
    (johnston_v1_theorem_4_1_li_minus_pi : Johnston.v1.theorem_4_1_li_minus_pi)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Johnston.v1.theorem_5_1 := by
  sorry
