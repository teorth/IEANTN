/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import ButheTheta
import Buthe2016
import IEANTN.Nodes.ButheCounterexamples.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Solution: `ButheCounterexamples.v1`

The two negations. The counterexamples are in `ButheTheta` and `Buthe2016`.
`Primes` and `LogIntegral` are copied from `Solutions/ButheNumerics.v2`.
-/

theorem ButheCounterexamples.v1.challenge_theorem_2_theta_false :
    ButheCounterexamples.v1.theorem_2_theta_false :=
  ButheCounterexamples.v1.ButheTheta.not_theorem_2_theta

theorem ButheCounterexamples.v1.challenge_theorem_2_li_minus_riemann_pi_false
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    ButheCounterexamples.v1.theorem_2_li_minus_riemann_pi_false := by
  refine ButheCounterexamples.v1.Buthe2016.not_theorem_2_li_minus_riemann_pi ⟨fun s ↦ ?_⟩
  exact platttrudgian_v1_rh_up_to.false
    ⟨s.1, s.2.1, Set.Icc_subset_Icc_right (by norm_num) s.2.2.1, s.2.2.2⟩
