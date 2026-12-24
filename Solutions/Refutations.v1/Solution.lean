/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import ButheTheta
import Buthe2016
import JohnstonYang
import IEANTN.Nodes.Refutations.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Solution: `Refutations.v1`

The four negations. The counterexamples are in `ButheTheta`, `Buthe2016` and `JohnstonYang`.
`Primes` and `LogIntegral` are copied from `Solutions/ButheNumerics.v2`.
-/

theorem Refutations.v1.challenge_buthe_theorem_2_theta_false :
    Refutations.v1.buthe_theorem_2_theta_false :=
  Refutations.v1.ButheTheta.not_theorem_2_theta

theorem Refutations.v1.challenge_buthe2016_theorem_2_li_minus_riemann_pi_false
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    Refutations.v1.buthe2016_theorem_2_li_minus_riemann_pi_false := by
  refine Refutations.v1.Buthe2016.not_theorem_2_li_minus_riemann_pi ⟨fun s ↦ ?_⟩
  exact platttrudgian_v1_rh_up_to.false
    ⟨s.1, s.2.1, Set.Icc_subset_Icc_right (by norm_num) s.2.2.1, s.2.2.2⟩

theorem Refutations.v1.challenge_johnston_yang_theorem_1_4_theta_false :
    Refutations.v1.johnston_yang_theorem_1_4_theta_false :=
  Refutations.v1.JohnstonYang.not_theorem_1_4_theta

theorem Refutations.v1.challenge_johnston_yang_theorem_1_4_pi_false :
    Refutations.v1.johnston_yang_theorem_1_4_pi_false :=
  Refutations.v1.JohnstonYang.not_theorem_1_4_pi
