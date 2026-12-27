/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Johnston
import IEANTN.Nodes.JohnstonCounterexamples.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Solution: `JohnstonCounterexamples.v1`

The two negations. The counterexample is in `Johnston`.
`Primes` and `LogIntegral` are copied from `Solutions/ButheNumerics.v2`.
-/

theorem JohnstonCounterexamples.v1.challenge_theorem_3_2_li_minus_riemann_pi_false
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    JohnstonCounterexamples.v1.theorem_3_2_li_minus_riemann_pi_false := by
  refine JohnstonCounterexamples.v1.Johnston.not_theorem_3_2_li_minus_riemann_pi ⟨fun s ↦ ?_⟩
  exact platttrudgian_v1_rh_up_to.false
    ⟨s.1, s.2.1, Set.Icc_subset_Icc_right (by norm_num) s.2.2.1, s.2.2.2⟩

theorem JohnstonCounterexamples.v1.challenge_corollary_3_3_li_minus_riemann_pi_false :
    JohnstonCounterexamples.v1.corollary_3_3_li_minus_riemann_pi_false :=
  JohnstonCounterexamples.v1.Johnston.not_corollary_3_3_li_minus_riemann_pi
