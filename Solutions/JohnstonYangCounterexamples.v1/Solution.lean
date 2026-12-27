/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JohnstonYang
import IEANTN.Nodes.JohnstonYangCounterexamples.v1.Conclusions

/-!
# Solution: `JohnstonYangCounterexamples.v1`

The two negations. The counterexamples are in `JohnstonYang`.
`Primes` and `LogIntegral` are copied from `Solutions/ButheNumerics.v2`.
-/

theorem JohnstonYangCounterexamples.v1.challenge_theorem_1_4_theta_false :
    JohnstonYangCounterexamples.v1.theorem_1_4_theta_false :=
  JohnstonYangCounterexamples.v1.JohnstonYang.not_theorem_1_4_theta

theorem JohnstonYangCounterexamples.v1.challenge_theorem_1_4_pi_false :
    JohnstonYangCounterexamples.v1.theorem_1_4_pi_false :=
  JohnstonYangCounterexamples.v1.JohnstonYang.not_theorem_1_4_pi
