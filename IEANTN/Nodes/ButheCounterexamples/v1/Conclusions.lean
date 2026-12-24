/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions

/-!
# Node `ButheCounterexamples.v1`

This node holds Lean proofs that the named printed statements of Büthe, `Buthe.v1.theorem_2_theta`
and `Buthe2016.v1.theorem_2_li_minus_riemann_pi`, are false. It is kept separate so that a receipt
for these counterexamples certifies nothing else.
-/

namespace ButheCounterexamples.v1

/-- **Büthe's Theorem 2, (1.6), is false** (`Buthe.v1.theorem_2_theta`). At `x = 1426.9`,
`θ(x) ≤ 1952 log 2 < 1353.03`, so `x − θ(x) > 73.87`, while `1.95 √x < 73.67`. -/
def theorem_2_theta_false : Prop :=
  ¬ Buthe.v1.theorem_2_theta

/-- **Büthe's (7.1) is false** (`Buthe2016.v1.theorem_2_li_minus_riemann_pi`). At `x = 96.9`,
`π*(x) ≤ 413/15` and `li(x) ≥ 29.378`, while `√x log x / (8π) ≤ 1.792`. The range condition
needs the Riemann hypothesis up to height `22.65` (Büthe's `4.92 √(x / log x)`), which comes from
`PlattTrudgian.v1.rh_up_to`. -/
def theorem_2_li_minus_riemann_pi_false : Prop :=
  ¬ Buthe2016.v1.theorem_2_li_minus_riemann_pi

end ButheCounterexamples.v1
