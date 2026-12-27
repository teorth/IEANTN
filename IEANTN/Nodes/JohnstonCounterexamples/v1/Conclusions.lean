/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Johnston.v1.Conclusions

/-!
# Node `JohnstonCounterexamples.v1`

The negations of the two refuted conclusions of `Johnston.v1`, the `π*` lines of Johnston's
Theorem 3.2 and Corollary 3.3. Both fail at `x = 96.9`. Each is the counterexample in that node's
`refuted` block, stated as a proposition so that it can carry a Lean proof.
-/

namespace JohnstonCounterexamples.v1

/-- **Johnston's Theorem 3.2, the `π*` line, is false**
(`Johnston.v1.theorem_3_2_li_minus_riemann_pi`). At `x = 96.9`, `π*(x) ≤ 413/15` and
`li(x) ≥ 29.378`, while `√x log x / (8π) ≤ 1.792`. The range condition
`(9.06 / log log x) √(x / log x) ≤ T` needs the Riemann hypothesis up to height `27.43`, which comes
from `PlattTrudgian.v1.rh_up_to`. -/
def theorem_3_2_li_minus_riemann_pi_false : Prop :=
  ¬ Johnston.v1.theorem_3_2_li_minus_riemann_pi

/-- **Johnston's Corollary 3.3, the `π*` line, is false**
(`Johnston.v1.corollary_3_3_li_minus_riemann_pi`). The same point, `x = 96.9`, with no
hypothesis. -/
def corollary_3_3_li_minus_riemann_pi_false : Prop :=
  ¬ Johnston.v1.corollary_3_3_li_minus_riemann_pi

end JohnstonCounterexamples.v1
