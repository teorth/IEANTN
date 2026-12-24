/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions

/-!
# Node `Refutations.v1`

Formal negations of published inequalities that other nodes mark `refuted`. Each source node
keeps its statement as printed; this node states that the statement is false, so a Comparator
receipt for a counterexample cannot certify anything else.
-/

namespace Refutations.v1

/-- **Büthe's Theorem 2, (1.6), is false** (`Buthe.v1.theorem_2_theta`). At `x = 1426.9`,
`θ(x) ≤ 1952 log 2 < 1353.03`, so `x − θ(x) > 73.87`, while `1.95 √x < 73.67`. -/
def buthe_theorem_2_theta_false : Prop :=
  ¬ Buthe.v1.theorem_2_theta

/-- **Büthe's (7.1) is false** (`Buthe2016.v1.theorem_2_li_minus_riemann_pi`). At `x = 96.9`,
`π*(x) ≤ 413/15` and `li(x) ≥ 29.378`, while `√x log x / (8π) ≤ 1.792`. The range condition
needs the Riemann hypothesis up to height `27.43`, which comes from `PlattTrudgian.v1.rh_up_to`. -/
def buthe2016_theorem_2_li_minus_riemann_pi_false : Prop :=
  ¬ Buthe2016.v1.theorem_2_li_minus_riemann_pi

/-- **The `θ` line of Johnston and Yang's Theorem 1.4 is false**
(`JohnstonYang.v1.theorem_1_4_theta`). At `x = 28`, `|θ(x) − x| ≥ 8.76`, while the right side
is below `8.55`. -/
def johnston_yang_theorem_1_4_theta_false : Prop :=
  ¬ JohnstonYang.v1.theorem_1_4_theta

/-- **The `π` line of Johnston and Yang's Theorem 1.4 is false**
(`JohnstonYang.v1.theorem_1_4_pi`). At `x = 28.9`, `π(x) = 9` and `li(x) > 11.54`, while the
right side is below `2.34`. -/
def johnston_yang_theorem_1_4_pi_false : Prop :=
  ¬ JohnstonYang.v1.theorem_1_4_pi

end Refutations.v1
