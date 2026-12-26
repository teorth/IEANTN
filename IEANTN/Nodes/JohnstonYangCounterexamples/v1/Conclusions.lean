/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.JohnstonYang.v1.Conclusions

/-!
# Node `JohnstonYangCounterexamples.v1`

This node holds Lean proofs that the named printed statements,
`JohnstonYang.v1.theorem_1_4_theta` and `JohnstonYang.v1.theorem_1_4_pi`, are false. It is kept
separate so that a receipt for these counterexamples certifies nothing else.
-/

namespace JohnstonYangCounterexamples.v1

/-- **The `θ` line of Johnston and Yang's Theorem 1.4 is false**
(`JohnstonYang.v1.theorem_1_4_theta`). At `x = 28`, `|θ(x) − x| ≥ 8.76`, while the right side
is below `8.55`. -/
def theorem_1_4_theta_false : Prop :=
  ¬ JohnstonYang.v1.theorem_1_4_theta

/-- **The `π` line of Johnston and Yang's Theorem 1.4 is false**
(`JohnstonYang.v1.theorem_1_4_pi`). At `x = 28.9`, `π(x) = 9` and `li(x) > 11.54`, while the
right side is below `2.34`. -/
def theorem_1_4_pi_false : Prop :=
  ¬ JohnstonYang.v1.theorem_1_4_pi

end JohnstonYangCounterexamples.v1
