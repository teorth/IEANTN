/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.DudekPlatt.v5.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions

/-!
# Bridge: `DudekPlatt.v5.ramanujan_inequality_3159` → `JohnstonYang.v1.theorem_1_5`

Both state Ramanujan's inequality `π(x)² < (e x / log x) · π(x / e)` in the same form.
`DudekPlatt.v5` has it for `x > e^3159`, Johnston and Yang for `x ≥ e^3361`, and
`e^3159 < e^3361`, so the first range contains the second.

Not designated: `JohnstonYang.v1.theorem_1_5` stays on the paper, whose route is Platt and
Trudgian's argument fed with Corollary 1.2. This bridge records that the result also follows from
the receipted `DudekPlatt.v5`.
-/

namespace IEANTN.Bridges.JohnstonYang

/-- `DudekPlatt.v5.ramanujan_inequality_3159` implies `JohnstonYang.v1.theorem_1_5`. -/
theorem bridge_dudekplatt_to_theorem_1_5 (h : DudekPlatt.v5.ramanujan_inequality_3159) :
    JohnstonYang.v1.theorem_1_5 := fun x hx ↦
  h x (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (3159 : ℝ) < 3361)) hx)

end IEANTN.Bridges.JohnstonYang
