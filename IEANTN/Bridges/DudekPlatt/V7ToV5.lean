/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant (AI-assisted)
-/
import IEANTN.Nodes.DudekPlatt.v5.Conclusions
import IEANTN.Nodes.DudekPlatt.v7.Conclusions

/-!
# Bridge from the Axler bound to `DudekPlatt.v5`

A non-designated alternative to the existing comparator proof.
-/

/-- The bound at Axler's threshold gives a second route to the `exp 3159` result. -/
theorem DudekPlatt.v7.ramanujan_inequality_to_v5
    (h : DudekPlatt.v7.ramanujan_inequality_3158_442) :
    DudekPlatt.v5.ramanujan_inequality_3159 := by
  intro x hx
  exact h x ((Real.exp_le_exp.mpr (by norm_num : (3158.442 : ℝ) ≤ 3159)).trans hx.le)
