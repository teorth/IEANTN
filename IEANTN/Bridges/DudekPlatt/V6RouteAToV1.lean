/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Nodes.DudekPlatt.v1.Conclusions
import IEANTN.Nodes.DudekPlatt.v6.Conclusions

/-!
# Bridge: `DudekPlatt.v6` (Route A, `exp(9657.8)`) to `.v1` (`exp(9658)`)

`DudekPlatt.v6.ramanujan_inequality_9657_8` proves Ramanujan's inequality for all
`x > exp(9657.8)` directly at Dudek and Platt's own `R = 6.455` (`Trudgian2016.v1.theorem_1_theta`)
and own `xₐ = exp(9656.8)` via the repaired `DudekPlatt.v3.criterion`. Since
`exp(9657.8) < exp(9658)`, every `x ≥ exp(9658)` satisfies `x > exp(9657.8)`, directly recovering
`DudekPlatt.v1.ramanujan_inequality` and settling Issue #63 Route A affirmatively.

**This bridge imports only `Conclusions.lean` files — no `Challenge`, no `Solution`, no `sorry`.**
Registered as a non-designated `bridged` justification on `DudekPlatt.v1`. -/

/-- Route A (`x > exp 9657.8`) implies `DudekPlatt.v1.ramanujan_inequality` (`x ≥ exp 9658`). -/
theorem DudekPlatt.v6.ramanujan_inequality_of_9657_8_to_v1
    (h : DudekPlatt.v6.ramanujan_inequality_9657_8) :
    DudekPlatt.v1.ramanujan_inequality := by
  intro x hx
  exact h x (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by norm_num : (9657.8 : ℝ) < 9658)) hx)
