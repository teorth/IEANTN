/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Nodes.DudekPlatt.v4.Conclusions
import IEANTN.Nodes.DudekPlatt.v6.Conclusions

/-!
# Bridge: `DudekPlatt.v6` (Route B1, `exp(9393)`) to `.v4` (`exp(9401)`)

`DudekPlatt.v6.ramanujan_inequality_9393` sharpens `DudekPlatt.v4.ramanujan_inequality_9401` by
`8` log-units using the same `MT.v2.corollary_1` (`R = 6.315`) and repaired
`DudekPlatt.v3.criterion`, beating even Dudek–Platt Footnote 1's unrepaired `exp(9394)`. Since
`exp(9393) < exp(9401)`, `.v6` implies `.v4` pointwise.

**This bridge imports only `Conclusions.lean` files — no `Challenge`, no `Solution`, no `sorry`.**
Registered as a non-designated `bridged` justification on `DudekPlatt.v4`. -/

/-- Route B1 (`x > exp 9393`) implies `DudekPlatt.v4.ramanujan_inequality_9401` (`x > exp 9401`). -/
theorem DudekPlatt.v6.ramanujan_inequality_of_9393_to_v4
    (h : DudekPlatt.v6.ramanujan_inequality_9393) :
    DudekPlatt.v4.ramanujan_inequality_9401 := by
  intro x hx
  exact h x (lt_trans (Real.exp_lt_exp.mpr (by norm_num : (9393 : ℝ) < 9401)) hx)
