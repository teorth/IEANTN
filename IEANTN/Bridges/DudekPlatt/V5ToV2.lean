/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Nodes.DudekPlatt.v2.Conclusions
import IEANTN.Nodes.DudekPlatt.v5.Conclusions

/-!
# Bridge: `DudekPlatt.v5` to `.v2`

`DudekPlatt.v5` proves Ramanujan's inequality above `exp(3159)` from `DudekPlatt.v3.criterion` and
`FKS2.v1.corollary_22` alone; `DudekPlatt.v2` states the same inequality above `exp(3915)`. Since
`exp(3159) < exp(3915)` and both use strict `<`, every `x > exp(3915)` satisfies `x > exp(3159)`,
so `.v5`'s conclusion implies `.v2`'s pointwise.

**This bridge imports only `Conclusions.lean` files — no `Challenge`, no `Solution`, no `sorry`.**
It is registered as a non-designated `bridged` justification on `DudekPlatt.v2`, which keeps its
direct `lean-comparator` receipt as its designated justification. -/

/-- `DudekPlatt.v5` (`x > exp 3159`) implies `DudekPlatt.v2` (`x > exp 3915`) by threshold
monotonicity. -/
theorem DudekPlatt.v5.ramanujan_inequality_of_3159_to_v2
    (h : DudekPlatt.v5.ramanujan_inequality_3159) :
    DudekPlatt.v2.ramanujan_inequality_3915 := by
  intro x hx
  exact h x (lt_trans (Real.exp_lt_exp.mpr (by norm_num : (3159 : ℝ) < 3915)) hx)
