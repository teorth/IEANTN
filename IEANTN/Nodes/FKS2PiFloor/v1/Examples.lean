/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.FKS2PiFloor.v1.Conclusions

/-!
# Examples: `FKS2PiFloor.v1`

Consequences of `table6_row2_floor`, taken as a hypothesis, on `[exp 1, exp 6]`.
-/

namespace FKS2PiFloor.v1.Examples

open IEANTN

/-- At the left endpoint `exp 1`. -/
example (h : FKS2PiFloor.v1.table6_row2_floor) :
    Eπ (Real.exp 1) ≤ margin 0 * admissibleBound 0.826 0.25 1 5.5666305 (Real.exp 1) :=
  h (Real.exp 1) ⟨le_rfl, Real.exp_le_exp.mpr (by norm_num)⟩

/-- At the right endpoint `exp 6`. -/
example (h : FKS2PiFloor.v1.table6_row2_floor) :
    Eπ (Real.exp 6) ≤ margin 0 * admissibleBound 0.826 0.25 1 5.5666305 (Real.exp 6) :=
  h (Real.exp 6) ⟨Real.exp_le_exp.mpr (by norm_num), le_rfl⟩

/-- At a general `x` in `[exp 1, exp 6]`. -/
example (h : FKS2PiFloor.v1.table6_row2_floor) (x : ℝ)
    (hx1 : Real.exp 1 ≤ x) (hx2 : x ≤ Real.exp 6) :
    Eπ x ≤ margin 0 * admissibleBound 0.826 0.25 1 5.5666305 x :=
  h x ⟨hx1, hx2⟩

end FKS2PiFloor.v1.Examples
