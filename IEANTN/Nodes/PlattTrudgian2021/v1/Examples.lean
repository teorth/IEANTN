/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.PlattTrudgian2021.v1.Conclusions

/-!
# Examples for `PlattTrudgian2021.v1`
-/

namespace PlattTrudgian2021.v1.Examples

open IEANTN

/-- The numerical comparison with FKS and the decaying bound apply on the same ray. -/
example (hc : theorem_1_classical) (hn : theorem_1_numerical)
    (x : ℝ) (hx : Real.exp 3000 ≤ x) :
    Eψ x ≤ min (admissibleBound 379.6 1.52 1.89 5.573412 x) 4.51e-13 := by
  have row : (3000, 379.6, 1.52, 1.89, 4.51e-13) ∈ table1 :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  exact le_min (hc _ _ _ _ _ row x hx) (hn _ _ _ _ _ row x hx)

end PlattTrudgian2021.v1.Examples
