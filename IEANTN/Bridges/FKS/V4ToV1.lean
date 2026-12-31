/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import IEANTN.Nodes.FKS.v1.Conclusions
import IEANTN.Nodes.FKS.v4.Conclusions

/-! # Spare bridges from the assembly without BKLNW Table 8 -/

namespace IEANTN.Bridges.FKS

/-- `FKS.v4.psi_bound_all_x` is the identical all-`x` bound stated on `FKS.v1`. -/
theorem psi_bound_all_x_of_v4 (h : FKS.v4.psi_bound_all_x) : FKS.v1.psi_bound_all_x :=
  h

/-- `FKS.v4.psi_classical_bound` (`x ≥ 2`) implies `FKS.v1.psi_classical_bound` (`x ≥ e³⁰`),
since `2 ≤ e³⁰`. -/
theorem psi_classical_bound_of_v4 (h : FKS.v4.psi_classical_bound) :
    FKS.v1.psi_classical_bound := by
  intro x hx
  have h2 : (2 : ℝ) ≤ Real.exp 30 := by
    have := Real.add_one_le_exp (30 : ℝ)
    linarith
  exact h x (le_trans h2 hx)

end IEANTN.Bridges.FKS
