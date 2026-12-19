/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard (AI-assisted)
-/
import IEANTN.Nodes.FKS.v1.Conclusions
import IEANTN.Nodes.FKS.v3.Conclusions

/-!
# Bridge: `FKS.v3` to `FKS.v1`

`FKS.v3` holds a Comparator-verified proof assembling Fiori–Kadiri–Swidinsky's classical bound
`Eψ(x) ≤ 121.096 (log x / R)^{3/2} exp(−2 √(log x / R))` (`R = 5.5666305`) for all `x ≥ 2` and
deriving the all-`x` bound `Eψ(x) < 9.22022 (log x)^{3/2} exp(−0.8476836 √(log x))` for all
`x > 2` from `BKLNW.v1.table8_psi_bound_above`, `FKSNumerics.v1.psi_classical_mid_range`, and
`FKSNumerics.v1.psi_classical_above_e200000`.

* `FKS.v3.psi_bound_all_x` is identical to `FKS.v1.psi_bound_all_x`.
* `FKS.v3.psi_classical_bound` holds from `x₀ = 2`, which immediately implies
  `FKS.v1.psi_classical_bound` at `x₀ = e³⁰` since `2 ≤ e³⁰`.

Registered as a spare (non-designated) `bridged` justification on both conclusions of `FKS.v1`,
preserving `designated: fks-paper` so downstream nodes (`FKS.v2`, `FKS2.v1`) do not inherit the
unproved numerical/literature assumptions of `FKS.v3`'s imports (`BKLNW.v1.table8_psi_bound_above`,
`FKSNumerics.v1.*`) until those upstream dependencies are discharged. Meanwhile, the bridge is
compiled in the core build on every push, keeping the machine-checked link from `FKS.v3`'s
Comparator-verified assembly to `FKS.v1` alive.
-/

namespace IEANTN.Bridges.FKS

/-- `FKS.v3.psi_bound_all_x` is the identical all-`x` bound stated on `FKS.v1`. -/
theorem psi_bound_all_x_of_v3 (h : FKS.v3.psi_bound_all_x) : FKS.v1.psi_bound_all_x :=
  h

/-- `FKS.v3.psi_classical_bound` (`x ≥ 2`) implies `FKS.v1.psi_classical_bound` (`x ≥ e³⁰`),
since `2 ≤ e³⁰`. -/
theorem psi_classical_bound_of_v3 (h : FKS.v3.psi_classical_bound) :
    FKS.v1.psi_classical_bound := by
  intro x hx
  have h2 : (2 : ℝ) ≤ Real.exp 30 := by
    have := Real.add_one_le_exp (30 : ℝ)
    linarith
  exact h x (le_trans h2 hx)

end IEANTN.Bridges.FKS
