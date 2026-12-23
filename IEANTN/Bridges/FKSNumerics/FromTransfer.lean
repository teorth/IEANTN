/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKSNumerics.v1.Conclusions
import IEANTN.Nodes.FKSTransfer.v1.Conclusions

/-!
# Bridge: `FKSTransfer.v1` to `FKSNumerics.v1`

`FKSTransfer.v1.psi_classical_above_e200000` restates `FKSNumerics.v1.psi_classical_above_e200000`
verbatim and their fingerprints agree, so the bridge is the identity.

The grounds differ. `FKSNumerics.v1` cites the row `log x₀ = 200000` of the table of FKS
Theorem 1.2, whose value comes from (5.2). `FKSTransfer.v1` proves the same bound from
`FKSInputs.v1`, `MT.v1`, `ZetaZeroes.v1`, `LowZeroes.v1` and `ZeroCountOpen.v1` without (5.2).
-/

namespace IEANTN.Bridges.FKSNumerics

/-- **The bridge.** The transfer proof of the upper tail is the cited row. -/
theorem psi_classical_above_e200000_of_transfer (h : FKSTransfer.v1.psi_classical_above_e200000) :
    FKSNumerics.v1.psi_classical_above_e200000 :=
  h

end IEANTN.Bridges.FKSNumerics
