/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKS2Numerics.v1.Conclusions
import IEANTN.Nodes.FKS2Cor23Mid.v1.Conclusions

/-!
# Bridge: `FKS2Cor23Mid.v1` → `FKS2Numerics.v1`

`FKS2Cor23Mid.v1.corollary_23_mid_range` states the middle stretch `[e⁶, e²⁰⁰⁰⁰]` of FKS2's
Corollary 23 verbatim, margin factor included, and carries a `lean-comparator` receipt (run
`50516293746`) proving it from `FKS2.v1.corollary_14`, `FKS2.v2.theorem_3`, `CH2.v1.corollary_1_3_psi`,
`BKLNW.v2.corollary_5_1` and `Buthe.v1.theorem_2_psi`. The statements coincide definitionally, so the
bridge is the identity.
-/

namespace IEANTN.Bridges.FKS2Numerics

/-- `FKS2Cor23Mid.v1.corollary_23_mid_range` implies `FKS2Numerics.v1.corollary_23_mid_range`. -/
theorem corollary_23_mid_range_of_pipeline (h : FKS2Cor23Mid.v1.corollary_23_mid_range) :
    FKS2Numerics.v1.corollary_23_mid_range :=
  h

end IEANTN.Bridges.FKS2Numerics
