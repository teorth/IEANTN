/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import Corollary26

/-!
# Solution: `FKS2.v1`

The paper's four corollaries. Do **not** import the challenge module — Comparator compares two
modules declaring the same names, so importing it would collide.

Corollary 14 now needs just the FKS bound. The others still import `FKS2.v2.theorem_3`
for the conversion from `Eθ` to `Eπ` and use numerical inputs for the intermediate ranges.

What is left here is instantiation and the numerical ranges: `Support.lean` for shared arithmetic,
`Dawson.lean` for the `D₊` bounds `corollary_22` needs, and one file per corollary.
-/

theorem FKS2.v1.challenge_corollary_14
    (fks_v1_psi_classical_bound : FKS.v1.psi_classical_bound) :
    FKS2.v1.corollary_14 :=
  FKS2Sol.corollary_14 fks_v1_psi_classical_bound

theorem FKS2.v1.challenge_corollary_22
    (fks_v1_psi_classical_bound : FKS.v1.psi_classical_bound)
    (fks2numerics_v1_corollary_22_mid_range : FKS2Numerics.v1.corollary_22_mid_range)
    (fks2_v2_theorem_3 : FKS2.v2.theorem_3) :
    FKS2.v1.corollary_22 :=
  FKS2Sol.corollary_22 fks_v1_psi_classical_bound
    fks2numerics_v1_corollary_22_mid_range
    fks2_v2_theorem_3

theorem FKS2.v1.challenge_corollary_23
    (fks_v1_psi_classical_bound : FKS.v1.psi_classical_bound)
    (fks2numerics_v1_corollary_22_mid_range : FKS2Numerics.v1.corollary_22_mid_range)
    (fks2numerics_v1_table6_row2_floor : FKS2Numerics.v1.table6_row2_floor)
    (fks2numerics_v1_corollary_23_mid_range : FKS2Numerics.v1.corollary_23_mid_range)
    (fks2_v2_theorem_3 : FKS2.v2.theorem_3) :
    FKS2.v1.corollary_23 :=
  FKS2Sol.corollary_23 fks_v1_psi_classical_bound
    fks2numerics_v1_corollary_22_mid_range
    fks2numerics_v1_table6_row2_floor fks2numerics_v1_corollary_23_mid_range
    fks2_v2_theorem_3

theorem FKS2.v1.challenge_corollary_26
    (fks_v1_psi_classical_bound : FKS.v1.psi_classical_bound)
    (fks2numerics_v1_corollary_22_mid_range : FKS2Numerics.v1.corollary_22_mid_range)
    (fks2numerics_v1_table6_row2_floor : FKS2Numerics.v1.table6_row2_floor)
    (fks2numerics_v1_corollary_23_mid_range : FKS2Numerics.v1.corollary_23_mid_range)
    (fks2_v2_theorem_3 : FKS2.v2.theorem_3) :
    FKS2.v1.corollary_26 :=
  FKS2Sol.corollary_26 fks_v1_psi_classical_bound
    fks2numerics_v1_corollary_22_mid_range
    fks2numerics_v1_table6_row2_floor fks2numerics_v1_corollary_23_mid_range
    fks2_v2_theorem_3
