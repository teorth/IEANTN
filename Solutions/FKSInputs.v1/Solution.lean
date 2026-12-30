/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Perron
import IEANTN.Nodes.KLN.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Partial solution: `FKSInputs.v1`

The Perron argument reduces to one signed explicit formula at an auxiliary height.
The independent density challenge remains open.
-/

theorem FKSInputs.v1.chj_signed_formula : FKSInputs.v1.signedFormula := by
  sorry

theorem FKSInputs.v1.challenge_perron : FKSInputs.v1.perron :=
  FKSInputs.v1.perron_of_signedFormula FKSInputs.v1.chj_signed_formula

theorem FKSInputs.v1.challenge_density_bound
    (kln_v1_subconvexity_bound : KLN.v1.subconvexity_bound)
    (platttrudgian_v1_rh_up_to : PlattTrudgian.v1.rh_up_to) :
    FKSInputs.v1.density_bound := by
  sorry
