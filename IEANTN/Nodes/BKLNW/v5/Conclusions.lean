/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.BKLNW.v1.Tables

/-! # Table 8 from Büthe and the FKS middle range -/

namespace BKLNW.v5

/-- The above-threshold reading of all 58 rows, through the last breakpoint. -/
def table8_psi_bound_above : Prop :=
  ∀ p ∈ BKLNW.v1.table8, ∀ x : ℝ,
    Real.exp (p.1 : ℝ) ≤ x → x ≤ Real.exp 25000 → |Chebyshev.psi x - x| ≤ p.2 * x

end BKLNW.v5
