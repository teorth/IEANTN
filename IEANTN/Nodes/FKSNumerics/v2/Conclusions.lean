/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.Numerics

/-!
# Two bounds from the FKS cell record

The largest coefficient on the whole grid is too expensive near the left endpoint
of the partial summation argument. Keep the smaller bound through log x = 4000.
Both coefficients come from recomputing the cells, not from rounding the paper.
-/

namespace FKSNumerics.v2
open IEANTN Real

/-- Two budgets for the finite interval needed by FKS2 Corollary 22. -/
def psi_two_ranges : Prop :=
  ∀ x ∈ Set.Icc (exp 1000) (exp 20000),
    Eψ x ≤ margin 0 * admissibleBound (if log x ≤ 4000 then 113.91 else 121.0565)
      (3 / 2) 2 5.5666305 x

end FKSNumerics.v2
