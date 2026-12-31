/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.Numerics

/-!
# FKS2 Corollary 22 below the asymptotic cutoff

This is `FKS2Numerics.v1.corollary_22_mid_range` verbatim. The pipeline uses
partial summation at exp 40 and a piecewise bound on the relative error of θ.
-/

namespace FKS2Cor22Mid.v1
open IEANTN

/-- Table 6, row 1, through exp 20000. -/
def corollary_22_mid_range : Prop :=
  ∀ x ∈ Set.Icc (2 : ℝ) (Real.exp 20000),
    Eπ x ≤ margin 0 * admissibleBound 9.2211 (3 / 2) 0.84768363 1 x

end FKS2Cor22Mid.v1
