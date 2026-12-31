/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.JohnstonYang.v1.Tables

/-!
# Node `JohnstonYangNumerics.v1`

Johnston and Yang's Table 1 gives two bounds for each threshold. This node isolates the
rounding check: the classical column alone implies the numerical column, including the first
row where the maximum is not at the threshold. This lets the numerical step be verified
without having to prove the paper's analytic estimates in the same solution.
-/

namespace JohnstonYangNumerics.v1

open IEANTN JohnstonYang.v1

/-- The `ε₀` column of Theorem 1.1, identical to `JohnstonYang.v1.theorem_1_1_table_numerical`. -/
def theorem_1_1_table_numerical : Prop :=
  ∀ X A B C ε : ℝ, (X, A, B, C, ε) ∈ table1 →
    HasNumericalBound Eψ ε (Real.exp X)

end JohnstonYangNumerics.v1
