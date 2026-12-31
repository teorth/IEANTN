/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNWTable8Inputs.v1.Tables
import IEANTN.Nodes.Buthe2016.v3.Conclusions

/-! # Numerical hypotheses and error budgets for the five new parameter choices -/

namespace BKLNWTable8Inputs.v1

open IEANTN Buthe2016.v3

/-- As for Büthe's own tables, the numerical calculation does not require RH.
The application of Theorem 1 to an actual `x` will require RH through `T`. -/
def theorem_1_output : Prop :=
  ∀ b c T α δ : ℝ, (b, c, T, α, δ) ∈ rows →
    theorem1Hypotheses c (c / T) (Real.exp (b - α * (c / T))) α ∧
      Real.exp (α * (c / T)) *
          (theorem1E1 c (c / T) (Real.exp (b - α * (c / T))) α +
            theorem1E2 c (c / T) (Real.exp (b - α * (c / T))) +
            theorem1E3 c (c / T) (Real.exp (b - α * (c / T)))) ≤
        margin 0 * δ

end BKLNWTable8Inputs.v1
