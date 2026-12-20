/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v2.Conclusions

/-!
# Büthe's Lemma 3 with the factor `1 + 5 / log x`

The conclusion is copied verbatim from `Buthe.v3`. What changes is the proof's inputs.
The paper's (6.14) is false, even with the sign of the `A` term corrected in Lemma 3.
Instead of using the worst-case pointwise bound for the entire integral in (6.17), we use
the actual integral up to one of two cutoffs. The numerical imports are in `ButheMoments.v1`.
-/

namespace Buthe.v7

open IEANTN

/-- Büthe, Lemma 3, both bounds with the corrected sign `−A(a) log x / √x` as in `Buthe.v3`.
The range still starts at `max(a, 10⁷)` and the constant is `5`, not the `8` in `Buthe.v5`. -/
noncomputable def lemma_3_bounds : Prop :=
  ∀ a b c C : ℝ, (10 : ℝ) ^ (7 : ℕ) < b → 12 < a → a < b → c ≤ 0 → 0 ≤ C →
    (∀ x ∈ Set.Icc a b,
      c ≤ (x - Chebyshev.theta x) / Real.sqrt x ∧
        (x - Chebyshev.theta x) / Real.sqrt x ≤ C) →
    ∀ x ∈ Set.Icc (max a ((10 : ℝ) ^ (7 : ℕ))) b,
      (li x - primeCounting x) / (Real.sqrt x / Real.log x) ≤
          (x - Chebyshev.theta x) / Real.sqrt x
            + 2 * C / Real.log x * (1 + 5 / Real.log x)
            - Buthe.v2.lemma3A a * Real.log x / Real.sqrt x ∧
        (x - Chebyshev.theta x) / Real.sqrt x
            + 2 * c / Real.log x * (1 + 5 / Real.log x)
            - Buthe.v2.lemma3A a * Real.log x / Real.sqrt x
          ≤ (li x - primeCounting x) / (Real.sqrt x / Real.log x)

end Buthe.v7
