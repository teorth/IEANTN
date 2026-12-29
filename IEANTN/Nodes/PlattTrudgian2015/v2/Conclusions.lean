/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Zeta

/-! # Platt and Trudgian, Lemma 4 -/

namespace PlattTrudgian2015.v2

/-- Platt and Trudgian, Lemma 4. The strict inequality includes both endpoints. -/
def lemma_small_t : Prop :=
  ∀ t : ℝ, 2 ≤ t → t ≤ 5.867e9 →
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ < 0.732 * t ^ ((1 : ℝ) / 6) * Real.log t

end PlattTrudgian2015.v2
