/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.GuthMaynard2024.v1.Conclusions
import Mathlib.Tactic.NormNum

/-!
# Examples: `GuthMaynard2024.v1`

Choose the constant before either height. At σ = 3/4 the exponent is 5/9,
while at σ = 4/5 it is 3/7. Both estimates include the same ε loss.
-/

namespace GuthMaynard2024.v1.Examples

open IEANTN

example (h : zero_density) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T U : ℝ, 2 ≤ T → 2 ≤ U →
      zetaN' (3 / 4) T ≤ C * T ^ (5 / 9 + ε) ∧
      zetaN' (4 / 5) U ≤ C * U ^ (3 / 7 + ε) := by
  obtain ⟨C, hc, bound⟩ := h ε hε
  refine ⟨C, hc, fun T U ht hu => ?_⟩
  constructor
  · have b := bound (3 / 4) T (by norm_num) (by norm_num) ht
    norm_num at b ⊢
    exact b
  · have b := bound (4 / 5) U (by norm_num) (by norm_num) hu
    norm_num at b ⊢
    exact b

end GuthMaynard2024.v1.Examples
