/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Tactic.NormNum

/-!
# Examples: `PlattTrudgian.v1`

Use the exact height to cover ordinates above the rounded three-trillion cutoff,
including the upper endpoint. The rounded conclusion alone does not cover this case.
-/

namespace PlattTrudgian.v1.Examples

open IEANTN

example (h : rh_up_to_exact) (ρ : ℂ) (hz : ρ ∈ zetaZeroes)
    (hre : ρ.re ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (him : ρ.im ∈ Set.Ioc (3000000000000 : ℝ) 3000175332800) : False := by
  have he : IsEmpty (zetaZeroesIn (Set.Ioo (1 / 2) 1) (Set.Icc 0 3000175332800)) := h
  have hp : 0 ≤ ρ.im := le_trans (by norm_num : (0 : ℝ) ≤ 3000000000000) him.1.le
  exact he.false ⟨ρ, hre, ⟨hp, him.2⟩, hz⟩

end PlattTrudgian.v1.Examples
