/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import Mathlib.Tactic.NormNum
import IEANTN.Nodes.LowZeroes.v1.Conclusions

/-!
# Examples for `LowZeroes.v1`
-/

namespace LowZeroes.v1.Examples

open IEANTN

/-- The first-ordinate computation excludes every real part, including `1 / 2`. -/
example (h : no_zeroes_below_first_ordinate) (s : ℂ) (hpos : 0 < s.im) (ht : s.im ≤ 14) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hlt : s.im < 14.134725 / margin 0 := lt_of_le_of_lt ht (by norm_num [margin])
  have hs : s ∈ zetaZeroesIn Set.univ (Set.Ioo 0 (14.134725 / margin 0)) :=
    ⟨Set.mem_univ _, ⟨hpos, hlt⟩, hz⟩
  have hempty : zetaZeroesIn Set.univ (Set.Ioo 0 (14.134725 / margin 0)) = ∅ := h
  rw [hempty] at hs
  exact hs

end LowZeroes.v1.Examples
