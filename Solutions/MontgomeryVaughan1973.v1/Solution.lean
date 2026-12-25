/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.MontgomeryVaughan1973.v1.Conclusions
import WheelSmallY
import LargeSieveBrunTitchmarsh

/-!
# Solution: `MontgomeryVaughan1973.v1`

Proves `MontgomeryVaughan1973.v1.challenge_theorem_2` (`∀ x y : ℝ, 0 < x → 1 < y →
primeCounting (x + y) - primeCounting x < 2 * y / log y`), combining the small-range mod-`30`
wheel inequality (`1 < y ≤ 1500`, `WheelSmallY.brun_titchmarsh_le_1500`) with the individual
Farey-spacing weighted large sieve inequality (`y > 1500`,
`LargeSieveBrunTitchmarsh.brun_titchmarsh_gt_1500`).
-/

theorem MontgomeryVaughan1973.v1.challenge_theorem_2 : MontgomeryVaughan1973.v1.theorem_2 := by
  intro x y hx hy
  by_cases hy1500 : y ≤ 1500
  · exact MontgomeryVaughan1973.v1.WheelSmallY.brun_titchmarsh_le_1500 hx hy hy1500
  · exact MontgomeryVaughan1973.v1.LargeSieveBrunTitchmarsh.brun_titchmarsh_gt_1500 hx (by linarith)
