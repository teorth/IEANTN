/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.HiaryPatelYang.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2015.v1.Conclusions

/-!
# Bridge: `HiaryPatelYang.v1` and the small-`t` lemma → `PlattTrudgian2015.v1.theorem_1`

For `t ≥ 3`, Hiary, Patel and Yang's `0.618` is below `0.732`. The range `2 ≤ t < 3` is inside the
paper's own small-`t` lemma. Neither input uses the large-`t` argument of Platt and Trudgian.
-/

namespace IEANTN.Bridges.PlattTrudgian2015

open IEANTN

/-- `HiaryPatelYang.v1.zeta_half_line_bound` and `PlattTrudgian2015.v1.lemma_small_t` imply
`PlattTrudgian2015.v1.theorem_1`. -/
theorem bridge_hpy_to_theorem_1 (h : HiaryPatelYang.v1.zeta_half_line_bound)
    (hs : PlattTrudgian2015.v1.lemma_small_t) :
    PlattTrudgian2015.v1.theorem_1 := by
  intro t ht
  by_cases h3 : 3 ≤ t
  · have hprod : 0 ≤ t ^ ((1 : ℝ) / 6) * Real.log t :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
    calc ‖riemannZeta (1 / 2 + t * Complex.I)‖
        ≤ 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t := h t h3
      _ ≤ 0.732 * t ^ ((1 : ℝ) / 6) * Real.log t := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) hprod
  · exact (hs t ht (le_trans (le_of_lt (not_le.mp h3)) (by norm_num))).le

end IEANTN.Bridges.PlattTrudgian2015
