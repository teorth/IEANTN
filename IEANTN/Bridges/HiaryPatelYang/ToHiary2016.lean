/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.HiaryPatelYang.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions

/-!
# Bridge: `HiaryPatelYang.v1` → `Hiary2016.v1` (the `t ≥ 3` subconvexity bound)

Hiary, Patel and Yang's Theorem 1.1 has `0.618` where `Hiary2016.v1.zeta_half_line_bound` has the
corrected `0.77`, in the same shape and range. For `t ≥ 3`, `t^{1/6} log t ≥ 0`, so the smaller
constant gives the larger one.

Not designated: `Hiary2016.v1` has its own Comparator receipt, which outranks a citation.
`KLN.v1.subconvexity_bound` reaches the bound through `IEANTN/Bridges/KLN/FromHiary2016.lean`.
-/

namespace IEANTN.Bridges.HiaryPatelYang

open IEANTN

/-- `HiaryPatelYang.v1.zeta_half_line_bound` (`0.618`) implies
`Hiary2016.v1.zeta_half_line_bound` (`0.77`). -/
theorem bridge_hpy_to_hiary2016 (h : HiaryPatelYang.v1.zeta_half_line_bound) :
    Hiary2016.v1.zeta_half_line_bound := by
  intro t ht
  have hprod : 0 ≤ t ^ ((1 : ℝ) / 6) * Real.log t :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg (by linarith))
  calc ‖riemannZeta (1 / 2 + t * Complex.I)‖
      ≤ 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t := h t ht
    _ ≤ 0.77 * t ^ ((1 : ℝ) / 6) * Real.log t := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) hprod

end IEANTN.Bridges.HiaryPatelYang
