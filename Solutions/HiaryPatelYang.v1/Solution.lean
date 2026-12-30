/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.HiaryPatelYang.v1.Conclusions
import MiddleRange

/-! # Partial solution: Hiary–Patel–Yang, Theorem 1.1 -/

namespace HiaryPatelYang.v1

private theorem zeta_bound_small {t : ℝ} (ht : 3 ≤ t) (hsmall : t < 4096) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  sorry

private theorem zeta_bound_large {t : ℝ} (hlarge : 16777216 < t) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 0.618 * t ^ ((1 : ℝ) / 6) * Real.log t := by
  sorry

theorem challenge_zeta_half_line_bound : zeta_half_line_bound := by
  intro t ht
  rcases lt_or_ge t 4096 with hsmall | hlo
  · exact zeta_bound_small ht hsmall
  rcases le_or_gt t 16777216 with hhi | hlarge
  · exact zeta_bound_middle hlo hhi
  · exact zeta_bound_large hlarge

end HiaryPatelYang.v1
