/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.GuthMaynard2024.v1.Conclusions
import IEANTN.Nodes.KLN.v1.Conclusions

/-!
# KLN's simplified zero-density bound from Guth and Maynard

Both conclusions count the same open rectangle with `zetaN'`. KLN allows the constants to
vary with `σ`, so we can choose `ε` after fixing `σ` and use the gap between `20/9` and `8/3`.
This gives no explicit constants for KLN's tables.
-/

namespace IEANTN.Bridges.KLN

/-- Guth and Maynard's Theorem 1.2 suffices for the existential form of KLN's Theorem 1.1. -/
theorem zero_density_of_guth_maynard (h : GuthMaynard2024.v1.zero_density) :
    KLN.v1.zero_density := by
  intro σ hσ hσ'
  obtain ⟨C, hC, bound⟩ := h (4 * (1 - σ) / 9) (by linarith)
  have hcoeff : 15 / (3 + 5 * σ) ≤ 20 / 9 := by
    rw [div_le_iff₀ (by linarith : 0 < 3 + 5 * σ)]
    linarith
  have hexp : 15 * (1 - σ) / (3 + 5 * σ) + 4 * (1 - σ) / 9 ≤ 8 * (1 - σ) / 3 := by
    rw [mul_div_right_comm]
    linarith [mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr hσ'.le)]
  refine ⟨C, 1, hC, one_pos, fun T hT => ?_⟩
  have hT₁ : 1 ≤ T := by linarith
  have hlog : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans_le hT₁)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))
  apply le_add_of_le_of_nonneg _ (by positivity)
  refine (bound σ T (by linarith) hσ' (by linarith)).trans ?_
  calc
    _ ≤ C * T ^ (8 * (1 - σ) / 3) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT₁ hexp) hC.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog (by linarith))

end IEANTN.Bridges.KLN
