/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import EM

/-!
# The cutoff-one Euler-Maclaurin main term

We use Wenzhuo Zhao's order-six formula. After clearing the pole, the slack
in the squared bound is a quartic in `t ^ 2` lying above its endpoint chord.
-/

open Complex

namespace PT

private lemma main_quartic (y : ℝ) (ha : 4 ≤ y) (hb : y ≤ 9) :
    (3 / 4 - (y + 1 / 4) * (225 / 4 + y) / 720) ^ 2 +
      y * (1 / 2 + (y + 1 / 4) / 180) ^ 2 ≤ 0.546 ^ 2 * (1 / 4 + y) := by
  have hy : 0 ≤ y := by linarith
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  apply sub_nonneg.mp
  calc
    0 ≤ (9 - y) * (1227626767 / 414720000000) + (y - 4) * (124527143 / 46080000000) +
        (y - 4) * (9 - y) * (54707 / 4147200 + 71 * y / 259200 + y ^ 2 / 518400) := by
      positivity
    _ = _ := by ring

/-- Bound for the cutoff-one main term on the critical line from height two to three. -/
theorem main_le (t : ℝ) (ha : 2 ≤ t) (hb : t ≤ 3) :
    ‖Hiary.em6Factor 1 (1 / 2 + t * Complex.I)‖ ≤ 0.546 := by
  let s : ℂ := 1 / 2 + t * I
  have hs₂ : ‖s - 1‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im,
      one_re, one_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im]
    ring
  have hs : s - 1 ≠ 0 := by
    intro he
    rw [he, norm_zero] at hs₂
    nlinarith
  have hscale : Hiary.em6Factor 1 s * (s - 1) =
      1 + (s - 1) / 2 + (s - 1) * s / 12 - (s - 1) * s * (s + 1) * (s + 2) / 720 := by
    simp only [Hiary.em6Factor, Nat.cast_one, one_pow, mul_one]
    field_simp
  change ‖Hiary.em6Factor 1 s‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hs) 2)
  rw [← mul_pow, ← norm_mul, hscale, hs₂, Complex.sq_norm, Complex.normSq_apply]
  refine le_trans (le_of_eq ?_) (main_quartic (t ^ 2) (by nlinarith) (by nlinarith))
  simp only [s, add_re, add_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im, I_re, I_im,
    mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im,
    show re 2 = 2 by norm_num, show im 2 = 0 by norm_num]
  ring

end PT
