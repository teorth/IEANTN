/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYDefs

/-! A lower bound for the derivative of the common error scale. -/
namespace JY

open Real IEANTN

/-- The denominator in the exponent is increasing, so its derivative contributes
positively to the logarithmic derivative of the weight. -/
private theorem weight_deriv_lower {L : ℝ} (hL : 40 ≤ L) :
    ∃ w : ℝ, HasDerivAt weight w L ∧ -0.12 * weight L ≤ w := by
  have hLp : 0 < L := by linarith
  have hlog : 1 ≤ log L := (le_log_iff_exp_le hLp).2 (by linarith [exp_one_lt_d9])
  have hlogp : 0 < log L := by linarith
  have hden : 1 ≤ log L ^ ((1 : ℝ) / 5) := one_le_rpow hlog (by norm_num)
  have hdenp : 0 < log L ^ ((1 : ℝ) / 5) := lt_of_lt_of_le zero_lt_one hden
  have hn := (hasDerivAt_rpow_const (p := (3 : ℝ) / 5) (Or.inl hLp.ne')).const_mul (-0.1853)
  have hd := (hasDerivAt_log hLp.ne').rpow_const (p := (1 : ℝ) / 5) (Or.inl hlogp.ne')
  refine ⟨_, (hn.fun_div hd hdenp.ne').exp, ?_⟩
  rw [weight, mul_comm (-0.12)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply (le_div_iff₀ (sq_pos_of_pos hdenp)).2
  have hp : L ^ ((3 : ℝ) / 5 - 1) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hnum : -0.12 ≤ -0.1853 * (3 / 5 * L ^ ((3 : ℝ) / 5 - 1)) := by
    linarith only [hp]
  rw [sq, ← mul_assoc]
  have hmul : -0.12 * log L ^ ((1 : ℝ) / 5) ≤ -0.12 := by linarith only [hden]
  apply le_trans (mul_le_mul_of_nonneg_right (hmul.trans hnum) hdenp.le)
  exact le_sub_iff_add_le.mpr <| add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (by positivity))

/-- The scale grows at least as fast as four fifths of its value divided by `x`. -/
theorem scale_deriv {x : ℝ} (hx : exp 40 ≤ x) :
    ∃ d : ℝ, HasDerivAt scale d x ∧ 0.8 * (scale x / x) ≤ d := by
  have hxp := lt_of_lt_of_le (exp_pos _) hx
  have hL : 40 ≤ log x := (le_log_iff_exp_le hxp).2 hx
  have hLp : 0 < log x := by linarith
  obtain ⟨w, hw, hbound⟩ := weight_deriv_lower hL
  have hlog := hasDerivAt_log hxp.ne'
  have hpow := hlog.rpow_const (p := 0.801) (Or.inl hLp.ne')
  refine ⟨_, ((hasDerivAt_id' x).mul hpow).mul (hw.comp x hlog), ?_⟩
  have hwpos : 0 < weight (log x) := exp_pos _
  have hpowpos : 0 < log x ^ (0.801 : ℝ) := by positivity
  calc
    _ = 0.8 * (log x ^ (0.801 : ℝ) * weight (log x)) := by
      unfold scale
      field_simp
    _ ≤ log x ^ (0.801 : ℝ) * weight (log x) + log x ^ (0.801 : ℝ) * w := by
      linarith only [mul_le_mul_of_nonneg_left hbound hpowpos.le, mul_pos hpowpos hwpos]
    _ ≤ (log x ^ (0.801 : ℝ) + 0.801 * log x ^ ((0.801 : ℝ) - 1)) * weight (log x) +
          log x ^ (0.801 : ℝ) * w := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _ := by
      simp only [Pi.mul_apply]
      field_simp

end JY
