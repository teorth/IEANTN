/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Inverse
import PsiBound

/-!
# Transferring the small-range bound through the correction term

The derivative of `G3` is too small before `exp 16`. For the inverse Abel sum
we need to majorize a different integrand. We can do this starting at 1422 by
subtracting `19 √t (15 - log t)² / log⁴ t` from `1.95 G3(t) log t`. This still
leaves room for the initial value and joins the desired envelope from below.
-/

namespace ButheTransfer

open Real IEANTN Set MeasureTheory

private noncomputable def H (t : ℝ) : ℝ :=
  1.95 * G3 t * log t - 19 * √t * (15 - log t) ^ 2 / log t ^ 4

private noncomputable def rate (t : ℝ) : ℝ :=
  √t / log t * (1.95 + 3.9 / log t + 19.5 / log t ^ 2) / t

private noncomputable def excess (L : ℝ) : ℝ :=
  (42.9 * L - 561.6) * L + 19 * (15 - L) * (2 * L + (4 - L / 2) * (15 - L))

private lemma excess_nonneg {L : ℝ} (h : L ≤ 17) : 0 ≤ excess L := by
  have h₁ : 0 ≤ (80.9 - 9.5 * (L - 10) - 10) * (L - 10) ^ 2 :=
    mul_nonneg (by linarith only [h]) (sq_nonneg _)
  unfold excess
  nlinarith only [h₁, sq_nonneg (L - 10 + 2.945), sq_nonneg (L - 10)]

set_option maxHeartbeats 800000 in
private lemma deriv_H {t : ℝ} (ht : 1 < t) :
    HasDerivAt H (rate t + excess (log t) / (√t * log t ^ 5)) t := by
  have h0 := zero_lt_one.trans ht
  have hs := sqrt_pos.mpr h0
  have hl := log_pos ht
  have hL := Real.hasDerivAt_log h0.ne'
  have hS := Real.hasDerivAt_sqrt h0.ne'
  have hA := ((hasDerivAt_G3 ht).const_mul 1.95).mul hL
  have hB := ((hS.const_mul 19).mul ((hL.const_sub 15).pow 2)).div
    (hL.pow 4) (pow_ne_zero 4 hl.ne')
  refine (hA.sub hB).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply, G3, f, rate, excess]
  rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [sq_sqrt h0.le],
    show √t / log t * (1.95 + 3.9 / log t + 19.5 / log t ^ 2) / t =
      √t / log t * (1.95 + 3.9 / log t + 19.5 / log t ^ 2) / (√t ^ 2) by rw [sq_sqrt h0.le]]
  field_simp
  ring

private lemma initial : 0.86 * √1422 ≤ H 1422 := by
  have hl := log_anchor_lower
  have hu : log 1422 ≤ 7.3 := by
    have h := log_le_log (by norm_num) (show (1422 : ℝ) ^ 2 ≤ 2 ^ 21 by norm_num)
    rw [log_pow, log_pow] at h
    norm_num at h
    linarith [log_two_lt_d9]
  have h0 : 0 < log 1422 := by linarith
  rw [mul_comm]
  calc
    _ ≤ √1422 * (3.9 / 7.3 * (1 + 4 / 7.3 + 48 / 7.3 ^ 2) -
        19 * (15 - 7.25) ^ 2 / 7.25 ^ 4) := by gcongr; norm_num
    _ ≤ √1422 * (3.9 / log 1422 * (1 + 4 / log 1422 + 48 / log 1422 ^ 2) -
        19 * (15 - log 1422) ^ 2 / log 1422 ^ 4) := by
      have hn : 0 ≤ 15 - log 1422 := by linarith
      gcongr
    _ = H 1422 := by unfold H G3; field_simp; ring

private lemma base (hpi : ButheNumericsPi.v1.li_minus_pi_below_1e7) :
    let a : ℝ := 10 ^ (7 : ℕ)
    li a - primeCounting a - (a - Chebyshev.theta a) / log a ≤ 1.95 * G3 a := by
  let a : ℝ := 10 ^ (7 : ℕ)
  have ha : 1422 ≤ a := by norm_num [a]
  have ha1 : 1 < a := by norm_num [a]
  have hlog : log a ≤ 17 := by
    unfold a
    rw [log_pow, log_ten_eq]
    norm_num
    linarith [log_two_lt_d9, log_five_lt_d9]
  have hI : ∫ t in (1422 : ℝ)..a, rate t ≤ H a - H 1422 := by
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ha
      (fun t ht ↦ (deriv_H (show 1 < t by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦ (deriv_H (show 1 < t by linarith [ht.1])).hasDerivWithinAt) ?_ ?_
    · refine ContinuousOn.integrableOn_compact (f := rate) isCompact_Icc ?_
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl : 0 < log t := log_pos (by linarith [ht.1])
      unfold rate
      fun_prop (disch := positivity)
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl := log_pos (show 1 < t by linarith [ht.1])
      exact le_add_of_nonneg_right (div_nonneg
        (excess_nonneg ((log_le_log ht0 ht.2.le).trans hlog))
        (mul_nonneg (sqrt_nonneg _) (by positivity)))
  have hb : (li a - primeCounting a) * log a - (a - Chebyshev.theta a) ≤ H a := by
    refine (inverse hpi ha le_rfl).trans ?_
    exact (add_le_add initial hI).trans (by linarith)
  have hl := log_pos ha1
  have hc : H a ≤ 1.95 * G3 a * log a := sub_le_self _ (by positivity)
  dsimp only
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  rw [le_div_iff₀ hl]
  linarith only [hb.trans hc]

private lemma theta_bound (heq : ButheNumerics.v1.eq_6_2) (hT : Buthe.v1.table_1_interval_bounds)
    {x : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x)
    (hX : x ≤ 10 ^ (19 : ℕ)) :
    (x - Chebyshev.theta x) / (x * log x ^ 2) ≤ 1.95 * f x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hl := log_pos (show 1 < x by linarith)
  have hs := sqrt_pos.mpr hx0
  have h48 : log x ≤ 48 := by
    apply le_trans (log_le_log hx0 hX)
    rw [log_pow, log_ten_eq]
    norm_num
    linarith [log_two_lt_d9, log_five_lt_d9]
  have h : (x - Chebyshev.theta x) / √x ≤ 1.95 := by
    refine (endpoint heq hT hx hX).trans ?_
    field_simp
    linarith only [h48, pow_pos hl 3]
  calc
    _ = ((x - Chebyshev.theta x) / √x) * f x := by
      unfold f
      field_simp
      rw [sq_sqrt hx0.le, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (f_nonneg x)

/-- The sharper leading constant on the range not covered by the imported π estimate. -/
theorem large (heq : ButheNumerics.v1.eq_6_2) (hT : Buthe.v1.table_1_interval_bounds)
    (hpi : ButheNumericsPi.v1.li_minus_pi_below_1e7)
    {x : ℝ} (hx : 10 ^ (7 : ℕ) ≤ x) (hX : x ≤ 10 ^ (19 : ℕ)) :
    li x - primeCounting x ≤ √x / log x * (1.942 + 3.9 / log x + 19.5 / log x ^ 2) := by
  let a : ℝ := 10 ^ (7 : ℕ)
  have ha : 2 ≤ a := by norm_num [a]
  have ha1 := one_lt_two.trans_le ha
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hl := log_pos (ha1.trans_le hx)
  have h16 : exp 16 ≤ a := by
    apply (le_log_iff_exp_le (zero_lt_one.trans ha1)).mp
    unfold a
    rw [log_pow, log_ten_eq]
    norm_num
    linarith [log_two_gt_d9, log_five_gt_d9]
  have hI : (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2)) ≤
      1.95 * (G3 x - G3 a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_G3 h16 hx) (by norm_num))
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx ?_
      ((intervalIntegrable_f ha1 hx).const_mul _) ?_
    · have h := (intervalIntegrable_sub_div ha1 hx).neg
      convert h using 1
      funext y
      simp [← neg_div]
    · intro t ht
      exact theta_bound heq hT ht.1 (ht.2.trans hX)
  have hend := mul_le_mul_of_nonneg_right (endpoint heq hT hx hX)
    (show 0 ≤ √x / log x by positivity)
  rw [div_mul_div_cancel₀ (sqrt_pos.mpr hx0).ne'] at hend
  rw [li_sub_pi_eq ha hx]
  refine (add_le_add (add_le_add (base hpi) hend) hI).trans ?_
  unfold G3 a
  exact le_of_eq (by field_simp; ring)

end ButheTransfer
