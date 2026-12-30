/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import JLi
import Mathlib.NumberTheory.Chebyshev

/-!
Partial summation for `li - π`, adapted from Joshua Pinckard's proof of Büthe (6.17)
in `Solutions/ButheNumericsPi.v1/Stieltjes.lean`. We keep the factor `t` in both
kernels so their difference is immediate, and use `JLi` for the principal value.
-/

namespace JClass

open Real IEANTN MeasureTheory

private lemma id_kernel_integrable {a x : ℝ} (ha : 2 ≤ a) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ t / (t * log t ^ 2)) volume a x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht1 : 1 < t := one_lt_two.trans_le ((le_min ha hx).trans ht.1)
  have ht0 := zero_lt_one.trans ht1
  have hl := log_pos ht1
  exact (continuousAt_id.div (continuousAt_id.mul ((continuousAt_log ht0.ne').pow 2))
    (mul_ne_zero ht0.ne' (pow_ne_zero 2 hl.ne'))).continuousWithinAt

private lemma theta_kernel_integrable {a x : ℝ} (ha : 2 ≤ a) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * log t ^ 2)) volume a x := by
  apply intervalIntegrable_iff.mpr
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq (max a x)).mono_set
    fun _ ht ↦ ⟨(le_min ha hx).trans ht.1.le, ht.2⟩

lemma kernel_integrable {a x : ℝ} (ha : 2 ≤ a) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (t - Chebyshev.theta t) / (t * log t ^ 2)) volume a x := by
  simp only [sub_div]
  exact (id_kernel_integrable ha hx).sub (theta_kernel_integrable ha hx)

/-- Partial summation relative to any base point `a ≥ 2`. -/
theorem partial_sum {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    IEANTN.li x - IEANTN.primeCounting x =
      (IEANTN.li a - IEANTN.primeCounting a - (a - Chebyshev.theta a) / log a) +
      (x - Chebyshev.theta x) / log x +
      ∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2) := by
  have hx := ha.trans hax
  have ha1 := one_lt_two.trans_le ha
  have hx1 := one_lt_two.trans_le hx
  have hd : ∀ t ∈ Set.uIcc a x, HasDerivAt (fun s ↦ s / log s)
      (1 / log t - t / (t * log t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hax] at ht
    have ht0 := zero_lt_one.trans (ha1.trans_le ht.1)
    have hl := log_pos (ha1.trans_le ht.1)
    refine ((hasDerivAt_id' t).div (hasDerivAt_log ht0.ne') hl.ne').congr_deriv ?_
    field_simp
  have hi := intervalIntegrable_inv_log ha1 hx1
  have hj := id_kernel_integrable ha hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at hFTC
  rw [li_eq_li_two_add_Li hx, li_eq_li_two_add_Li ha]
  unfold Li primeCounting
  rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
    Chebyshev.primeCounting_eq_theta_div_log_add_integral ha]
  simp only [sub_div]
  rw [intervalIntegral.integral_sub hj (theta_kernel_integrable ha hx)]
  linarith only [hFTC, intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_inv_log one_lt_two hx1) (intervalIntegrable_inv_log one_lt_two ha1),
    intervalIntegral.integral_interval_sub_left
      (theta_kernel_integrable le_rfl hx) (theta_kernel_integrable le_rfl ha)]

end JClass
