/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYAnchor
import JYPartial
import JYFactor

/-! Partial summation from θ to π. The integral uses at most 0.0009 of the
coefficient, including the constant of integration at exp 40. -/
namespace JY

open Real IEANTN MeasureTheory Set

private lemma endpoint (h : JohnstonYang.v2.theorem_1_4_theta) {x : ℝ} (hx : exp 40 ≤ x) :
    |(x - Chebyshev.theta x) / log x| ≤ 0.027 * scale x := by
  have hx' : 59 ≤ x := by linarith [anchor_large]
  have hl := log_pos (show 1 < x by linarith)
  have he : |Chebyshev.theta x - x| / x ≤ 0.027 * log x ^ (1.801 : ℝ) * weight (log x) :=
    h x hx'
  rw [abs_div, abs_sub_comm, abs_of_pos hl, div_le_iff₀ hl, scale]
  rw [show (1.801 : ℝ) = 0.801 + 1 by norm_num, rpow_add_one hl.ne'] at he
  exact ((div_le_iff₀ (show 0 < x by linarith)).mp he).trans_eq (by ring)

private lemma kernel_bound (h : JohnstonYang.v2.theorem_1_4_theta) {x : ℝ} (hx : exp 40 ≤ x) :
    |(x - Chebyshev.theta x) / (x * log x ^ 2)| ≤ 0.0009 * deriv scale x := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have hL : 40 ≤ log x := (le_log_iff_exp_le hx').mpr hx
  have hl : 0 < log x := by linarith
  have hs : 0 ≤ scale x := by unfold scale weight; positivity
  obtain ⟨d, hd, hlow⟩ := scale_deriv hx
  rw [hd.deriv, show (x - Chebyshev.theta x) / (x * log x ^ 2) =
    (x - Chebyshev.theta x) / log x / x / log x by ring, abs_div, abs_div,
    abs_of_pos hl, abs_of_pos hx']
  calc
    _ ≤ 0.027 * scale x / x / 40 := by gcongr; exact endpoint h hx
    _ ≤ _ := by rw [mul_div_assoc]; linarith [div_nonneg hs hx'.le]

lemma large_pi (hr : PlattTrudgian.v1.rh_up_to_exact) (ht : Buthe2016.v1.theorem_2_theta)
    (hp : Buthe2016.v1.theorem_2_li_minus_pi) (h : JohnstonYang.v2.theorem_1_4_theta)
    {x : ℝ} (hx : exp 40 ≤ x) : |primeCounting x - li x| ≤ 0.028 * scale x := by
  have ha : 2 ≤ exp 40 := by linarith [anchor_large]
  have hi := (kernel_integrable ha (ha.trans hx)).abs
  have hI : |∫ t in exp 40..x, (t - Chebyshev.theta t) / (t * log t ^ 2)| ≤
      0.0009 * scale x - 0.0009 * scale (exp 40) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun t => 0.0009 * scale t) (g' := fun t => 0.0009 * deriv scale t)
      hx ?_ ?_ ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hi) ?_
    · intro t ht'
      obtain ⟨_, hd, _⟩ := scale_deriv ht'.1
      exact (hd.const_mul _).continuousAt.continuousWithinAt
    · intro t ht'
      obtain ⟨_, hd, _⟩ := scale_deriv ht'.1.le
      rw [hd.deriv]
      exact (hd.const_mul _).hasDerivWithinAt
    · exact fun t ht' => kernel_bound h ht'.1.le
  rw [abs_sub_comm, partial_sum ha hx]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) hI)
  have hs : 0 ≤ scale x := by
    have := ha.trans hx
    have := log_pos (show 1 < x by linarith)
    unfold scale weight; positivity
  linarith only [anchor hr ht hp, endpoint h hx, hs]

end JY
