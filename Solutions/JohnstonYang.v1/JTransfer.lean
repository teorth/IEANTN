/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JMiddle
import JPartial
import JFactor

/-! Partial summation from θ to π. The integral uses at most 0.19 of the
coefficient, including the constant of integration at exp 54. -/
namespace JClass

open Real IEANTN MeasureTheory Set

private lemma endpoint (h : JohnstonYang.v1.corollary_1_2) {x : ℝ} (hx : exp 54 ≤ x) :
    |(x - Chebyshev.theta x) / log x| ≤ 9.4 * scale x := by
  have hx' : 2 ≤ x := by linarith [add_one_le_exp 54]
  have hl := log_pos (show 1 < x by linarith)
  have he : |Chebyshev.theta x - x| / x ≤ 9.4 * log x ^ (1.515 : ℝ) * exp (-0.8274 * sqrt (log x)) :=
    by
      have h₀ := h (log 2) 9.39 1.515 0.8274 23.17 (by exact List.mem_cons_self) x
        (by rwa [exp_log (by norm_num : (0 : ℝ) < 2)])
      rw [admissibleBound, div_one, ← sqrt_eq_rpow, show (9.39:ℝ) + 0.01 = 9.4 by norm_num] at h₀
      exact h₀
  rw [abs_div, abs_sub_comm, abs_of_pos hl, div_le_iff₀ hl, scale]
  rw [show (1.515 : ℝ) = 0.515 + 1 by norm_num, rpow_add_one hl.ne'] at he
  exact ((div_le_iff₀ (show 0 < x by linarith)).mp he).trans_eq (by ring)

private lemma kernel_bound (h : JohnstonYang.v1.corollary_1_2) {x : ℝ} (hx : exp 54 ≤ x) :
    |(x - Chebyshev.theta x) / (x * log x ^ 2)| ≤ 0.19 * deriv scale x := by
  have hx' := lt_of_lt_of_le (exp_pos _) hx
  have hL : 54 ≤ log x := (le_log_iff_exp_le hx').mpr hx
  have hl : 0 < log x := by linarith
  have hs : 0 ≤ scale x := by unfold scale; positivity
  obtain ⟨d, hd, hlow⟩ := scale_deriv hx
  rw [hd.deriv, show (x - Chebyshev.theta x) / (x * log x ^ 2) =
    (x - Chebyshev.theta x) / log x / x / log x by ring, abs_div, abs_div,
    abs_of_pos hl, abs_of_pos hx']
  calc
    _ ≤ 9.4 * scale x / x / 54 := by gcongr; exact endpoint h hx
    _ ≤ _ := by rw [mul_div_assoc]; linarith [div_nonneg hs hx'.le]

lemma large_pi (hr : PlattTrudgian.v1.rh_up_to_exact) (ht : Buthe2016.v1.theorem_2_theta)
    (hp : Buthe2016.v1.theorem_2_li_minus_pi) (h : JohnstonYang.v1.corollary_1_2)
    {x : ℝ} (hx : exp 54 ≤ x) : |primeCounting x - li x| ≤ 9.59 * scale x := by
  have ha : 2 ≤ exp 54 := by linarith [add_one_le_exp 54]
  have hi := (kernel_integrable ha (ha.trans hx)).abs
  have hI : |∫ t in exp 54..x, (t - Chebyshev.theta t) / (t * log t ^ 2)| ≤
      0.19 * scale x - 0.19 * scale (exp 54) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
      (g := fun t => 0.19 * scale t) (g' := fun t => 0.19 * deriv scale t)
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
    unfold scale; positivity
  have h₀ := anchor hr hp ht
  have ha' : 0 ≤ scale (exp 54) := by unfold scale; rw [log_exp]; positivity
  rw [log_exp]
  unfold scale at ha' ⊢ hs
  rw [log_exp] at ha' ⊢
  have he := endpoint h hx
  unfold scale at he
  linarith only [h₀, he, hs, ha']

end JClass
