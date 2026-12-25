/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Summation
import Anchor
import IEANTN.Nodes.ButheNumericsPi.v1.Conclusions

/-!
# Recovering the initial integral from the prime-counting bound

Abel summation cancels the jumps in `(li x - π(x)) log x - (x - θ(x))`.
Its increment is the integral of `(li t - π(t)) / t`, so the small-range bound on
`li - π` can be used again without bounding `t - θ(t)` pointwise.

The derivative proof adapts Taksh Kothari's `FKS2PiFloor.v1/IntegralBounds.lean`.
We use Joshua Pinckard's principal-value identity from
`ButheTheorem2Pi.v1/LogIntegralCert.lean`.
-/

namespace ButheTransfer

open Real IEANTN MeasureTheory Set

private lemma hasDerivAt_li {x : ℝ} (hx : 2 < x) : HasDerivAt li (1 / log x) x := by
  have hc : ∀ y ∈ Ioi (1 : ℝ), ContinuousAt (fun t : ℝ ↦ 1 / log t) y := by
    intro y hy
    exact continuousAt_const.div
      (continuousAt_log (ne_of_gt (zero_lt_one.trans hy))) (log_pos hy).ne'
  have hi : IntervalIntegrable (fun t : ℝ ↦ 1 / log t) volume 2 x := by
    simpa only [pow_one] using (continuousOn_inv_log hx.le 1).intervalIntegrable
  have hLi : HasDerivAt Li (1 / log x) x :=
    intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc x (one_lt_two.trans hx))
      (hc x (one_lt_two.trans hx))
  refine (hLi.const_add (∫ t in Ioc 0 2, g t)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  exact li_eq_li2_add_Li ht.le

private lemma integrable_li_div {a x : ℝ} (ha : 2 < a) (hx : a ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ li t / t) volume a x := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hx]
  intro t ht
  have ht2 := ha.trans_le ht.1
  exact ((hasDerivAt_li ht2).continuousAt.div continuousAt_id
    (zero_lt_two.trans ht2).ne').continuousWithinAt

private lemma integral_li_div {a x : ℝ} (ha : 2 < a) (hx : a ≤ x) :
    (∫ t in a..x, li t / t) = (li x * log x - x) - (li a * log a - a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ li t * log t - t)
    ?_ (integrable_li_div ha hx)
  rw [uIcc_of_le hx]
  intro t ht
  have ht2 := ha.trans_le ht.1
  have ht0 := zero_lt_two.trans ht2
  have hlog := log_pos (one_lt_two.trans ht2)
  refine (((hasDerivAt_li ht2).mul (hasDerivAt_log ht0.ne')).sub
    (hasDerivAt_id t)).congr_deriv ?_
  rw [div_mul_cancel₀ _ hlog.ne', add_sub_cancel_left, div_eq_mul_inv]

private lemma integrable_pi_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ primeCounting t / t) volume a b := by
  have hmono : Monotone primeCounting := by
    intro x y hxy
    exact Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hxy))
  have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun _ ht ↦ (ha.trans_le ht.1).ne'
  simpa only [div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hinv

private lemma initial_error (hpi : ButheNumericsPi.v1.li_minus_pi_below_1e7) :
    (li 1422 - primeCounting 1422) * log 1422 - (1422 - Chebyshev.theta 1422) ≤
      0.86 * √1422 := by
  have hl := log_anchor_lower
  have h0 : 0 < log 1422 := by linarith
  have h := hpi 1422 (by norm_num) (by norm_num)
  simp only [margin, pow_zero, one_mul] at h
  have he := mul_le_mul_of_nonneg_right h h0.le
  rw [mul_right_comm, div_mul_cancel₀ _ h0.ne'] at he
  have hu : 1.95 + 3.9 / log 1422 + 19.5 / log 1422 ^ 2 ≤ 2.86 := by
    calc
      _ ≤ 1.95 + 3.9 / (7.25 : ℝ) + 19.5 / 7.25 ^ 2 := by gcongr
      _ ≤ _ := by norm_num
  linarith only [he, anchor, mul_le_mul_of_nonneg_left hu (sqrt_nonneg 1422)]

/-- Transfer the small-range `li - π` bound to the correction term at `x`. -/
theorem inverse (hpi : ButheNumericsPi.v1.li_minus_pi_below_1e7) {x : ℝ}
    (hx : 1422 ≤ x) (hX : x ≤ 10 ^ (7 : ℕ)) :
    (li x - primeCounting x) * log x - (x - Chebyshev.theta x) ≤
      0.86 * √1422 + ∫ t in (1422 : ℝ)..x,
        (√t / log t * (1.95 + 3.9 / log t + 19.5 / log t ^ 2)) / t := by
  have ha : (2 : ℝ) < 1422 := by norm_num
  have hbase := initial_error hpi
  have hli := integrable_li_div ha hx
  have hp := integrable_pi_div (zero_lt_two.trans ha) hx
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (integrable_pi_div zero_lt_two ha.le) hp
  calc
    _ = (li 1422 - primeCounting 1422) * log 1422 - (1422 - Chebyshev.theta 1422) +
        ∫ t in (1422 : ℝ)..x, li t / t - primeCounting t / t := by
      rw [intervalIntegral.integral_sub hli hp, integral_li_div ha hx,
        Chebyshev.theta_eq_primeCounting_mul_log_sub_integral (ha.le.trans hx),
        Chebyshev.theta_eq_primeCounting_mul_log_sub_integral ha.le]
      unfold primeCounting at hsplit ⊢
      rw [← hsplit]
      ring
    _ ≤ _ := by
      refine add_le_add hbase (intervalIntegral.integral_mono_on hx (hli.sub hp) ?_ ?_)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hx]
        intro t ht
        have ht0 := zero_lt_two.trans (ha.trans_le ht.1)
        have hlogt := log_pos (one_lt_two.trans (ha.trans_le ht.1))
        fun_prop (disch := positivity)
      · intro t ht
        rw [← sub_div]
        apply div_le_div_of_nonneg_right _ (zero_lt_two.le.trans (ha.le.trans ht.1))
        simpa only [margin, pow_zero, one_mul] using hpi t (ha.le.trans ht.1) (ht.2.trans hX)

end ButheTransfer
