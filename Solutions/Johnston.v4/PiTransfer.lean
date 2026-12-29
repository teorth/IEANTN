/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, Teddy Tennant
-/
import Stieltjes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Partial summation from θ to π

Adapt Terence Tao's `piMinusLi_sub` from `FKS2.v2/Stieltjes.lean`, using
Joshua Pinckard's logarithmic integral identities from `ButheNumericsRiemannPi.v1`
to work with `li`. As in `Johnston.v3/Summation.lean`, keep both endpoints
when integrating the derivative of the square root.
-/

open IEANTN Real MeasureTheory ButheNumericsRiemannPi.v1.Dev

namespace Johnston.v4

private lemma integrable_theta_error {b x : ℝ} (hb : 1 < b) (hx : b ≤ x) :
    IntervalIntegrable (fun t ↦ (Chebyshev.theta t - t) / (t * log t ^ 2)) volume b x := by
  have h := (Chebyshev.theta_mono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable (μ := volume) b x)).mul_continuousOn (contOn_inv_t_log_sq hb hx)
  simpa [div_eq_mul_inv] using h

private lemma piMinusLi_eq {x : ℝ} (hx : 2 ≤ x) :
    primeCounting x - Li x = (Chebyshev.theta x - x) / log x + 2 / log 2 +
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
  have hint : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) volume 2 x := by
    simpa [div_eq_mul_inv] using
      Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq one_lt_two hx)
  have hcongr : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * log t ^ 2)) =
      (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * log t ^ 2)) -
      ∫ t in (2 : ℝ)..x, 1 / log t ^ 2 := by
    rw [← intervalIntegral.integral_sub hint (continuousOn_inv_log_pow hx 2).intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.1]
    have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    field_simp
  unfold primeCounting
  rw [hcongr, sub_div, Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, Li_eq_parts hx]
  ring

private lemma piMinusLi_sub {b x : ℝ} (hb : 2 ≤ b) (hx : b ≤ x) :
    primeCounting x - li x = (primeCounting b - li b - (Chebyshev.theta b - b) / log b) +
      (Chebyshev.theta x - x) / log x +
      ∫ t in b..x, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
  have hx2 := hb.trans hx
  have hsplit := intervalIntegral.integral_interval_sub_left
    (integrable_theta_error one_lt_two hx2) (integrable_theta_error one_lt_two hb)
  rw [li_eq_li_two_add_Li hx2, li_eq_li_two_add_Li hb]
  linarith only [piMinusLi_eq hx2, piMinusLi_eq hb, hsplit]

private lemma integral_bound {b x : ℝ} (hb : 1 < b) (hx : b ≤ x)
    (h : ∀ t ∈ Set.Icc b x,
      |Chebyshev.theta t - t| ≤ √t * (log t ^ 2 / (8 * π) - 0.17 * log t)) :
    |∫ t in b..x, (Chebyshev.theta t - t) / (t * log t ^ 2)| ≤ 0.08 * (√x - √b) := by
  let g : ℝ → ℝ := fun t ↦ 0.08 * (1 / (2 * √t))
  have hg : IntervalIntegrable g volume b x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := zero_lt_one.trans (hb.trans_le ht.1)
    unfold g
    fun_prop (disch := positivity)
  have hc : ∫ t in b..x, g t = 0.08 * √x - 0.08 * √b := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ 0.08 * √t) ?_ hg
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : 0 < t := zero_lt_one.trans (hb.trans_le ht.1)
    exact (hasDerivAt_sqrt ht0.ne').const_mul 0.08
  rw [mul_sub, ← hc]
  refine (intervalIntegral.abs_integral_le_integral_abs hx).trans
    (intervalIntegral.integral_mono_on hx (integrable_theta_error hb hx).abs hg ?_)
  intro t ht
  have ht0 : 0 < t := zero_lt_one.trans (hb.trans_le ht.1)
  have hl : 0 < log t := log_pos (hb.trans_le ht.1)
  have hs : 0 < √t := sqrt_pos.mpr ht0
  have hm : |Chebyshev.theta t - t| ≤ √t * (0.04 * log t ^ 2) := by
    refine (h t ht).trans (mul_le_mul_of_nonneg_left ?_ hs.le)
    refine (sub_le_self _ (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity : 0 < 8 * π)]
    norm_num
    linarith only [sq_nonneg (log t), mul_le_mul_of_nonneg_left pi_gt_d2.le (sq_nonneg (log t))]
  rw [abs_div, abs_of_pos (by positivity : 0 < t * log t ^ 2)]
  refine (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ t * log t ^ 2)).trans_eq ?_
  unfold g
  field_simp
  rw [sq_sqrt ht0.le]
  ring

lemma pi_transfer {x : ℝ} (hx : 10 ^ (19 : ℕ) ≤ x)
    (hb : |primeCounting (10 ^ (19 : ℕ)) - li (10 ^ (19 : ℕ))| ≤ 0.08 * √(10 ^ (19 : ℕ)))
    (ht : |Chebyshev.theta (10 ^ (19 : ℕ)) - 10 ^ (19 : ℕ)| ≤ 2 * √(10 ^ (19 : ℕ)))
    (h : ∀ t ∈ Set.Icc (10 ^ (19 : ℕ) : ℝ) x,
      |Chebyshev.theta t - t| ≤ √t * (log t ^ 2 / (8 * π) - 0.17 * log t)) :
    |primeCounting x - li x| < √x * log x / (8 * π) := by
  set b := (10 : ℝ) ^ (19 : ℕ) with heq
  clear_value b
  have hb2 : 2 ≤ b := by rw [heq]; norm_num
  have hl : 25 ≤ log b := by
    have hlog := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 40)
      (show (2 : ℝ) ^ 40 ≤ b by rw [heq]; norm_num)
    rw [log_pow] at hlog
    push_cast at hlog
    linarith only [hlog, log_two_gt_d9]
  have hlb : 0 < log b := by linarith
  have hlx := log_pos ((one_lt_two.trans_le hb2).trans_le hx)
  have hc : |primeCounting b - li b - (Chebyshev.theta b - b) / log b| ≤ 0.16 * √b := by
    have hp : |(Chebyshev.theta b - b) / log b| ≤ 0.08 * √b := by
      rw [abs_div, abs_of_pos hlb, div_le_iff₀ hlb]
      norm_num
      linarith only [ht, mul_le_mul_of_nonneg_left hl (sqrt_nonneg b)]
    rw [sub_eq_add_neg (primeCounting b - li b)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith only [hb, hp]
  have he : |(Chebyshev.theta x - x) / log x| ≤ √x * log x / (8 * π) - 0.17 * √x := by
    rw [abs_div, abs_of_pos hlx, div_le_iff₀ hlx]
    exact (h x ⟨hx, le_rfl⟩).trans_eq (by ring)
  rw [piMinusLi_sub hb2 hx]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hc he)) (integral_bound (one_lt_two.trans_le hb2) hx h))) ?_
  norm_num
  linarith only [sqrt_le_sqrt hx, sqrt_pos.mpr (show 0 < x by linarith)]

end Johnston.v4
