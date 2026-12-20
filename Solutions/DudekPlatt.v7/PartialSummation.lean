/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao, Teddy Tennant (AI-assisted)
-/
import Theta
import Primitive
import Remainder

/-!
# From the tail of the Chebyshev bound to the prime counting function

The Stieltjes identity and integrability lemmas are adapted from Terence Tao's
`FKS2.v2/Stieltjes.lean`. No FKS2 result is assumed. Split the integral at
`exp 2100`, bound the initial part trivially, and apply `errorIntegral` to the tail.
-/

namespace Ramanujan

open Real IEANTN intervalIntegral MeasureTheory

private lemma continuousOn_inv_log {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / (log t) ^ n) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : (1 : ℝ) < t := by linarith [ht.1]
  have hlog : 0 < log t := log_pos ht1
  have hne : (log t) ^ n ≠ 0 := pow_ne_zero _ hlog.ne'
  exact ((continuousAt_const.div ((continuousAt_log (by linarith)).pow n) hne)).continuousWithinAt

/-- `Li(x) = x/log x - 2/log 2 + ∫₂ˣ dt/log²t`, by parts. -/
private lemma Li_eq {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / log x - 2 / log 2 + ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 1) volume 2 x :=
    (continuousOn_inv_log hx 1).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume 2 x :=
    (continuousOn_inv_log hx 2).intervalIntegrable
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ => s / log s) (1 / (log t) ^ 1 - 1 / (log t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : 0 < log t := log_pos (by linarith [ht.1])
    have hL : HasDerivAt log (1 / t) t := by simpa using Real.hasDerivAt_log htpos.ne'
    have hne : log t ≠ 0 := hlog.ne'
    have htne : t ≠ 0 := htpos.ne'
    have h := (hasDerivAt_id t).div hL hne
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hsplit := intervalIntegral.integral_sub hint1 hint2
  unfold Li
  simp only [pow_one] at hFTC hsplit hint1 ⊢
  linarith [hFTC, hsplit]

private lemma contOn_inv_t_log_sq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    ContinuousOn (fun t : ℝ => (t * (log t) ^ 2)⁻¹) (Set.uIcc x₀ x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hx₀ ht.1
  have hlog : 0 < log t := log_pos ht1
  have hne : t * (log t) ^ 2 ≠ 0 := by positivity
  exact ((continuousAt_id.mul
    ((continuousAt_log (by linarith)).pow 2)).inv₀ hne).continuousWithinAt

private lemma intervalIntegrable_theta_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * (log t) ^ 2)) volume x₀ x := by
  simpa [div_eq_mul_inv] using
    Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq hx₀ hx)

private lemma intervalIntegrable_sub_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Chebyshev.theta t - t) / (t * (log t) ^ 2)) volume x₀ x := by
  have h := (Chebyshev.theta_mono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable (μ := volume) x₀ x)).mul_continuousOn (contOn_inv_t_log_sq hx₀ hx)
  simpa [div_eq_mul_inv] using h

/-- **The Stieltjes identity**: `π(x) − Li(x)` in terms of `θ`. -/
private lemma piMinusLi_eq {x : ℝ} (hx : 2 ≤ x) :
    primeCounting x - Li x
      = (Chebyshev.theta x - x) / log x + 2 / log 2
        + ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2) := by
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hli := Li_eq hx
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume 2 x :=
    (continuousOn_inv_log hx 2).intervalIntegrable
  have hcongr : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2))
      = (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (log t) ^ 2))
        - ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_theta_div one_lt_two hx) hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.1]
    have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    field_simp
  unfold primeCounting Li
  rw [hcongr, sub_div]
  unfold Li at hli
  linarith [hpi, hli]

private noncomputable def integrand (t : ℝ) := (Chebyshev.theta t - t) / (t * log t ^ 2)

private lemma start : 2 ≤ exp 2100 := by linarith [add_one_le_exp 2100]

private lemma initialCost :
    |2 / log 2 + ∫ t in (2 : ℝ)..exp 2100, integrand t| ≤ 10 * exp 2100 := by
  have hc : |2 / log 2| ≤ 4 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith [log_two_gt_d9]
  have hi : |∫ t in (2 : ℝ)..exp 2100, integrand t| ≤ ∫ _t in (2 : ℝ)..exp 2100, (10 : ℝ) := by
    refine (abs_integral_le_integral_abs start).trans
      (integral_mono_on start (intervalIntegrable_sub_div one_lt_two start).abs (by simp) ?_)
    intro t ht
    have ht0 := zero_lt_two.trans_le ht.1
    have hl : 0.5 ≤ log t := by linarith [log_two_gt_d9, log_le_log zero_lt_two ht.1]
    have hs : (0.5 : ℝ) ^ 2 ≤ log t ^ 2 := by gcongr
    have hm := mul_le_mul_of_nonneg_left hs ht0.le
    have hu := (Chebyshev.theta_le_log4_mul_x ht0.le).trans
      (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num)) ht0.le)
    unfold integrand
    rw [abs_div, abs_of_pos (show 0 < t * log t ^ 2 by positivity),
      div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [Chebyshev.theta_nonneg t]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  exact (abs_add_le _ _).trans (by linarith)

private lemma tailCost (h : PsiTail) {x : ℝ} (hx : exp 2100 ≤ x) :
    |∫ t in exp 2100..x, integrand t| ≤
      9.32 * x * exp (-0.84768363 * √(log x)) / √(log x) := by
  have hi := intervalIntegrable_sub_div (one_lt_two.trans_le start) hx
  refine (abs_integral_le_integral_abs hx).trans
    ((integral_mono_on hx hi.abs ?_ ?_).trans (errorIntegral hx))
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    intro t ht
    have ht0 := (exp_pos _).trans_le ht.1
    have hl := log_pos ((one_lt_two.trans_le start).trans_le ht.1)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro t ht
    have ht0 := (exp_pos _).trans_le ht.1
    have hl := log_pos ((one_lt_two.trans_le start).trans_le ht.1)
    rw [abs_div, abs_of_pos (show 0 < t * log t ^ 2 by positivity)]
    refine (div_le_div_of_nonneg_right (thetaTail h ht.1) (by positivity)).trans_eq ?_
    field_simp
    rw [show (√(log t)) ^ 4 = log t ^ 2 by rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt hl.le]]

/-- In units of `x √(log x) exp(-c √(log x))`, the integrated error beyond
`exp 2100` costs at most `9.32 / 3156.89`. Keep the initial cost separate. -/
theorem piTail (h : PsiTail) {x : ℝ} (hx : exp 3156.89 ≤ x) :
    |primeCounting x - Li x| ≤
      9.22319 * x * √(log x) * exp (-0.84768363 * √(log x)) + 10 * (x / log x ^ 8) := by
  have hx' : exp 2100 ≤ x := (exp_le_exp.mpr (by norm_num)).trans hx
  have hx0 := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hx0).mpr hx
  have hl0 : 0 < log x := by linarith
  have hd := thetaTail h hx'
  have hs : |(Chebyshev.theta x - x) / log x| ≤
      9.22023 * x * √(log x) * exp (-0.84768363 * √(log x)) := by
    rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    refine hd.trans_eq ?_
    rw [pow_succ, sq_sqrt hl0.le]; ring
  have ht := tailCost h hx'
  have hu : 9.32 * x * exp (-0.84768363 * √(log x)) / √(log x) ≤
      0.00296 * x * √(log x) * exp (-0.84768363 * √(log x)) := by
    rw [div_le_iff₀ (by positivity), mul_right_comm _ (exp _), mul_assoc _ (√_) (√_),
      mul_self_sqrt hl0.le]
    gcongr ?_ * exp _
    nlinarith [mul_le_mul_of_nonneg_left hl hx0.le]
  rw [piMinusLi_eq (start.trans hx'), ← integral_add_adjacent_intervals
    (intervalIntegrable_sub_div one_lt_two start)
    (intervalIntegrable_sub_div (one_lt_two.trans_le start) hx'), add_assoc, ← add_assoc (2 / _)]
  refine (abs_add_le _ _).trans ((add_le_add hs (abs_add_le _ _)).trans ?_)
  change _ + (|2 / log 2 + ∫ t in (2 : ℝ)..exp 2100, integrand t| +
    |∫ t in exp 2100..x, integrand t|) ≤ _
  linarith only [initialCost, ht, hu, absorb hx]

end Ramanujan
