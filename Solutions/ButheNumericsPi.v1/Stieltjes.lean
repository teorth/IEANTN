/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
import LogIntegral

/-!
# Exact Stieltjes identity (6.17) and convex trapezoid bound for `∫ dt / (√t log² t)`

Establishes:
1. `buthe_eq_6_17`: for `2 ≤ a ≤ x`,
   `li x - primeCounting x = (li a - primeCounting a - (a - θ(a)) / log a) + (x - θ(x)) / log x + ∫ t in a..x, (t - θ(t)) / (t * log t ^ 2)`.
2. `integral_inv_sqrt_log_sq_le_trapezoid`: for `1 < a ≤ b`,
   `∫ t in a..b, 1 / (√t * log t ^ 2) ≤ (log b - log a) / 2 * (√a / log a ^ 2 + √b / log b ^ 2)`.
3. `psi_sub_theta_le_sum`: for `1 ≤ t ≤ 10^7`,
   `Chebyshev.psi t - Chebyshev.theta t ≤ ∑ k ∈ Finset.Icc 2 23, Chebyshev.theta (t ^ ((k : ℝ)⁻¹))`.
-/

namespace ButheNumericsPiSol

open Real MeasureTheory Set

lemma intervalIntegrable_logSqInv {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / Real.log t ^ 2) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.mem_uIcc] at ht
  have ht1 : 1 < t := by rcases ht with h | h <;> linarith [h.1, h.2]
  have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hcont_l : ContinuousAt Real.log t := Real.continuousAt_log (by linarith)
  exact (continuousAt_const.div (hcont_l.pow 2) (pow_ne_zero 2 hl)).continuousWithinAt

lemma intervalIntegrable_thetaKernel {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b := by
  apply intervalIntegrable_iff.mpr
  apply (Chebyshev.integrableOn_theta_div_id_mul_log_sq (max a b)).mono_set
  intro t ht
  exact ⟨le_trans (le_min ha hb) ht.1.le, ht.2⟩

lemma intervalIntegrable_subThetaKernel {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (t - Chebyshev.theta t) / (t * Real.log t ^ 2)) volume a b := by
  have hi := (intervalIntegrable_logSqInv (by linarith : 1 < a) (by linarith : 1 < b)).sub
    (intervalIntegrable_thetaKernel ha hb)
  refine hi.congr fun t ht ↦ ?_
  have ht0 : t ≠ 0 := by
    have := lt_of_le_of_lt (le_min ha hb) ht.1
    linarith
  field_simp [ht0]

/-- Integration by parts for `Li`: `∫ a..b, dt / log t = b / log b - a / log a + ∫ a..b, dt / log² t`. -/
lemma Li_sub_eq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, 1 / Real.log t =
      b / Real.log b - a / Real.log a + ∫ t in a..b, 1 / Real.log t ^ 2 := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ u / Real.log u) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht1 : 1 < t := by rcases ht with h | h <;> linarith [h.1, h.2]
    have ht0 : 0 < t := by linarith
    have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := (hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') hl
    exact hd.congr_deriv (by simp only [id_eq]; field_simp [ht0.ne', hl])
  have hi1 := intervalIntegrable_inv_log ha hb
  have hi2 := intervalIntegrable_logSqInv ha hb
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2] at hFTC
  linarith

/-- Büthe (2018) equation (6.17): exact Stieltjes identity relating `li x - π(x)` to `x - θ(x)`. -/
theorem buthe_eq_6_17 {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    IEANTN.li x - IEANTN.primeCounting x =
      (IEANTN.li a - IEANTN.primeCounting a - (a - Chebyshev.theta a) / Real.log a) +
      (x - Chebyshev.theta x) / Real.log x +
      ∫ t in a..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) := by
  have hx : 2 ≤ x := le_trans ha hax
  have ha1 : 1 < a := by linarith
  have hx1 : 1 < x := by linarith
  -- Difference of li: li x - li a = ∫ a..x, dt / log t.
  have hli_diff : IEANTN.li x - IEANTN.li a = ∫ t in a..x, 1 / Real.log t := by
    rw [li_eq_li_two_add_Li hx, li_eq_li_two_add_Li ha]
    unfold IEANTN.Li
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) ha1)
      (intervalIntegrable_inv_log ha1 hx1)
    linarith
  -- Difference of π from Mathlib's Chebyshev.primeCounting_eq_theta_div_log_add_integral.
  have hpi_x : IEANTN.primeCounting x =
      Chebyshev.theta x / Real.log x + ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) :=
    Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hpi_a : IEANTN.primeCounting a =
      Chebyshev.theta a / Real.log a + ∫ t in (2 : ℝ)..a, Chebyshev.theta t / (t * Real.log t ^ 2) :=
    Chebyshev.primeCounting_eq_theta_div_log_add_integral ha
  have hpi_diff : IEANTN.primeCounting x - IEANTN.primeCounting a =
      Chebyshev.theta x / Real.log x - Chebyshev.theta a / Real.log a +
      ∫ t in a..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_thetaKernel le_rfl ha)
      (intervalIntegrable_thetaKernel ha hx)
    linarith
  -- Combine integrals on a..x.
  have hint_sub : (∫ t in a..x, 1 / Real.log t ^ 2) -
      (∫ t in a..x, Chebyshev.theta t / (t * Real.log t ^ 2)) =
      ∫ t in a..x, (t - Chebyshev.theta t) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_logSqInv ha1 hx1)
      (intervalIntegrable_thetaKernel ha hx)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hax] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    field_simp [ht0]
  have hLi := Li_sub_eq ha1 hx1
  rw [sub_div a, sub_div x]
  linarith

/-! ### Convex trapezoid upper bound for `∫_a^b dt / (√t log² t)` -/

/-- `u ↦ exp (u / 2) / u ^ 2` is convex on `(0, ∞)` since its second derivative is
`exp(u/2) * ((1/2 - 2/u)^2 + 2/u^2) / u^2 > 0`. -/
lemma convexOn_exp_half_div_sq :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ Real.exp (u / 2) / u ^ 2) := by
  have hf1 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun v : ℝ ↦ Real.exp (v / 2) / v ^ 2)
      (Real.exp (u / 2) * (u - 4) / (2 * u ^ 3)) u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (v / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ v / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const (2 : ℝ)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (u / 2)).comp u hlin
    have hd := hexp.div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')
    exact hd.congr_deriv (by field_simp [hu0.ne']; ring)
  have hf2 : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun v : ℝ ↦ Real.exp (v / 2) * (v - 4) / (2 * v ^ 3))
      (Real.exp (u / 2) * ((u - 4) ^ 2 + 8) / (4 * u ^ 4)) u := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (v / 2)) (Real.exp (u / 2) * (1 / 2)) u := by
      have hlin : HasDerivAt (fun v : ℝ ↦ v / 2) (1 / 2) u := by
        simpa using (hasDerivAt_id u).div_const (2 : ℝ)
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (u / 2)).comp u hlin
    have hnum := hexp.mul ((hasDerivAt_id u).sub_const 4)
    have hden := (hasDerivAt_pow 3 u).const_mul (2 : ℝ)
    have hden_ne : 2 * u ^ 3 ≠ 0 := by positivity
    have hd := hnum.div hden hden_ne
    exact hd.congr_deriv (by simp only [Pi.mul_apply, id_eq]; field_simp [hu0.ne']; ring)
  refine convexOn_of_deriv2_nonneg (convex_Ioi 0) ?_ ?_ ?_ ?_
  · exact fun u hu ↦ (hf1 u hu).continuousAt.continuousWithinAt
  · exact fun u hu ↦ (hf1 u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hum : u ∈ Ioi (0 : ℝ) := interior_subset hu
    have heq : deriv (fun v : ℝ ↦ Real.exp (v / 2) / v ^ 2) =ᶠ[nhds u]
        fun v : ℝ ↦ Real.exp (v / 2) * (v - 4) / (2 * v ^ 3) := by
      filter_upwards [isOpen_Ioi.mem_nhds hum] with v hv
      exact (hf1 v hv).deriv
    exact ((hf2 u hum).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro u hu
    have hum : u ∈ Ioi (0 : ℝ) := interior_subset hu
    have heq : deriv (fun v : ℝ ↦ Real.exp (v / 2) / v ^ 2) =ᶠ[nhds u]
        fun v : ℝ ↦ Real.exp (v / 2) * (v - 4) / (2 * v ^ 3) := by
      filter_upwards [isOpen_Ioi.mem_nhds hum] with v hv
      exact (hf1 v hv).deriv
    have h2 := (hf2 u hum).congr_of_eventuallyEq heq
    change 0 ≤ deriv (deriv (fun v : ℝ ↦ Real.exp (v / 2) / v ^ 2)) u
    rw [h2.deriv]
    have hu0 : 0 < u := mem_Ioi.mp hum
    positivity

lemma intervalIntegrable_inv_sqrt_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.sqrt t * Real.log t ^ 2)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.mem_uIcc] at ht
  have ht1 : 1 < t := by rcases ht with h | h <;> linarith [h.1, h.2]
  have ht0 : 0 < t := by linarith
  have hl : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  exact (continuousAt_const.div
    ((Real.continuous_sqrt.continuousAt).mul ((Real.continuousAt_log ht0.ne').pow 2))
    (mul_ne_zero hs (pow_ne_zero 2 hl))).continuousWithinAt

/-- Change of variables `t = exp u` plus convex trapezoid rule gives an exact upper bound for
`∫_a^b dt / (√t log² t)`. -/
theorem integral_inv_sqrt_log_sq_le_trapezoid {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / (Real.sqrt t * Real.log t ^ 2) ≤
      (Real.log b - Real.log a) / 2 *
        (Real.sqrt a / Real.log a ^ 2 + Real.sqrt b / Real.log b ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hlogb : 0 < Real.log b := Real.log_pos (lt_of_lt_of_le ha hab)
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  -- Substitute t = exp u on [log a, log b].
  have hsubst : ∫ u in Real.log a..Real.log b, Real.exp (u / 2) / u ^ 2 =
      ∫ t in a..b, 1 / (Real.sqrt t * Real.log t ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := Real.log a) (b := Real.log b)
      (f := Real.exp) (f' := Real.exp)
      (g := fun t : ℝ ↦ 1 / (Real.sqrt t * Real.log t ^ 2))
      (fun u _ ↦ Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn
      (by
        intro t ht
        rcases ht with ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hlog_le] at hu
        have ht1 : 1 < Real.exp u := by
          calc (1 : ℝ) < a := ha
            _ = Real.exp (Real.log a) := (Real.exp_log ha0).symm
            _ ≤ Real.exp u := Real.exp_le_exp.mpr hu.1
        have ht0 : 0 < Real.exp u := by linarith
        exact (continuousAt_const.div
          ((Real.continuous_sqrt.continuousAt).mul ((Real.continuousAt_log ht0.ne').pow 2))
          (mul_ne_zero (Real.sqrt_pos.mpr ht0).ne' (pow_ne_zero 2 (Real.log_pos ht1).ne'))).continuousWithinAt)
    rw [Real.exp_log ha0, Real.exp_log hb0] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hlog_le] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hloga hu.1
    dsimp only [Function.comp_def]
    rw [Real.log_exp]
    have hsqrt_exp : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [← Real.sqrt_sq (Real.exp_pos (u / 2)).le, sq, ← Real.exp_add,
        show u / 2 + u / 2 = u by ring]
    rw [hsqrt_exp]
    have hexp_sq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_sq]
    field_simp [(Real.exp_pos (u / 2)).ne', hu0.ne']
  rw [← hsubst]
  have hsub : Icc (Real.log a) (Real.log b) ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le hloga hu.1
  have hconv : ConvexOn ℝ (Icc (Real.log a) (Real.log b)) (fun u : ℝ ↦ Real.exp (u / 2) / u ^ 2) :=
    convexOn_exp_half_div_sq.subset hsub (convex_Icc _ _)
  have hcont : ContinuousOn (fun u : ℝ ↦ Real.exp (u / 2) / u ^ 2) (Icc (Real.log a) (Real.log b)) :=
    fun u hu ↦ ((Real.continuous_exp.comp (continuous_id.div_const 2)).continuousAt.div
      ((continuous_id.pow 2).continuousAt) (pow_ne_zero 2 (hsub hu).ne')).continuousWithinAt
  have htrap := convex_trapezoid_le hlog_le hconv hcont
  have hexp_a : Real.exp (Real.log a / 2) = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha0]; congr 1; ring
  have hexp_b : Real.exp (Real.log b / 2) = Real.sqrt b := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb0]; congr 1; ring
  rwa [hexp_a, hexp_b] at htrap

/-! ### Higher-prime-power bound for `ψ(t) - θ(t)` on `[1, 10^7]` -/

/-- For `2 ≤ t ≤ 10^7`, `ψ(t) - θ(t) = ∑_{k=2}^{23} θ(t^{1/k})`. -/
theorem psi_sub_theta_eq_sum {t : ℝ} (ht2 : 2 ≤ t) (ht7 : t ≤ 10 ^ (7 : ℕ)) :
    Chebyshev.psi t - Chebyshev.theta t =
      ∑ k ∈ Finset.Icc (2 : ℕ) 23, Chebyshev.theta (t ^ (1 / (k : ℝ))) := by
  have hlog2 : Nat.floor (Real.log t / Real.log 2) ≤ 23 := by
    have hlt24 : Real.log t / Real.log 2 < (24 : ℕ) := by
      rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      have h1 : t < (2 : ℝ) ^ (24 : ℕ) := by norm_num at ht7 ⊢; linarith
      have h2 : Real.log t < Real.log ((2 : ℝ) ^ (24 : ℕ)) :=
        Real.log_lt_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2 ⊢
      linarith
    have hfl_lt : Nat.floor (Real.log t / Real.log 2) < 24 :=
      (Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith))
        (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)).mpr hlt24
    omega
  have hpsi := Chebyshev.psi_eq_theta_add_sum_theta' ht2 hlog2
  linarith

end ButheNumericsPiSol
