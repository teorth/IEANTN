/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import IEANTN.Nodes.RosserSchoenfeld1962PartialSummation.v1.Conclusions

open Real Finset MeasureTheory Filter
open scoped Topology
open RosserSchoenfeld1962Theorem5.v1

namespace RosserSchoenfeld1962PartialSummation.v1.Proof

theorem reciprocalLog_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => 1 / (t * log t))
      (-((1 + log x) / (x ^ 2 * log x ^ 2))) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hl : log x ≠ 0 := ne_of_gt (log_pos hx)
  have h : HasDerivAt (fun t : ℝ => t * log t) (log x + 1) x := by
    convert! (hasDerivAt_id x).mul (hasDerivAt_log hx0) using 1; simp [hx0]
  convert! h.inv (mul_ne_zero hx0 hl) using 1
  · simp only [one_div]; rfl
  · ring

theorem reciprocalLog_deriv {x : ℝ} (hx : 1 < x) :
    deriv (fun t : ℝ => 1 / (t * log t)) x =
      -((1 + log x) / (x ^ 2 * log x ^ 2)) :=
  (reciprocalLog_hasDerivAt hx).deriv

theorem partialSummation_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    primeReciprocalSum x = Chebyshev.theta x / (x * log x) +
      ∫ t in 2..x, Chebyshev.theta t * (1 + log t) / (t ^ 2 * log t ^ 2) := by
  let a : ℕ → ℝ := Set.indicator (Set.ofPred Nat.Prime) (fun n => log n)
  have ha (t : ℝ) : (∑ n ∈ Icc 0 ⌊t⌋₊, a n) = Chebyshev.theta t := by
    simp [a, Set.indicator_apply, sum_filter, Chebyshev.theta_eq_sum_Icc]
  have hd : ∀ z ∈ Set.Icc 2 x, 1 < z := by intro z hz; linarith [hz.1]
  have hi : IntegrableOn (deriv (fun t : ℝ => 1 / (t * log t))) (Set.Icc 2 x) := by
    apply ContinuousOn.integrableOn_Icc
    have hc : ContinuousOn (fun t : ℝ => -((1 + log t) / (t ^ 2 * log t ^ 2)))
        (Set.Icc 2 x) := by
      intro z hz
      have hz0 : z ≠ 0 := ne_of_gt (by linarith [hz.1])
      have hl : log z ≠ 0 := ne_of_gt (log_pos (hd z hz))
      have : z ^ 2 * log z ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ hl)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    exact hc.congr fun z hz => reciprocalLog_deriv (hd z hz)
  trans ∑ n ∈ Icc 0 ⌊x⌋₊, (1 / ((n : ℝ) * log n)) * a n
  · simp only [primeReciprocalSum, ← Finset.Icc_bot, sum_filter]
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · have hl : log (n : ℝ) ≠ 0 :=
        log_ne_zero_of_pos_of_ne_one (mod_cast hp.pos) (mod_cast hp.ne_one)
      simp [a, hp, field]
    · simp [a, hp]
  rw [sum_mul_eq_sub_integral_mul₁ a (f := fun t => 1 / (t * log t))
    (by simp [a]) (by simp [a]) x (fun z hz => (reciprocalLog_hasDerivAt (hd z hz)).differentiableAt) hi,
    ← intervalIntegral.integral_of_le hx]
  simp_rw [ha]
  have he : (∫ t in 2..x, deriv (fun t : ℝ => 1 / (t * log t)) t * Chebyshev.theta t) =
      -(∫ t in 2..x, Chebyshev.theta t * (1 + log t) / (t ^ 2 * log t ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : 1 < t := by rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
    dsimp only
    rw [reciprocalLog_deriv ht1]
    ring
  rw [he]
  ring

theorem partialSummation {x : ℝ} (hx : 1 < x) :
    primeReciprocalSum x = Chebyshev.theta x / (x * log x) +
      ∫ t in 2..x, Chebyshev.theta t * (1 + log t) / (t ^ 2 * log t ^ 2) := by
  obtain h | h := le_or_gt 2 x
  · exact partialSummation_of_two_le h
  have hs : primeReciprocalSum x = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    have hpx : (p : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (mem_Iic.mp hp)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    linarith
  have hi : (∫ t in x..2, Chebyshev.theta t * (1 + log t) / (t ^ 2 * log t ^ 2)) = 0 := by
    calc
      _ = ∫ t in x..2, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le h.le
        intro t ht
        simp [Chebyshev.theta_eq_zero_of_lt_two ht.2]
      _ = 0 := by simp
  rw [hs, Chebyshev.theta_eq_zero_of_lt_two h, intervalIntegral.integral_symm, hi]
  simp

theorem boundary_tendsto_zero :
    Tendsto (fun x : ℝ => (Chebyshev.theta x - x) / (x * log x)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x : ℝ => (log 4 + 1) / log x)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < log x := log_pos hx
    have hb : |Chebyshev.theta x - x| ≤ (log 4 + 1) * x := by
      rw [abs_le]
      constructor
      · have ht := Chebyshev.theta_nonneg x
        have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
        nlinarith
      · have ht := Chebyshev.theta_le_log4_mul_x hx0.le
        nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx0 hl)]
    apply (div_le_iff₀ (mul_pos hx0 hl)).mpr
    calc
      _ ≤ (log 4 + 1) * x := hb
      _ = ((log 4 + 1) / log x) * (x * log x) := by field_simp
  · exact tendsto_const_nhds.div_atTop tendsto_log_atTop

theorem weight_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn reciprocalKernel (Set.Icc a b) := by
  intro x hx
  have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hl : log x ≠ 0 := ne_of_gt (log_pos hx1)
  have : x ^ 2 * log x ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hl)
  exact ContinuousAt.continuousWithinAt (by unfold reciprocalKernel; fun_prop)

theorem theta_weight_integrableOn {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t => Chebyshev.theta t * reciprocalKernel t) (Set.Icc a b) := by
  simp_rw [Chebyshev.theta_eq_sum_Icc, sum_filter, mul_comm]
  exact integrableOn_mul_sum_Icc (fun n : ℕ => if n.Prime then log n else 0)
    (by linarith) (weight_continuousOn ha).integrableOn_Icc

theorem mainTerm_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => log (log t) - (log t)⁻¹) (x * reciprocalKernel x) x := by
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hl : log x ≠ 0 := ne_of_gt (log_pos hx)
  convert! ((hasDerivAt_log hx0).log hl).sub ((hasDerivAt_log hx0).inv hl) using 1
  unfold reciprocalKernel
  field_simp
  ring

theorem finite_error_identity {x : ℝ} (hx : 1 < x) :
    primeReciprocalSum x - log (log x) =
      (Chebyshev.theta x - x) / (x * log x) +
        (log 2)⁻¹ - log (log 2) + ∫ t in 2..x, thetaErrorKernel t := by
  have hmin : 1 < min (2 : ℝ) x := lt_min (by norm_num) hx
  have ht : IntervalIntegrable (fun t => Chebyshev.theta t * reciprocalKernel t) volume 2 x := by
    rw [intervalIntegrable_iff']
    exact theta_weight_integrableOn hmin
  have hm : IntervalIntegrable (fun t => t * reciprocalKernel t) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_id.mul (weight_continuousOn hmin)
  have he : (∫ t in 2..x, thetaErrorKernel t) =
      (∫ t in 2..x, Chebyshev.theta t * reciprocalKernel t) - ∫ t in 2..x, t * reciprocalKernel t := by
    simp_rw [thetaErrorKernel, sub_mul]
    exact intervalIntegral.integral_sub ht hm
  have hp : (∫ t in 2..x, t * reciprocalKernel t) =
      (log (log x) - (log x)⁻¹) - (log (log 2) - (log 2)⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hm
    intro t ht
    exact mainTerm_hasDerivAt (lt_of_lt_of_le hmin ht.1)
  rw [he, hp, partialSummation hx]
  simp only [reciprocalKernel, mul_div_assoc]
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hl : log x ≠ 0 := ne_of_gt (log_pos hx)
  field_simp
  ring

theorem errorKernel_integrableOn {a b : ℝ} (ha : 1 < a) :
    IntegrableOn thetaErrorKernel (Set.Icc a b) := by
  have hm : IntegrableOn (fun t => t * reciprocalKernel t) (Set.Icc a b) :=
    (continuousOn_id.mul (weight_continuousOn ha)).integrableOn_Icc
  change IntegrableOn (fun t => (Chebyshev.theta t - t) * reciprocalKernel t) _
  simp_rw [sub_mul]
  exact (theta_weight_integrableOn ha).sub hm

theorem errorKernel_integrable_tail
    (hi : IntegrableOn thetaErrorKernel (Set.Ioi 2)) {x : ℝ} (hx : 1 < x) :
    IntegrableOn thetaErrorKernel (Set.Ioi x) := by
  obtain h | h := le_or_gt 2 x
  · exact hi.mono_set (Set.Ioi_subset_Ioi h)
  · have hc : IntegrableOn thetaErrorKernel (Set.Ioc x 2) :=
      (errorKernel_integrableOn hx).mono_set Set.Ioc_subset_Icc_self
    simpa only [Set.Ioc_union_Ioi_eq_Ioi h.le] using hc.union hi

theorem mertens_limit (hi : IntegrableOn thetaErrorKernel (Set.Ioi 2)) :
    Tendsto (fun x : ℝ => primeReciprocalSum x - log (log x)) atTop
      (𝓝 ((log 2)⁻¹ - log (log 2) + ∫ t in Set.Ioi 2, thetaErrorKernel t)) := by
  have h := ((boundary_tendsto_zero.add_const ((log 2)⁻¹)).sub_const (log (log 2))).add
    (intervalIntegral_tendsto_integral_Ioi 2 hi tendsto_id)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (finite_error_identity hx).symm

theorem error_identity (B : ℝ) (hi : IntegrableOn thetaErrorKernel (Set.Ioi 2))
    (hB : Tendsto (fun x : ℝ => primeReciprocalSum x - log (log x)) atTop (𝓝 B))
    {x : ℝ} (hx : 1 < x) :
    primeReciprocalSum x = log (log x) + B +
      (Chebyshev.theta x - x) / (x * log x) - ∫ t in Set.Ioi x, thetaErrorKernel t := by
  have hconstant := tendsto_nhds_unique hB (mertens_limit hi)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hi (errorKernel_integrable_tail hi hx)
  have hfinite := finite_error_identity hx
  rw [hconstant]
  linarith

end RosserSchoenfeld1962PartialSummation.v1.Proof
