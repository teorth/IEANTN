/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic
public import IEANTN.Nodes.RosserSchoenfeld1962PartialSummation.v1.Conclusions

@[expose] public section

open Real MeasureTheory Filter Finset
open scoped Topology
open RosserSchoenfeld1962PartialSummation.v1

namespace RS1962ThetaTail

noncomputable def logMajorant (t : ℝ) : ℝ :=
  (1 + log t) / (t * log t ^ 4)

noncomputable def logPrimitive (t : ℝ) : ℝ :=
  -(1 / (2 * log t ^ 2) + 1 / (3 * log t ^ 3))

lemma logPrimitive_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt logPrimitive (logMajorant t) t := by
  have ht0 : t ≠ 0 := ne_of_gt (by linarith)
  have hl : log t ≠ 0 := (log_pos ht).ne'
  have h2 := ((hasDerivAt_log ht0).pow 2).const_mul 2
  have h3 := ((hasDerivAt_log ht0).pow 3).const_mul 3
  convert! ((h2.inv (mul_ne_zero (by norm_num) (pow_ne_zero _ hl))).add
    (h3.inv (mul_ne_zero (by norm_num) (pow_ne_zero _ hl)))).neg using 1
  · funext s
    simp [logPrimitive, one_div]
  · dsimp [logMajorant]
    field_simp
    ring

lemma logPrimitive_tendsto : Tendsto logPrimitive atTop (𝓝 0) := by
  have h := tendsto_log_atTop.inv_tendsto_atTop
  have h2 := h.pow 2
  have h3 := h.pow 3
  convert! ((h2.div_const 2).add (h3.div_const 3)).neg using 1
  · funext t
    simp [logPrimitive, div_eq_mul_inv, mul_comm]
  · norm_num

lemma logMajorant_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ logMajorant t := by
  have := log_pos ht
  unfold logMajorant
  positivity

lemma logMajorant_integrable {x : ℝ} (hx : 1 < x) :
    IntegrableOn logMajorant (Set.Ioi x) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => logPrimitive_deriv (hx.trans_le ht))
    (fun t ht => logMajorant_nonneg (hx.trans ht)) logPrimitive_tendsto

lemma logMajorant_integral {x : ℝ} (hx : 1 < x) :
    (∫ t in Set.Ioi x, logMajorant t) = 1 / (2 * log x ^ 2) + 1 / (3 * log x ^ 3) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => logPrimitive_deriv (hx.trans_le ht))
    (logMajorant_integrable hx) logPrimitive_tendsto
  simpa [logPrimitive] using h

lemma errorKernel_measurable : Measurable thetaErrorKernel := by
  have hm := Chebyshev.theta_mono.measurable
  unfold thetaErrorKernel reciprocalKernel
  fun_prop

lemma errorKernel_bound {a t : ℝ} (ht : 1 < t)
    (hb : |Chebyshev.theta t - t| ≤ a * t / log t ^ 2) :
    ‖thetaErrorKernel t‖ ≤ a * logMajorant t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := log_pos ht
  have hk : 0 ≤ reciprocalKernel t := by unfold reciprocalKernel; positivity
  rw [Real.norm_eq_abs, thetaErrorKernel, abs_mul, abs_of_nonneg hk]
  calc
    _ ≤ (a * t / log t ^ 2) * reciprocalKernel t := mul_le_mul_of_nonneg_right hb hk
    _ = a * logMajorant t := by
      unfold reciprocalKernel logMajorant
      field_simp

lemma errorKernel_integrable_above {a A : ℝ} (hA : 1 < A)
    (hb : ∀ t : ℝ, A ≤ t → |Chebyshev.theta t - t| ≤ a * t / log t ^ 2) :
    IntegrableOn thetaErrorKernel (Set.Ioi A) := by
  apply ((logMajorant_integrable hA).const_mul a).mono'
    errorKernel_measurable.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact errorKernel_bound (hA.trans ht) (hb t ht.le)

-- These compact-interval arguments reuse the earlier partial-summation solution.
lemma weight_continuousOn {a b : ℝ} (ha : 1 < a) :
    ContinuousOn reciprocalKernel (Set.Icc a b) := by
  intro x hx
  have hx1 : 1 < x := lt_of_lt_of_le ha hx.1
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hl : log x ≠ 0 := ne_of_gt (log_pos hx1)
  have : x ^ 2 * log x ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hl)
  exact ContinuousAt.continuousWithinAt (by unfold reciprocalKernel; fun_prop)

lemma errorKernel_integrableOn {a b : ℝ} (ha : 1 < a) :
    IntegrableOn thetaErrorKernel (Set.Icc a b) := by
  have ht : IntegrableOn (fun t => Chebyshev.theta t * reciprocalKernel t) (Set.Icc a b) := by
    simp_rw [Chebyshev.theta_eq_sum_Icc, sum_filter, mul_comm]
    exact integrableOn_mul_sum_Icc (fun n : ℕ => if n.Prime then log n else 0)
      (by linarith) (weight_continuousOn ha).integrableOn_Icc
  have hm : IntegrableOn (fun t => t * reciprocalKernel t) (Set.Icc a b) :=
    (continuousOn_id.mul (weight_continuousOn ha)).integrableOn_Icc
  change IntegrableOn (fun t => (Chebyshev.theta t - t) * reciprocalKernel t) _
  simp_rw [sub_mul]
  exact ht.sub hm

lemma errorKernel_integrable {a A : ℝ} (hA : 1 < A)
    (hb : ∀ t : ℝ, A ≤ t → |Chebyshev.theta t - t| ≤ a * t / log t ^ 2) :
    IntegrableOn thetaErrorKernel (Set.Ioi 2) := by
  have hi := errorKernel_integrable_above hA hb
  obtain h | h := le_total A 2
  · exact hi.mono_set (Set.Ioi_subset_Ioi h)
  · have hc : IntegrableOn thetaErrorKernel (Set.Ioc 2 A) :=
      (errorKernel_integrableOn (by norm_num : (1 : ℝ) < 2)).mono_set Set.Ioc_subset_Icc_self
    simpa only [Set.Ioc_union_Ioi_eq_Ioi h] using hc.union hi

lemma errorKernel_integral_bound {a A x : ℝ} (hA : 1 < A) (hx : A ≤ x)
    (hb : ∀ t : ℝ, A ≤ t → |Chebyshev.theta t - t| ≤ a * t / log t ^ 2) :
    |∫ t in Set.Ioi x, thetaErrorKernel t| ≤
      a / (2 * log x ^ 2) + a / (3 * log x ^ 3) := by
  have hx1 : 1 < x := hA.trans_le hx
  have hm := (logMajorant_integrable hx1).const_mul a
  have h := norm_integral_le_of_norm_le hm (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact errorKernel_bound (hx1.trans ht) (hb t (hx.trans ht.le)))
  rw [Real.norm_eq_abs, integral_const_mul, logMajorant_integral hx1] at h
  convert! h using 1
  ring

end RS1962ThetaTail
