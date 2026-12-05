/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import PowerLogIntegral
import IEANTN.Nodes.RosserSchoenfeld1962Lemma9.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld1962.v4.Conclusions

open Real MeasureTheory Filter
open scoped Topology
open RosserSchoenfeld1962PartialSummation.v1 (reciprocalKernel)

namespace RS1962Lemma9

noncomputable def gapTail (t : ℝ) : ℝ :=
  (Chebyshev.psi t - Chebyshev.theta t) * reciprocalKernel t

lemma gapTail_measurable : Measurable gapTail := by
  have hp := Chebyshev.psi_mono.measurable
  have ht := Chebyshev.theta_mono.measurable
  unfold gapTail reciprocalKernel
  fun_prop

lemma weight_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ reciprocalKernel t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := log_pos ht
  unfold reciprocalKernel
  positivity

lemma sqrt_weight {t : ℝ} (ht : 0 < t) :
    sqrt t * reciprocalKernel t = kernel 1 (1 / 2) t := by
  have he : t ^ ((1 : ℝ) / 2 - 1 - 1) = t ^ ((1 : ℝ) / 2) / t ^ 2 := by
    rw [show (1 : ℝ) / 2 - 1 - 1 = 1 / 2 - (2 : ℕ) by norm_num,
      rpow_sub_natCast ht.ne']
  unfold kernel reciprocalKernel
  rw [he, sqrt_eq_rpow]
  ring

lemma gapTail_bound (hgap : RosserSchoenfeld1962.v4.equation_3_36)
    {t : ℝ} (ht : 1 < t) : ‖gapTail t‖ ≤ 1.42620 * kernel 1 (1 / 2) t := by
  have ht0 : 0 < t := by linarith
  have hnonneg : 0 ≤ gapTail t :=
    mul_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t)) (weight_nonneg ht)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, gapTail]
  calc
    _ ≤ (1.42620 * sqrt t) * reciprocalKernel t :=
      mul_le_mul_of_nonneg_right (hgap t ht0).le (weight_nonneg ht)
    _ = _ := by rw [mul_assoc, sqrt_weight ht0]

lemma gapTail_integrable (hgap : RosserSchoenfeld1962.v4.equation_3_36)
    {x : ℝ} (hx : 1 < x) : IntegrableOn gapTail (Set.Ioi x) := by
  have hi := (kernel_integrable (n := 1) (a := 1 / 2) (by norm_num) (by norm_num) hx).const_mul
    (1.42620 : ℝ)
  apply hi.mono' gapTail_measurable.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact gapTail_bound hgap (hx.trans ht)

lemma gapTail_integral_bound (hgap : RosserSchoenfeld1962.v4.equation_3_36)
    {x : ℝ} (hx : 1 < x) :
    (∫ t in Set.Ioi x, gapTail t) ≤ 2.85240 / (sqrt x * log x) := by
  have hi := (kernel_integrable (n := 1) (a := 1 / 2) (by norm_num) (by norm_num) hx).const_mul
    (1.42620 : ℝ)
  have he : x ^ ((1 : ℝ) / 2 - 1) = (sqrt x)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
      rpow_neg (by linarith : 0 ≤ x), ← sqrt_eq_rpow]
  calc
    _ ≤ ∫ t in Set.Ioi x, 1.42620 * kernel 1 (1 / 2) t := by
      apply integral_mono_ae (gapTail_integrable hgap hx) hi
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      exact (le_abs_self _).trans (gapTail_bound hgap (hx.trans ht))
    _ = 1.42620 * ∫ t in Set.Ioi x, kernel 1 (1 / 2) t := integral_const_mul _ _
    _ ≤ 1.42620 * (1 / (1 - 1 / 2) * (x ^ ((1 : ℝ) / 2 - 1) / log x)) :=
      mul_le_mul_of_nonneg_left (integral_bound (by norm_num) (by norm_num) hx) (by norm_num)
    _ = _ := by rw [he]; norm_num [div_eq_mul_inv, mul_inv_rev]; ring

end RS1962Lemma9

namespace RosserSchoenfeld1962Lemma9.v1

theorem challenge_lemma9_integrable : lemma9_integrable := by
  intro n a x ha han hx
  exact RS1962Lemma9.kernel_integrable ha han hx

theorem challenge_lemma9 : lemma9 := by
  intro n a x ha han hx
  exact RS1962Lemma9.integral_bound ha han hx

theorem challenge_psi_theta_tail_integrable
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36) :
    psi_theta_tail_integrable := by
  intro x hx
  exact RS1962Lemma9.gapTail_integrable rosserschoenfeld1962_v4_equation_3_36 hx

theorem challenge_psi_theta_tail_bound
    (rosserschoenfeld1962_v4_equation_3_36 : RosserSchoenfeld1962.v4.equation_3_36) :
    psi_theta_tail_bound := by
  intro x hx
  exact RS1962Lemma9.gapTail_integral_bound rosserschoenfeld1962_v4_equation_3_36 hx

end RosserSchoenfeld1962Lemma9.v1
