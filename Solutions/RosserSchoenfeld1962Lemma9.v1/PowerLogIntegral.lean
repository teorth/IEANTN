/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open Real MeasureTheory Filter
open scoped Topology

namespace RS1962Lemma9

noncomputable def kernel (n a t : ℝ) : ℝ :=
  t ^ (a - n - 1) * (1 + n * log t) / log t ^ 2

noncomputable def majorant (n a t : ℝ) : ℝ :=
  t ^ (a - n - 1) * (n * log t + n / (n - a)) / log t ^ 2

noncomputable def primitive (n a t : ℝ) : ℝ :=
  -(n / (n - a)) * t ^ (a - n) / log t

lemma primitive_deriv {n a t : ℝ} (han : a < n) (ht : 1 < t) :
    HasDerivAt (primitive n a) (majorant n a t) t := by
  have ht0 : t ≠ 0 := ne_of_gt (by linarith)
  have hl : log t ≠ 0 := (log_pos ht).ne'
  have hd : n - a ≠ 0 := (sub_pos.mpr han).ne'
  have hp := (hasDerivAt_id t).rpow_const (p := a - n) (Or.inl ht0)
  convert! (hp.const_mul (-(n / (n - a)))).div (hasDerivAt_log ht0) hl using 1
  dsimp [primitive, majorant]
  rw [rpow_sub_one ht0]
  field_simp
  ring

lemma primitive_tendsto {n a : ℝ} (han : a < n) :
    Tendsto (primitive n a) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t ^ (a - n)) atTop (𝓝 0) := by
    convert! tendsto_rpow_neg_atTop (sub_pos.mpr han) using 1
    funext t
    congr 1
    ring
  unfold primitive
  exact (hp.const_mul (-(n / (n - a)))).div_atTop tendsto_log_atTop

lemma kernel_nonneg {n a t : ℝ} (ha : 0 ≤ a) (han : a < n) (ht : 1 < t) :
    0 ≤ kernel n a t := by
  have hn : 0 < n := ha.trans_lt han
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := log_pos ht
  unfold kernel
  positivity

lemma majorant_nonneg {n a t : ℝ} (ha : 0 ≤ a) (han : a < n) (ht : 1 < t) :
    0 ≤ majorant n a t := by
  have hn : 0 < n := ha.trans_lt han
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := log_pos ht
  have hd : 0 < n - a := sub_pos.mpr han
  unfold majorant
  positivity

lemma kernel_le_majorant {n a t : ℝ} (ha : 0 ≤ a) (han : a < n) (ht : 1 < t) :
    kernel n a t ≤ majorant n a t := by
  have hr : 1 ≤ n / (n - a) := (le_div_iff₀ (sub_pos.mpr han)).2 (by linarith)
  unfold kernel majorant
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by linarith) _)
  linarith

lemma majorant_integrable {n a x : ℝ} (ha : 0 ≤ a) (han : a < n) (hx : 1 < x) :
    IntegrableOn (majorant n a) (Set.Ioi x) := by
  exact integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => primitive_deriv han (hx.trans_le ht))
    (fun t ht => majorant_nonneg ha han (hx.trans ht)) (primitive_tendsto han)

lemma majorant_integral {n a x : ℝ} (ha : 0 ≤ a) (han : a < n) (hx : 1 < x) :
    (∫ t in Set.Ioi x, majorant n a t) = n / (n - a) * (x ^ (a - n) / log x) := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => primitive_deriv han (hx.trans_le ht))
    (majorant_integrable ha han hx) (primitive_tendsto han)
  convert! h using 1
  simp [primitive]
  ring

lemma kernel_integrable {n a x : ℝ} (ha : 0 ≤ a) (han : a < n) (hx : 1 < x) :
    IntegrableOn (kernel n a) (Set.Ioi x) := by
  have hm : Measurable (kernel n a) := by unfold kernel; fun_prop
  apply (majorant_integrable ha han hx).mono' hm.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg ha han (hx.trans ht))]
  exact kernel_le_majorant ha han (hx.trans ht)

lemma integral_bound {n a x : ℝ} (ha : 0 ≤ a) (han : a < n) (hx : 1 < x) :
    (∫ t in Set.Ioi x, kernel n a t) ≤ n / (n - a) * (x ^ (a - n) / log x) := by
  rw [← majorant_integral ha han hx]
  apply integral_mono_ae (kernel_integrable ha han hx) (majorant_integrable ha han hx)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact kernel_le_majorant ha han (hx.trans ht)

end RS1962Lemma9
