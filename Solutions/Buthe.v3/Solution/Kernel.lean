/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Pointwise
import Solution.Mass
import Solution.Moment

/-! # The cancellation kernel and its moments

Only `P` requires direct analysis. `integral_K_mul` transfers its moments to `K`
by dilation, and works with discontinuous test functions as well.
-/

open MeasureTheory Set intervalIntegral

namespace ButheKernel

theorem P_integrable : IntervalIntegrable P volume 0 1 :=
  P_integrable_aux fun s => ⟨P_nonneg s, P_le s⟩

theorem integral_P : (∫ s in (0 : ℝ)..1, P s) = 1/8 :=
  integral_P_aux P_integrable W_recip

theorem sqrt_moment : 0.073 ≤ ∫ s in (0 : ℝ)..1, P s * Real.sqrt s :=
  sqrt_moment_aux P_integrable P_lower P_cell

private theorem dilate {g : ℝ → ℝ} (hi : IntervalIntegrable g volume 0 1)
    (hz : ∀ s, 1 ≤ s → g s = 0) :
    IntervalIntegrable (fun s => g (4 * s)) volume 0 1 ∧
    (∫ s in (0 : ℝ)..1, g (4 * s)) = (1/4) * ∫ s in (0 : ℝ)..1, g s := by
  have he : EqOn g (fun _ => 0) (uIcc 1 4) := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 4)]
    exact fun s hs => hz s hs.1
  have hi' : IntervalIntegrable g volume 1 4 :=
    IntervalIntegrable.congr (he.symm.mono uIoc_subset_uIcc) intervalIntegrable_const
  constructor
  · simpa using (hi.trans hi').comp_mul_left (c := 4)
  · rw [integral_comp_mul_left g (by norm_num : (4:ℝ) ≠ 0), mul_zero, mul_one,
      ← integral_add_adjacent_intervals hi hi', integral_congr he, intervalIntegral.integral_zero,
      add_zero, smul_eq_mul, one_div]

theorem K_integrable : IntervalIntegrable K volume 0 1 :=
  P_integrable.add ((dilate P_integrable (fun _ hs => P_eq_zero hs)).1.const_mul 3)

theorem integral_K_mul {f : ℝ → ℝ}
    (hi : IntervalIntegrable (fun s => P s * f s) volume 0 1)
    (hd : IntervalIntegrable (fun s => P s * f (s / 4)) volume 0 1) :
    (∫ s in (0 : ℝ)..1, K s * f s) = (∫ s in (0 : ℝ)..1, P s * f s) +
      (3/4) * ∫ s in (0 : ℝ)..1, P s * f (s / 4) := by
  obtain ⟨hi', he⟩ := dilate hd fun s hs => by simp [P_eq_zero hs]
  simp only [show ∀ s : ℝ, 4 * s / 4 = s from fun s => by ring] at hi' he
  simp only [K, add_mul, mul_assoc]
  rw [integral_add hi (hi'.const_mul _), intervalIntegral.integral_const_mul, he]
  ring

theorem integral_K : (∫ s in (0 : ℝ)..1, K s) = 7/32 := by
  have hi : IntervalIntegrable (fun s => P s * 1) volume 0 1 := by simpa using P_integrable
  have h := integral_K_mul (f := fun _ => 1) hi hi
  norm_num [integral_P] at h
  exact h

theorem K_moment_eq {p : ℝ} (hp : 0 ≤ p) :
    (∫ s in (0 : ℝ)..1, K s * s ^ p) =
      (∫ s in (0 : ℝ)..1, P s * s ^ p) * (1 + (3/4) / 4^p) := by
  have hi := P_integrable.mul_continuousOn (Real.continuous_rpow_const hp).continuousOn
  have hd : Continuous (fun s : ℝ => (s / 4) ^ p) :=
    (Real.continuous_rpow_const hp).comp (continuous_id.div_const 4)
  rw [integral_K_mul hi (P_integrable.mul_continuousOn hd.continuousOn)]
  have he : EqOn (fun s => P s * (s / 4) ^ p)
      (fun s => P s * s ^ p * (4 ^ p)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro s hs
    dsimp only
    rw [Real.div_rpow hs.1 (by norm_num), div_eq_mul_inv, mul_assoc]
  rw [integral_congr he, intervalIntegral.integral_mul_const]
  ring

theorem P_moment_le {p : ℝ} (hp : 0 ≤ p) : (∫ s in (0 : ℝ)..1, P s * s ^ p) ≤ 1/8 := by
  rw [← integral_P]
  refine integral_mono_on_of_le_Ioo zero_le_one
    (P_integrable.mul_continuousOn (Real.continuous_rpow_const hp).continuousOn) P_integrable ?_
  intro s hs
  exact mul_le_of_le_one_right (P_nonneg s) (Real.rpow_le_one hs.1.le hs.2.le hp)

theorem K_moment_le {p : ℝ} (hp : 0 ≤ p) :
    (∫ s in (0 : ℝ)..1, K s * s ^ p) ≤ (1/8) * (1 + (3/4) / 4^p) := by
  rw [K_moment_eq hp]
  exact mul_le_mul_of_nonneg_right (P_moment_le hp) (by positivity)

theorem K_sqrt_moment : 0.100375 ≤ ∫ s in (0 : ℝ)..1, K s * Real.sqrt s := by
  have h := K_moment_eq (by norm_num : (0:ℝ) ≤ 1 / 2)
  simp only [← Real.sqrt_eq_rpow] at h
  rw [h, (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num : (0:ℝ) ≤ 2)).mpr (by norm_num)]
  linarith only [sqrt_moment]

theorem integral_P_tail_eq {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (∫ s in a..1, P s) = -W a := by
  have hi : IntervalIntegrable P volume a 1 := by
    apply P_integrable.mono_set
    rw [uIcc_of_le ha', uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.le le_rfl
  have hd : ∀ s ∈ uIcc a 1, HasDerivAt W (P s) s := by
    rw [uIcc_of_le ha']
    exact fun _ hs => hasDerivAt_W (ha.trans_le hs.1)
  rw [integral_eq_sub_of_hasDerivAt hd hi, show W 1 = 0 by norm_num [W, w], zero_sub]

open Filter Topology in
theorem tendsto_W_right : Tendsto W (𝓝[>] 0) (𝓝 (-1/8)) := by
  have hc := continuousOn_primitive_interval' P_integrable right_mem_uIcc
  have h : ContinuousWithinAt (fun x => ∫ s in (1 : ℝ)..x, P s) (Ioi 0) 0 := by
    apply (hc 0 left_mem_uIcc).mono_of_mem_nhdsWithin
    rw [uIcc_of_le zero_le_one]
    exact Icc_mem_nhdsGT zero_lt_one
  have ht := h.tendsto
  rw [intervalIntegral.integral_symm, integral_P, ← neg_div] at ht
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  rw [intervalIntegral.integral_symm, integral_P_tail_eq hx.1 hx.2, neg_neg]

end ButheKernel
