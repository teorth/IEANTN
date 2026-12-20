/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Sharpness
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The unique crossing before 97

Keep π* fixed at its value at 96 for the continuous comparison, even at 97.
The derivative of `li` exceeds 1/5 while the derivative of the allowance is
less than 1/5 even after doubling it. Only at the very end do we restrict to the half-open cell.
-/

namespace Buthe2016Repair.v1
open Real IEANTN MeasureTheory Set ButheNumericsRiemannPi.v1.Dev
open scoped Topology

noncomputable def scaledGap (c x : ℝ) :=
  li x - riemannPrimeCounting 96 - c * (√x * log x / (8 * π))

lemma scaledGap_deriv (c : ℝ) {x : ℝ} (hx : x ∈ Icc (96 : ℝ) 97) :
    ∃ d : ℝ, HasDerivAt (scaledGap c) d x ∧ (c ≤ 2 → 0 < d) := by
  obtain ⟨ha, hb⟩ := hx
  have hx0 : 0 < x := by linarith
  have hs : 9 ≤ √x := (le_sqrt (by norm_num) hx0.le).mpr (by linarith)
  have hc : ∀ t ∈ Ioi (1 : ℝ), ContinuousAt (fun t ↦ 1 / log t) t := by
    intro t ht
    change 1 < t at ht
    exact continuousAt_const.div (continuousAt_log (by linarith)) (log_pos ht).ne'
  have hd : HasDerivAt li (1 / log x) x := by
    have hx1 : x ∈ Ioi (1 : ℝ) := by simp; linarith
    have hi := intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_inv_log one_lt_two (by linarith : (2 : ℝ) ≤ x))
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc x hx1) (hc x hx1)
    refine (hi.const_add (li 2)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show 2 < x by linarith)] with t ht
    exact li_eq_li_two_add_Li (le_of_lt ht)
  have hw := ((hasDerivAt_sqrt hx0.ne').mul (hasDerivAt_log hx0.ne')).div_const (8 * π)
  refine ⟨_, (hd.sub_const (riemannPrimeCounting 96)).sub (hw.const_mul c), fun hc ↦ ?_⟩
  have hl := log_pos (show 1 < x by linarith)
  have hu : log x ≤ 5 := by
    rw [← exp_le_exp, exp_log hx0]
    rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact (hb.trans (by norm_num : (97 : ℝ) ≤ 2.7 ^ 5)).trans (by gcongr; linarith [exp_one_gt_d9])
  apply sub_pos.mpr
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity))
  apply lt_of_lt_of_le (b := (1 : ℝ) / 5) _ (by gcongr)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  have h₁ : 1 / (2 * √x) * log x ≤ 1 / 18 * 5 := by gcongr; linarith
  have h₂ : √x * x⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx0]
    exact sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  linarith [pi_gt_three]

lemma scaledGap_strictMono {c : ℝ} (hc : c ≤ 2) :
    StrictMonoOn (scaledGap c) (Icc 96 97) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx ↦ (scaledGap_deriv c hx).choose_spec.1.continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨_, hd, hp⟩ := scaledGap_deriv c (interior_subset hx)
  rw [hd.deriv]
  exact hp hc

lemma count_eq_96 {x : ℝ} (hx : 96 ≤ x) (hu : x < 97) :
    riemannPrimeCounting x = riemannPrimeCounting 96 := by
  simpa using riemannPrimeCounting_eq_of_floor (n := 96)
    (by norm_num; exact hx) (by norm_num; exact hu)

lemma count_at_96 : riemannPrimeCounting 96 = (763224 : ℝ) / 27720 := by
  obtain ⟨_, _, _, _, _, _, hp96, _⟩ := st96_valid rfl
  convert pistarScaled_spec (n := 96) (by decide) using 1
  · norm_num
  · rw [← hp96]; norm_num [st96, LCM11]

private noncomputable def gap (x : ℝ) := scaledGap 1 x

private lemma gap_eq (x : ℝ) : gap x = li x - riemannPrimeCounting 96 - √x * log x / (8 * π) := by
  simp [gap, scaledGap]

private lemma left_endpoint : 0 < li 96 - riemannPrimeCounting 96 ∧ gap 96 < 0 := by
  obtain ⟨hl, _, hl', hu, _⟩ := st96_valid rfl
  rw [gap_eq, count_at_96]
  norm_num [st96, SCALE] at hl hl' hu
  refine ⟨by linarith, sub_neg.mpr ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have hs : 9.79 ≤ √(96 : ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h : (9.79 : ℝ) * 4.56 ≤ √96 * log 96 := by gcongr; linarith
  have : (li 96 - 763224 / 27720) * (8 * π) ≤ 1.74 * (8 * 3.15) := by
    gcongr <;> linarith [pi_lt_d2]
  linarith

theorem crossing : ∃ ξ : ℝ, 96 < ξ ∧ ξ < 96.9 ∧
    li ξ - riemannPrimeCounting ξ = √ξ * log ξ / (8 * π) ∧
    ∀ x : ℝ, 96 ≤ x → x < 97 →
      (√x * log x / (8 * π) < |riemannPrimeCounting x - li x| ↔ ξ < x) := by
  have hc : ContinuousOn gap (Icc 96 97) := fun x hx ↦
    (scaledGap_deriv 1 hx).choose_spec.1.continuousAt.continuousWithinAt
  have hm : StrictMonoOn gap (Icc 96 97) := scaledGap_strictMono (by norm_num)
  have hr : 0 < gap 96.9 := by rw [gap_eq]; exact sub_pos.mpr ivt_right
  obtain ⟨ξ, ⟨hl, hu⟩, he⟩ := intermediate_value_Icc (by norm_num : (96 : ℝ) ≤ 96.9)
    (hc.mono (Icc_subset_Icc_right (by norm_num))) ⟨left_endpoint.2.le, hr.le⟩
  refine ⟨ξ, lt_of_le_of_ne hl (by intro h; rw [← h] at he; exact left_endpoint.2.ne he),
    lt_of_le_of_ne hu (by intro h; rw [h] at he; exact hr.ne' he), ?_, ?_⟩
  · rw [count_eq_96 hl (by linarith)]
    rw [gap_eq] at he
    exact sub_eq_zero.mp he
  intro x hx hx'
  rw [count_eq_96 hx hx', abs_sub_comm, abs_of_nonneg (left_endpoint.1.le.trans
    (sub_le_sub (li_mono (by norm_num) hx) le_rfl))]
  rw [← hm.lt_iff_lt (show ξ ∈ Icc (96 : ℝ) 97 from ⟨hl, by linarith⟩) ⟨hx, hx'.le⟩, he, gap_eq]
  exact sub_pos.symm

end Buthe2016Repair.v1
