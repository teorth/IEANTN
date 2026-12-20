/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Interface

/-! # Differentiation and mass of the cancellation kernel

On a neighborhood of any positive point we may work with a fixed number of
summands, since both `w` and its derivative vanish past the cutoff. At zero
we instead pass to the limit in the integral along the reciprocal integers.
-/

open Filter MeasureTheory Set Topology

namespace ButheKernel

private theorem hasDerivAt_weight_poly (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ 3 * (1 - 5 * x) / 4)
      (-2 + 9 * t - 12 * t ^ 2 + 5 * t ^ 3) t := by
  have d := hasDerivAt_id' t
  convert! ((((d.const_sub 1).pow 3).mul ((d.const_mul 5).const_sub 1)).div_const 4) using 1
  simp only [Pi.pow_apply]
  ring

private theorem hasDerivAt_weight (t : ℝ) : HasDerivAt w (dw t) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [dw, ite_eq_left ht.le]
    apply (hasDerivAt_weight_poly t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with x hx using ite_eq_left hx.le
  · have hleft : HasDerivWithinAt w 0 (Iic 1) 1 := by
      have h := hasDerivAt_weight_poly 1
      norm_num at h
      exact h.hasDerivWithinAt.congr (fun x hx => ite_eq_left hx) (ite_eq_left le_rfl)
    have hright : HasDerivWithinAt w 0 (Ici 1) 1 := by
      have hw : w 1 = 0 := by norm_num [w]
      refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ hw
      intro x hx
      rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | h
      · exact hw
      · exact ite_eq_right h.not_ge
    have h := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    norm_num [dw]
    exact h
  · rw [dw, ite_eq_right ht.not_ge]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx using ite_eq_right hx.not_ge

private theorem continuous_weight_deriv : Continuous dw := by
  unfold dw
  apply Continuous.if _ (by fun_prop) (by fun_prop)
  intro t ht
  change t ∈ frontier (Iic (1 : ℝ)) at ht
  rw [frontier_Iic, mem_singleton_iff] at ht
  norm_num [ht]

/-- Freeze the upper summation limit on a neighborhood by padding with zeros. -/
private theorem eventually_fixed_sum {s : ℝ} (hs : 0 < s) (f : ℕ → ℝ → ℝ)
    (hf : ∀ (i : ℕ) t, 1 < (i + 1 : ℝ) * t → f i t = 0) :
    (fun t => ∑ i ∈ Finset.range ⌊1 / t⌋₊, f i t) =ᶠ[𝓝 s]
      (fun t => ∑ i ∈ Finset.range ⌊1 / (s / 2)⌋₊, f i t) := by
  filter_upwards [lt_mem_nhds (half_lt_self hs)] with t ht
  have ht' := (half_pos hs).trans ht
  have hcut := Nat.floor_mono (one_div_le_one_div_of_le (half_pos hs) ht.le)
  apply Finset.sum_subset (Finset.range_mono hcut)
  intro i _ hi
  apply hf
  rw [← div_lt_iff₀ ht']
  have hi' : ⌊1 / t⌋₊ ≤ i := not_lt.mp (mt Finset.mem_range.mpr hi)
  exact (Nat.lt_floor_add_one _).trans_le (add_le_add_left (Nat.cast_le.mpr hi') _)

private theorem eventually_P_fixed {s : ℝ} (hs : 0 < s) :
    P =ᶠ[𝓝 s] (fun t => ∑ i ∈ Finset.range ⌊1 / (s / 2)⌋₊,
      (i + 1 : ℝ) * dw ((i + 1 : ℝ) * t)) :=
  eventually_fixed_sum hs (fun i t => (i + 1 : ℝ) * dw ((i + 1 : ℝ) * t))
    (fun _ _ h => by rw [dw, ite_eq_right h.not_ge, mul_zero])

theorem hasDerivAt_W {s : ℝ} (hs : 0 < s) : HasDerivAt W (P s) s := by
  have hw := eventually_fixed_sum hs (fun i t => w ((i + 1 : ℝ) * t))
    (fun _ _ h => ite_eq_right h.not_ge)
  rw [(eventually_P_fixed hs).eq_of_nhds]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hw
  apply HasDerivAt.fun_sum
  intro i _
  have hd := (hasDerivAt_id' s).const_mul (i + 1 : ℝ)
  rw [mul_one] at hd
  rw [mul_comm (i + 1 : ℝ) (dw _)]
  exact (hasDerivAt_weight _).comp s hd

theorem continuousAt_P {s : ℝ} (hs : 0 < s) : ContinuousAt P s := by
  refine ContinuousAt.congr ?_ (eventually_P_fixed hs).symm
  have := continuous_weight_deriv
  fun_prop

theorem P_integrable_aux (hP : ∀ s, P s ∈ Set.Icc (0 : ℝ) 0.18) :
    IntervalIntegrable P MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : ContinuousOn P (Ioc 0 1) :=
    fun _ hs => (continuousAt_P hs.1).continuousWithinAt
  refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    (hc.aestronglyMeasurable measurableSet_Ioc) 0.18 (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hP s).1]
  exact (hP s).2

theorem integral_P_aux (hi : IntervalIntegrable P MeasureTheory.volume 0 1)
    (hW : ∀ n : ℕ, 1 ≤ n → W (1 / (n : ℝ)) =
      -1 / 8 + 1 / (6 * (n : ℝ)) - 1 / (24 * (n : ℝ) ^ 3)) :
    (∫ s in (0 : ℝ)..1, P s) = 1 / 8 := by
  have h1 : W 1 = 0 := by
    have h := hW 1 le_rfl
    norm_num at h
    exact h
  have hmem (n : ℕ) (hn : 1 ≤ n) : 1 / (n : ℝ) ∈ Ioc (0 : ℝ) 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one hn' |>.trans (by simp)⟩
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝[uIcc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [uIcc_of_le zero_le_one]
    exact Ioc_subset_Icc_self (hmem n hn)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi right_mem_uIcc
  have hlim : Tendsto (fun n : ℕ => ∫ s in (1 / (n : ℝ))..1, P s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, P s)) := by
    simpa only [Function.comp_def, ← intervalIntegral.integral_symm] using
      ((hc 0 left_mem_uIcc).tendsto.comp ht').neg
  apply tendsto_nhds_unique hlim
  have hpoly := ((tendsto_const_nhds (x := (1 : ℝ) / 8)).sub (ht.div_const 6)).add
    ((ht.pow 3).div_const 24)
  norm_num at hpoly
  refine hpoly.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨hpos, hle⟩ := hmem n hn
  have hi' : IntervalIntegrable P volume (1 / (n : ℝ)) 1 := by
    apply hi.mono_set
    rw [uIcc_of_le hle, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hpos.le le_rfl
  have hd : ∀ s ∈ uIcc (1 / (n : ℝ)) 1, HasDerivAt W (P s) s := by
    rw [uIcc_of_le hle]
    exact fun _ hs => hasDerivAt_W (hpos.trans_le hs.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi', h1, hW n hn]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end ButheKernel
