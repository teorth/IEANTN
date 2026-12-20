/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weight

/-! # The integral of the sum over multiples

Cut off at `1/N` *before* integrating the sum over multiples. Each summand
has a factored primitive, leaving a fourth-power sum. Its exact discrete
primitive gives the limit without any interchange at the singular endpoint.
-/

noncomputable section
open Finset MeasureTheory Filter Topology intervalIntegral
namespace Cancel

theorem W_eq_sum {s : ℝ} {N : ℕ} (hs : 0 < s) (hN : ⌊1/s⌋₊ ≤ N) :
    W s = ∑ i ∈ Icc 1 N, w (i*s) := by
  rw [W, ite_eq_right hs.ne']
  refine sum_subset (Icc_subset_Icc le_rfl hN) ?_
  intro i hi h
  have h' : 1 < (i : ℝ)*s := by
    by_contra! h'
    exact h (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (Nat.le_floor_iff (by positivity)).mpr ((le_div_iff₀ hs).mpr h')⟩)
  exact ite_eq_right (not_le.mpr h')

theorem continuousAt_W {s : ℝ} (hs : 0 < s) : ContinuousAt W s := by
  have hc : Continuous (fun t : ℝ => ∑ i ∈ Icc 1 ⌊1/(s/2)⌋₊, w (i*t)) := by
    apply continuous_finsetSum
    exact fun i _ => continuous_w.comp (by fun_prop)
  apply hc.continuousAt.congr
  filter_upwards [lt_mem_nhds (show s/2 < s by linarith)] with t ht
  exact (W_eq_sum (by linarith : 0 < t)
    (Nat.floor_mono (one_div_le_one_div_of_le (by positivity) ht.le))).symm

@[simp] theorem W_one : W 1 = 0 := by norm_num [W, w]

private theorem integral_w {x y : ℝ} (hx : x ≤ 1) (hy : 1 ≤ y) :
    (∫ t in x..y, w t) = -(x * (1-x)^4 / 4) := by
  rw [← integral_add_adjacent_intervals (continuous_w.intervalIntegrable x 1)
    (continuous_w.intervalIntegrable 1 y)]
  have hzero : (∫ t in (1 : ℝ)..y, w t) = 0 := by
    rw [← integral_zero (a := 1) (b := y) (μ := volume) (E := ℝ)]
    apply integral_congr
    rw [Set.uIcc_of_le hy]
    intro t ht
    obtain rfl | ht := ht.1.eq_or_lt
    · norm_num [w]
    · exact ite_eq_right (not_le.mpr ht)
  rw [hzero, add_zero]
  have hderiv : ∀ t ∈ Set.Ioo x 1,
      HasDerivAt (fun t : ℝ => t * (1-t)^4 / 4) (w t) t := by
    intro t ht
    rw [w, ite_eq_left ht.2.le]
    convert! ((hasDerivAt_id' t).mul (((hasDerivAt_id' t).const_sub 1).pow 4)).div_const 4 using 1
    simp only [Pi.pow_apply]
    ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hx (by fun_prop) hderiv
    (continuous_w.intervalIntegrable _ _)]
  norm_num

/-- The mesh-dependent discrete primitive of the fourth power. -/
private def F (x h : ℝ) := x^5/5 - h*x^4/2 + h^2*x^3/3 - h^4*x/30

private theorem F_step (x h : ℝ) : F x h - F (x+h) h = -h * x^4 := by
  unfold F
  ring

private theorem integral_W_cut {N : ℕ} (hN : 1 ≤ N) :
    (∫ s in (1 : ℝ)/N..1, W s) = -F 1 (1/N) / 4 := by
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  let h : ℝ := 1/N
  have hh : 0 < h := by unfold h; positivity
  have hle : h ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  let Q (i : ℕ) := F (1 - ((i : ℝ)-1)*h) h / 4
  calc
    _ = ∫ s in h..1, ∑ i ∈ Icc 1 N, w (i*s) := by
      apply integral_congr
      rw [Set.uIcc_of_le hle]
      intro s hs
      refine W_eq_sum (hh.trans_le hs.1) ?_
      have hrecip : 1/s ≤ (N : ℝ) := by
        refine (one_div_le_one_div_of_le hh hs.1).trans ?_
        simp [h]
      simpa using Nat.floor_mono hrecip
    _ = ∑ i ∈ Icc 1 N, ∫ s in h..1, w (i*s) :=
      integral_finsetSum (f := fun i : ℕ => fun s : ℝ => w (i*s))
        (fun i _ => (continuous_w.comp (by fun_prop)).intervalIntegrable _ _)
    _ = ∑ i ∈ Icc 1 N, (Q (i+1) - Q i) := by
      refine sum_congr rfl fun i hi => ?_
      have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
      have hi0 : (i : ℝ) ≠ 0 := by linarith
      have hih : (i : ℝ)*h ≤ 1 := by
        rw [show h = 1/N from rfl, ← mul_div_assoc, mul_one, div_le_iff₀ hpos, one_mul]
        exact_mod_cast (mem_Icc.mp hi).2
      rw [integral_comp_mul_left w hi0, mul_one, integral_w hih hi', smul_eq_mul]
      unfold Q
      push_cast
      rw [add_sub_cancel_right, show 1 - ((i : ℝ)-1)*h = 1-i*h+h by ring,
        ← sub_div, F_step]
      field_simp
    _ = -F 1 h / 4 := by
      rw [sum_Icc_sub hN]
      simp [Q, h, F, hpos.ne']
      ring

/-- The Mellin moment of the sum over all multiples, including its lower endpoint. -/
theorem integral_W (hc : ContinuousOn W (Set.Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, W s) = -1/20 := by
  have hc' := continuousOn_primitive_interval_left (μ := volume) (a := 0) (b := 1)
    (f := W) (by rw [Set.uIcc_of_le zero_le_one]; exact hc.integrableOn_Icc)
  have ht : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝[Set.uIcc (0 : ℝ) 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Set.uIcc_of_le zero_le_one]
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one hn' |>.trans (by norm_num)⟩
  have hlim := (hc' 0 Set.left_mem_uIcc).tendsto.comp ht
  have hcont : Continuous (fun h : ℝ => -F 1 h / 4) := by unfold F; fun_prop
  have hlim' := hcont.continuousAt.tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq := tendsto_nhds_unique hlim (hlim'.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (integral_W_cut hn).symm))
  convert! heq using 1
  norm_num [F]

/-- Integrate the dilated weight against `log`, using continuity of `t log t` at zero. -/
theorem integral_w_log {z : ℝ} (hz : 0 < z) :
    (∫ t in (0 : ℝ)..z, w (t/z) * Real.log t) = -z/20 := by
  let g (t : ℝ) := (t * Real.log t) * (1 - t/z)^4 / 4 + z * (1 - t/z)^5 / 20
  have hg : Continuous g := by
    unfold g
    exact ((Real.continuous_mul_log.mul (by fun_prop)).div_const 4).add (by fun_prop)
  have hderiv : ∀ t ∈ Set.Ioo 0 z,
      HasDerivAt g (w (t/z) * Real.log t) t := by
    intro t ht
    have hd := ((hasDerivAt_id' t).div_const z).const_sub 1
    rw [w, ite_eq_left ((div_le_one hz).mpr ht.2.le)]
    convert! (((Real.hasDerivAt_mul_log ht.1.ne').mul (hd.pow 4)).div_const 4).add
      (((hd.pow 5).const_mul z).div_const 20) using 1
    simp only [Pi.pow_apply, Nat.reduceSub]
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => w (t/z) * Real.log t) volume 0 z :=
    intervalIntegrable_log'.continuousOn_mul (continuous_w.comp (by fun_prop)).continuousOn
  rw [integral_eq_sub_of_hasDerivAt_of_le hz.le hg.continuousOn hderiv hint]
  simp [g, hz.ne']
  ring

end Cancel
