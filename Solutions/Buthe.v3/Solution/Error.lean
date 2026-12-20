/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weight

noncomputable section
open Finset MeasureTheory Set

namespace Cancel

def err (z : ℝ) := (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, w (n / z) * Real.log n) -
    ∫ t in (0 : ℝ)..z, w (t / z) * Real.log t

private lemma w_deriv_lt_one {x : ℝ} (hx : x < 1) :
    HasDerivAt w ((1 - x) ^ 2 * (5 * x - 2)) x := by
  have h := ((((hasDerivAt_id' x).const_sub 1).pow 3).mul
    (((hasDerivAt_id' x).const_mul 5).const_sub 1)).div_const 4
  have hw : HasDerivAt (fun t : ℝ => (1 - t) ^ 3 * (1 - 5 * t) / 4)
      ((1 - x) ^ 2 * (5 * x - 2)) x := by
    convert! h using 1
    simp only [Pi.pow_apply]
    ring
  apply hw.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with t ht
  simp [w, le_of_lt ht]

private lemma w_decreases : AntitoneOn w (Set.Icc 0 0.4) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) continuous_w.continuousOn
    (f' := fun x => (1 - x) ^ 2 * (5 * x - 2))
  · intro x hx
    rw [interior_Icc] at hx
    exact (w_deriv_lt_one (by linarith [hx.2])).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hx.2])

private lemma w_increases : MonotoneOn w (Set.Icc 0.4 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) continuous_w.continuousOn
    (f' := fun x => (1 - x) ^ 2 * (5 * x - 2))
  · intro x hx
    rw [interior_Icc] at hx
    exact (w_deriv_lt_one hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (sq_nonneg _) (by linarith [hx.1])

-- Split at the minimum: w = up - down, with both coefficients increasing to .304.
private def up (s : ℝ) := 0.304 + w (max 0.4 s)
private def down (s : ℝ) := 0.25 - w (min 0.4 s)

private lemma split_w (s : ℝ) : w s = up s - down s := by
  have h : w 0.4 = -0.054 := by norm_num [w]
  unfold up down
  rcases le_total 0.4 s with hs | hs
  · rw [max_eq_right hs, min_eq_left hs, h]; ring
  · rw [max_eq_left hs, min_eq_right hs, h]; ring

private lemma up_mono : MonotoneOn up (Set.Icc 0 1) := by
  intro x hx y hy hxy
  apply add_le_add_right
  exact w_increases ⟨le_max_left .., max_le (by norm_num) hx.2⟩
    ⟨le_max_left .., max_le (by norm_num) hy.2⟩ (max_le_max le_rfl hxy)

private lemma down_mono : MonotoneOn down (Set.Icc 0 1) := by
  intro x hx y hy hxy
  apply sub_le_sub_left
  exact w_decreases ⟨le_min (by norm_num) hx.1, min_le_left ..⟩
    ⟨le_min (by norm_num) hy.1, min_le_left ..⟩ (min_le_min le_rfl hxy)

private lemma coeff_bounds {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 0 1))
    (h0 : 0 ≤ f 0) (h1 : f 1 = 0.304) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    0 ≤ f s ∧ f s ≤ 0.304 :=
  ⟨h0.trans (hf (left_mem_Icc.mpr zero_le_one) hs hs.1),
    (hf hs (right_mem_Icc.mpr zero_le_one) hs.2).trans_eq h1⟩

private lemma integrable_w_log (z a b : ℝ) :
    IntervalIntegrable (fun t => w (t / z) * Real.log t) volume a b :=
  intervalIntegral.intervalIntegrable_log'.continuousOn_mul
    (continuous_w.comp (show Continuous (fun t : ℝ => t / z) by fun_prop)).continuousOn

private lemma first_cell {z : ℝ} (hz : 1 ≤ z) :
    let I := ∫ t in (0 : ℝ)..1, w (t / z) * Real.log t
    (-0.304) ≤ I ∧ I ≤ 0.304 := by
  have hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, -0.304 ≤ w (t / z) ∧ w (t / z) ≤ 0.304 := by
    intro t ht
    have hs : t / z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 (by linarith), (div_le_one (by linarith : 0 < z)).mpr (ht.2.trans hz)⟩
    have hu := coeff_bounds up_mono (by norm_num [up, w]) (by norm_num [up, w]) hs
    have hd := coeff_bounds down_mono (by norm_num [down, w]) (by norm_num [down, w]) hs
    rw [split_w]
    constructor <;> linarith
  have hi := integrable_w_log z 0 1
  have hl := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegral.intervalIntegrable_log'.const_mul (0.304 : ℝ)) hi (fun t ht =>
      mul_le_mul_of_nonpos_right (hw t ht).2 (Real.log_nonpos ht.1 ht.2))
  have hr := intervalIntegral.integral_mono_on zero_le_one hi
    (intervalIntegral.intervalIntegrable_log'.const_mul (-0.304 : ℝ)) (fun t ht =>
      mul_le_mul_of_nonpos_right (hw t ht).1 (Real.log_nonpos ht.1 ht.2))
  rw [intervalIntegral.integral_const_mul, integral_log_from_zero] at hl hr
  simpa using And.intro hl hr

-- Freeze both factors after z, so their difference remains zero on the last cell.
private def piece (z : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  f (min t z / z) * Real.log (min t z)

private lemma piece_split {z : ℝ} (hz : 1 ≤ z) (t : ℝ) :
    w (t / z) * Real.log t = piece z up t - piece z down t := by
  unfold piece
  rw [← sub_mul, ← split_w]
  by_cases ht : t ≤ z
  · rw [min_eq_left ht]
  · have hz' : 0 < z := by linarith
    have h : ¬ t / z ≤ 1 := mt (div_le_one hz').mp ht
    rw [min_eq_right (le_of_not_ge ht), div_self hz'.ne']
    simp [w, h]

-- The integral lies between the left and right sums, which telescope to g N - g 1.
private lemma piece_estimate {z : ℝ} (hz : 1 ≤ z) {N : ℕ} (hN : z ≤ N)
    {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 0 1)) (h0 : 0 ≤ f 0) (h1 : f 1 = 0.304) :
    let g := piece z f
    let D := (∫ t in (1 : ℝ)..N, g t) - ∑ n ∈ Finset.Ico 1 N, g n
    IntervalIntegrable g volume 1 N ∧ 0 ≤ D ∧ D ≤ 0.304 * Real.log z := by
  let g := piece z f
  have hz' : 0 < z := by linarith
  have hs (x : ℝ) (hx : 1 ≤ x) : min x z / z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (le_min (by linarith) hz'.le) hz'.le, (div_le_one hz').mpr (min_le_right ..)⟩
  have hm : MonotoneOn g (Set.Icc 1 N) := by
    intro x hx y hy hxy
    have h := min_le_min hxy (le_refl z)
    exact mul_le_mul (hf (hs x hx.1) (hs y hy.1) (div_le_div_of_nonneg_right h hz'.le))
      (Real.log_le_log (lt_min (by linarith [hx.1]) hz') h)
      (Real.log_nonneg (le_min hx.1 hz)) (coeff_bounds hf h0 h1 (hs y hy.1)).1
  have hn : 1 ≤ N := by exact_mod_cast hz.trans hN
  have hm' : MonotoneOn g (Set.Icc ((1 : ℕ) : ℝ) N) := by simpa using hm
  have hl := hm'.sum_le_integral_Ico hn
  have hr := hm'.integral_le_sum_Ico hn
  have ht := Finset.sum_Ico_sub (fun n : ℕ => g n) hn
  rw [Finset.sum_sub_distrib] at ht
  rw [Nat.cast_one] at hl hr ht
  have ga : g 1 = 0 := by simp [g, piece, min_eq_left hz]
  have gb : g N = 0.304 * Real.log z := by
    simp [g, piece, min_eq_right hN, div_self hz'.ne', h1]
  refine ⟨MonotoneOn.intervalIntegrable ?_, sub_nonneg.mpr hl, ?_⟩
  · rw [Set.uIcc_of_le (hz.trans hN)]
    exact hm
  · change (∫ t in (1 : ℝ)..N, g t) - ∑ n ∈ Finset.Ico 1 N, g n ≤ 0.304 * Real.log z
    rw [ga, gb, sub_zero] at ht
    exact (sub_le_sub hr le_rfl).trans_eq ht

/-- Monotone decomposition saves the separate logarithm discretization error. -/
theorem err_abs_le {z : ℝ} (hz : 1 ≤ z) : |err z| ≤ 0.304 * (Real.log z + 1) := by
  let N := ⌊z⌋₊ + 1
  have hN : z ≤ (N : ℝ) := by simpa [N] using (Nat.lt_floor_add_one z).le
  obtain ⟨hui, hul, hur⟩ := piece_estimate hz hN up_mono (by norm_num [up, w])
    (by norm_num [up, w])
  obtain ⟨hdi, hdl, hdr⟩ := piece_estimate hz hN down_mono (by norm_num [down, w])
    (by norm_num [down, w])
  have hi := integrable_w_log z
  have ht : (∫ t in z..(N : ℝ), w (t / z) * Real.log t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le hN] at ht
    have h := (one_le_div (by linarith : 0 < z)).mpr ht.1
    rcases h.eq_or_lt with h | h
    · simp [← h, w]
    · simp [w, not_le.mpr h]
  have he : (∫ t in (1 : ℝ)..z, w (t / z) * Real.log t) =
      (∫ t in (1 : ℝ)..N, piece z up t) - ∫ t in (1 : ℝ)..N, piece z down t := by
    rw [← intervalIntegral.integral_sub hui hdi, ← add_zero (∫ t in (1 : ℝ)..z, _),
      ← ht, intervalIntegral.integral_add_adjacent_intervals (hi 1 z) (hi z N)]
    exact intervalIntegral.integral_congr (fun t _ => piece_split hz t)
  have hs : (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, w (n / z) * Real.log n) =
      (∑ n ∈ Finset.Ico 1 N, piece z up n) - ∑ n ∈ Finset.Ico 1 N, piece z down n := by
    rw [← Finset.sum_sub_distrib, show Finset.Ico 1 N = Finset.Icc 1 ⌊z⌋₊ from
      Finset.Ico_add_one_right_eq_Icc ..]
    exact Finset.sum_congr rfl (fun n _ => piece_split hz n)
  obtain ⟨hfl, hfr⟩ := first_cell hz
  unfold err
  rw [hs, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 z), he]
  -- Each sign actually costs at most 0.304 * (log z + 1).
  rw [abs_le]
  constructor <;> linarith

theorem err_bounds {z : ℝ} (hz : 1 ≤ z) : -0.56 * (Real.log z + 1) ≤ err z ∧
    err z ≤ 0.304 * Real.log z + 0.56 := by
  obtain ⟨hl, hu⟩ := abs_le.mp (err_abs_le hz)
  constructor <;> linarith [Real.log_nonneg hz]

end Cancel
