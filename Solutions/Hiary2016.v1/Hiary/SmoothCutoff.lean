/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quintic `C²` smooth cutoff window and Poisson summation formula

Defines the quintic smoothstep `smoothStep`, its derivatives `smoothStep'` and `smoothStep''`,
the product cutoff `cutoffWindow N M x = smoothStep (x - N) * smoothStep (M - x)`, and proves
`summable_oscMode` and `poisson_tail_sum` via `Real.tsum_eq_tsum_fourier` and two IBPs.
-/

open Complex Real MeasureTheory intervalIntegral
open scoped FourierTransform

namespace Hiary

/-! ### Quintic smoothstep and its derivatives -/

/-- Quintic `C²` smoothstep on `[0, 1]`. -/
noncomputable def smoothStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5

/-- First derivative of `smoothStep`. -/
noncomputable def smoothStep' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4

/-- Second derivative of `smoothStep`. -/
noncomputable def smoothStep'' (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 60 * u - 180 * u ^ 2 + 120 * u ^ 3

lemma smoothStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : smoothStep u = 0 := by
  simp [smoothStep, hu]

lemma smoothStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothStep u = 1 := by
  have h0 : ¬u ≤ 0 := by linarith
  simp [smoothStep, h0, hu]

lemma smoothStep_eq_poly {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    smoothStep u = 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 := by
  rcases eq_or_lt_of_le hu0 with rfl | h0
  · simp [smoothStep]
  · rcases eq_or_lt_of_le hu1 with rfl | h1
    · rw [smoothStep_of_one_le le_rfl]; norm_num
    · simp [smoothStep, not_le.mpr h0, not_le.mpr h1]

lemma smoothStep'_of_nonpos {u : ℝ} (hu : u ≤ 0) : smoothStep' u = 0 := by
  simp [smoothStep', hu]

lemma smoothStep'_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothStep' u = 0 := by
  have h0 : ¬u ≤ 0 := by linarith
  simp [smoothStep', h0, hu]

lemma smoothStep'_eq_poly {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    smoothStep' u = 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 := by
  rcases eq_or_lt_of_le hu0 with rfl | h0
  · simp [smoothStep']
  · rcases eq_or_lt_of_le hu1 with rfl | h1
    · rw [smoothStep'_of_one_le le_rfl]; norm_num
    · simp [smoothStep', not_le.mpr h0, not_le.mpr h1]

lemma smoothStep''_of_nonpos {u : ℝ} (hu : u ≤ 0) : smoothStep'' u = 0 := by
  simp [smoothStep'', hu]

lemma smoothStep''_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothStep'' u = 0 := by
  have h0 : ¬u ≤ 0 := by linarith
  simp [smoothStep'', h0, hu]

lemma smoothStep''_eq_poly {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    smoothStep'' u = 60 * u - 180 * u ^ 2 + 120 * u ^ 3 := by
  rcases eq_or_lt_of_le hu0 with rfl | h0
  · simp [smoothStep'']
  · rcases eq_or_lt_of_le hu1 with rfl | h1
    · rw [smoothStep''_of_one_le le_rfl]; norm_num
    · simp [smoothStep'', not_le.mpr h0, not_le.mpr h1]

lemma smoothStep'_nonneg (u : ℝ) : 0 ≤ smoothStep' u := by
  rcases le_or_gt u 0 with h0 | h0
  · simp [smoothStep'_of_nonpos h0]
  · rcases le_or_gt 1 u with h1 | h1
    · simp [smoothStep'_of_one_le h1]
    · rw [smoothStep'_eq_poly h0.le h1.le]
      have hfac : 30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4 = 30 * u ^ 2 * (1 - u) ^ 2 := by ring
      rw [hfac]
      positivity

lemma smoothStep_nonneg (u : ℝ) : 0 ≤ smoothStep u := by
  rcases le_or_gt u 0 with h0 | h0
  · simp [smoothStep_of_nonpos h0]
  · rcases le_or_gt 1 u with h1 | h1
    · simp [smoothStep_of_one_le h1]
    · rw [smoothStep_eq_poly h0.le h1.le]
      have hfac : 10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5 =
          u ^ 3 * (6 * (u - 1) ^ 2 + 3 * (1 - u) + 1) := by ring
      rw [hfac]
      have hu3 : 0 ≤ u ^ 3 := by positivity
      have hq : 0 ≤ 6 * (u - 1) ^ 2 + 3 * (1 - u) + 1 := by nlinarith [sq_nonneg (u - 1)]
      exact mul_nonneg hu3 hq

lemma smoothStep_le_one (u : ℝ) : smoothStep u ≤ 1 := by
  rcases le_or_gt u 0 with h0 | h0
  · simp [smoothStep_of_nonpos h0]
  · rcases le_or_gt 1 u with h1 | h1
    · simp [smoothStep_of_one_le h1]
    · rw [smoothStep_eq_poly h0.le h1.le]
      have hpoly : 1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5) =
          (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) := by ring
      have h1u : 0 ≤ (1 - u) ^ 3 := pow_nonneg (by linarith) 3
      have hq : 0 ≤ 1 + 3 * u + 6 * u ^ 2 := by positivity
      linarith [mul_nonneg h1u hq]

private lemma hasDerivAt_piecewise01 {f f' p p' : ℝ → ℝ} {c0 c2 : ℝ}
    (hf0 : ∀ u ≤ 0, f u = c0) (hf2 : ∀ u, 1 ≤ u → f u = c2)
    (hf1 : ∀ u, 0 ≤ u → u ≤ 1 → f u = p u)
    (hfp0 : ∀ u ≤ 0, f' u = 0) (hfp2 : ∀ u, 1 ≤ u → f' u = 0)
    (hfp1 : ∀ u, 0 ≤ u → u ≤ 1 → f' u = p' u)
    (hp : ∀ u, HasDerivAt p (p' u) u) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (u : ℝ) :
    HasDerivAt f (f' u) u := by
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · rw [hfp0 u hlt0.le]
    refine (hasDerivAt_const u c0).congr_of_eventuallyEq ?_
    filter_upwards [eventually_le_nhds hlt0] with x hx
    exact hf0 x hx
  · rw [hfp0 0 le_rfl]
    have w1 : HasDerivWithinAt f 0 (Set.Iic 0) 0 :=
      (hasDerivAt_const 0 c0).hasDerivWithinAt.congr (fun x hx => hf0 x hx) (hf0 0 le_rfl)
    have w2 : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
      have hd : HasDerivWithinAt p 0 (Set.Ici 0) 0 := by
        simpa [hp'0] using (hp 0).hasDerivWithinAt
      refine hd.congr_of_eventuallyEq ?_ (hf1 0 le_rfl zero_le_one)
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx0 hx1
      exact hf1 x hx0 hx1.le
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact w1.union w2
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · rw [hfp1 u hgt0.le hlt1.le]
      refine (hp u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
      exact hf1 x hx.1.le hx.2.le
    · rw [hfp2 1 le_rfl]
      have w1 : HasDerivWithinAt f 0 (Set.Iic 1) 1 := by
        have hd : HasDerivWithinAt p 0 (Set.Iic 1) 1 := by
          simpa [hp'1] using (hp 1).hasDerivWithinAt
        refine hd.congr_of_eventuallyEq ?_ (hf1 1 zero_le_one le_rfl)
        filter_upwards [eventually_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with x hx1 hx0
        exact hf1 x hx0.le hx1
      have w2 : HasDerivWithinAt f 0 (Set.Ici 1) 1 :=
        (hasDerivAt_const 1 c2).hasDerivWithinAt.congr (fun x hx => hf2 x hx) (hf2 1 le_rfl)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact w1.union w2
    · rw [hfp2 u hgt1.le]
      refine (hasDerivAt_const u c2).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ge_nhds hgt1] with x hx
      exact hf2 x hx

private lemma continuous_piecewise01 {f p : ℝ → ℝ}
    (hf0 : ∀ u ≤ 0, f u = 0) (hf2 : ∀ u, 1 ≤ u → f u = 0)
    (hf1 : ∀ u, 0 ≤ u → u ≤ 1 → f u = p u) (hp : Continuous p) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u 0 with hlt0 | rfl | hgt0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [eventually_le_nhds hlt0] with x hx
    exact (hf0 x hx).symm
  · have w1 : ContinuousWithinAt f (Set.Iic 0) 0 :=
      continuousWithinAt_const.congr (fun x hx => hf0 x hx) (hf0 0 le_rfl)
    have w2 : ContinuousWithinAt f (Set.Ici 0) 0 := by
      refine hp.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ (hf1 0 le_rfl zero_le_one)
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx0 hx1
      exact hf1 x hx0 hx1.le
    rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
    exact w1.union w2
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · refine hp.continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
      exact (hf1 x hx.1.le hx.2.le).symm
    · have w1 : ContinuousWithinAt f (Set.Iic 1) 1 := by
        refine hp.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
          (hf1 1 zero_le_one le_rfl)
        filter_upwards [eventually_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with x hx1 hx0
        exact hf1 x hx0.le hx1
      have w2 : ContinuousWithinAt f (Set.Ici 1) 1 :=
        continuousWithinAt_const.congr (fun x hx => hf2 x hx) (hf2 1 le_rfl)
      rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici]
      exact w1.union w2
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [eventually_ge_nhds hgt1] with x hx
      exact (hf2 x hx).symm

lemma hasDerivAt_smoothStep (u : ℝ) : HasDerivAt smoothStep (smoothStep' u) u := by
  refine hasDerivAt_piecewise01 (fun x hx => smoothStep_of_nonpos hx)
    (fun x hx => smoothStep_of_one_le hx) (fun x hx0 hx1 => smoothStep_eq_poly hx0 hx1)
    (fun x hx => smoothStep'_of_nonpos hx) (fun x hx => smoothStep'_of_one_le hx)
    (fun x hx0 hx1 => smoothStep'_eq_poly hx0 hx1)
    (fun x => by
      have h : HasDerivAt (fun y : ℝ => 10 * y ^ 3 - 15 * y ^ 4 + 6 * y ^ 5)
          (10 * ((3 : ℕ) * x ^ 2) - 15 * ((4 : ℕ) * x ^ 3) + 6 * ((5 : ℕ) * x ^ 4)) x :=
        (((hasDerivAt_pow 3 x).const_mul 10).sub
          ((hasDerivAt_pow 4 x).const_mul 15)).add ((hasDerivAt_pow 5 x).const_mul 6)
      convert h using 1
      push_cast
      ring)
    (by norm_num) (by norm_num) u

lemma hasDerivAt_smoothStep' (u : ℝ) : HasDerivAt smoothStep' (smoothStep'' u) u := by
  refine hasDerivAt_piecewise01 (fun x hx => smoothStep'_of_nonpos hx)
    (fun x hx => smoothStep'_of_one_le hx) (fun x hx0 hx1 => smoothStep'_eq_poly hx0 hx1)
    (fun x hx => smoothStep''_of_nonpos hx) (fun x hx => smoothStep''_of_one_le hx)
    (fun x hx0 hx1 => smoothStep''_eq_poly hx0 hx1)
    (fun x => by
      have h : HasDerivAt (fun y : ℝ => 30 * y ^ 2 - 60 * y ^ 3 + 30 * y ^ 4)
          (30 * ((2 : ℕ) * x ^ 1) - 60 * ((3 : ℕ) * x ^ 2) + 30 * ((4 : ℕ) * x ^ 3)) x :=
        (((hasDerivAt_pow 2 x).const_mul 30).sub
          ((hasDerivAt_pow 3 x).const_mul 60)).add ((hasDerivAt_pow 4 x).const_mul 30)
      convert h using 1
      push_cast
      ring)
    (by norm_num) (by norm_num) u

lemma continuous_smoothStep : Continuous smoothStep :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_smoothStep u).continuousAt

lemma continuous_smoothStep' : Continuous smoothStep' :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_smoothStep' u).continuousAt

lemma continuous_smoothStep'' : Continuous smoothStep'' :=
  continuous_piecewise01 (fun x hx => smoothStep''_of_nonpos hx)
    (fun x hx => smoothStep''_of_one_le hx) (fun x hx0 hx1 => smoothStep''_eq_poly hx0 hx1)
    (by continuity)

/-! ### Exact `[0, 1]` integrals of `smoothStep`, `smoothStep'`, and `smoothStep''` -/

lemma integral_smoothStep : ∫ u in (0 : ℝ)..1, smoothStep u = 1 / 2 := by
  have hQ : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 5 / 2 * x ^ 4 - 3 * x ^ 5 + x ^ 6) (smoothStep u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hd : HasDerivAt (fun x : ℝ => 5 / 2 * x ^ 4 - 3 * x ^ 5 + x ^ 6)
        ((5 / 2 : ℝ) * ((4 : ℕ) * u ^ 3) - 3 * ((5 : ℕ) * u ^ 4) + ((6 : ℕ) * u ^ 5)) u :=
      (((hasDerivAt_pow 4 u).const_mul (5 / 2 : ℝ)).sub
        ((hasDerivAt_pow 5 u).const_mul 3)).add (hasDerivAt_pow 6 u)
    rw [smoothStep_eq_poly hu.1 hu.2]
    convert hd using 1
    push_cast
    ring
  rw [integral_eq_sub_of_hasDerivAt hQ (continuous_smoothStep.intervalIntegrable 0 1)]
  norm_num

lemma integral_smoothStep' : ∫ u in (0 : ℝ)..1, smoothStep' u = 1 := by
  have hQ : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt smoothStep (smoothStep' u) u := fun u _ =>
    hasDerivAt_smoothStep u
  rw [integral_eq_sub_of_hasDerivAt hQ (continuous_smoothStep'.intervalIntegrable 0 1),
    smoothStep_of_one_le le_rfl, smoothStep_of_nonpos le_rfl, sub_zero]

lemma integral_smoothStep'_mul_self : ∫ u in (0 : ℝ)..1, smoothStep' u * u = 1 / 2 := by
  have hQ : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => 15 / 2 * x ^ 4 - 12 * x ^ 5 + 5 * x ^ 6) (smoothStep' u * u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hd : HasDerivAt (fun x : ℝ => 15 / 2 * x ^ 4 - 12 * x ^ 5 + 5 * x ^ 6)
        ((15 / 2 : ℝ) * ((4 : ℕ) * u ^ 3) - 12 * ((5 : ℕ) * u ^ 4) + 5 * ((6 : ℕ) * u ^ 5)) u :=
      (((hasDerivAt_pow 4 u).const_mul (15 / 2 : ℝ)).sub
        ((hasDerivAt_pow 5 u).const_mul 12)).add ((hasDerivAt_pow 6 u).const_mul 5)
    rw [smoothStep'_eq_poly hu.1 hu.2]
    convert hd using 1
    push_cast
    ring
  rw [integral_eq_sub_of_hasDerivAt hQ
    ((continuous_smoothStep'.mul continuous_id).intervalIntegrable 0 1)]
  norm_num

lemma integral_abs_smoothStep'' : ∫ u in (0 : ℝ)..1, |smoothStep'' u| = 15 / 4 := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (continuous_smoothStep''.abs.intervalIntegrable (μ := volume) 0 (1 / 2))
    (continuous_smoothStep''.abs.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
  have h1 : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), |smoothStep'' u| = 15 / 8 := by
    have hcongr : ∫ u in (0 : ℝ)..(1 / 2 : ℝ), |smoothStep'' u| =
        ∫ u in (0 : ℝ)..(1 / 2 : ℝ), smoothStep'' u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonneg]
      rw [smoothStep''_eq_poly hu.1 (by linarith [hu.2])]
      have hfac : 60 * u - 180 * u ^ 2 + 120 * u ^ 3 = 60 * u * (1 - u) * (1 - 2 * u) := by ring
      rw [hfac]
      have h1u : 0 ≤ 1 - u := by linarith [hu.2]
      have h2u : 0 ≤ 1 - 2 * u := by linarith [hu.2]
      exact mul_nonneg (mul_nonneg (by linarith [hu.1]) h1u) h2u
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_smoothStep' u) (continuous_smoothStep''.intervalIntegrable 0 (1 / 2))]
    rw [smoothStep'_eq_poly (by norm_num) (by norm_num), smoothStep'_of_nonpos le_rfl]
    norm_num
  have h2 : ∫ u in (1 / 2 : ℝ)..1, |smoothStep'' u| = 15 / 8 := by
    have hcongr : ∫ u in (1 / 2 : ℝ)..1, |smoothStep'' u| =
        ∫ u in (1 / 2 : ℝ)..1, -smoothStep'' u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonpos]
      rw [smoothStep''_eq_poly (by linarith [hu.1]) hu.2]
      have hfac : 60 * u - 180 * u ^ 2 + 120 * u ^ 3 = -(60 * u * (1 - u) * (2 * u - 1)) := by ring
      rw [hfac]
      have h1u : 0 ≤ 1 - u := by linarith [hu.2]
      have h2u : 0 ≤ 2 * u - 1 := by linarith [hu.1]
      linarith [mul_nonneg (mul_nonneg (by linarith [hu.1]) h1u) h2u]
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_smoothStep' u) (continuous_smoothStep''.intervalIntegrable (1 / 2) 1)]
    rw [smoothStep'_of_one_le le_rfl, smoothStep'_eq_poly (by norm_num) (by norm_num)]
    norm_num
  linarith

/-! ### Product cutoff window on `[N, M]` -/

/-- `C²` cutoff window on `[N, M]`, equal to `1` on `[N + 1, M - 1]` when `N + 2 ≤ M`. -/
noncomputable def cutoffWindow (N M : ℕ) (x : ℝ) : ℝ :=
  smoothStep (x - N) * smoothStep (M - x)

/-- First derivative of `cutoffWindow N M`. -/
noncomputable def cutoffWindow' (N M : ℕ) (x : ℝ) : ℝ :=
  smoothStep' (x - N) * smoothStep (M - x) - smoothStep (x - N) * smoothStep' (M - x)

/-- Second derivative of `cutoffWindow N M`. -/
noncomputable def cutoffWindow'' (N M : ℕ) (x : ℝ) : ℝ :=
  smoothStep'' (x - N) * smoothStep (M - x) - 2 * smoothStep' (x - N) * smoothStep' (M - x) +
    smoothStep (x - N) * smoothStep'' (M - x)

lemma hasDerivAt_cutoffWindow (N M : ℕ) (x : ℝ) :
    HasDerivAt (cutoffWindow N M) (cutoffWindow' N M x) x := by
  have h1 : HasDerivAt (fun y : ℝ => smoothStep (y - N)) (smoothStep' (x - N) * 1) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_smoothStep (x - N)).comp x ((hasDerivAt_id' x).sub_const (N : ℝ))
  have h2 : HasDerivAt (fun y : ℝ => smoothStep (M - y)) (smoothStep' (M - x) * (-1)) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_smoothStep (M - x)).comp x ((hasDerivAt_id' x).const_sub (M : ℝ))
  unfold cutoffWindow
  exact (h1.mul h2).congr_deriv (by unfold cutoffWindow'; ring)

lemma hasDerivAt_cutoffWindow' (N M : ℕ) (x : ℝ) :
    HasDerivAt (cutoffWindow' N M) (cutoffWindow'' N M x) x := by
  have h1 : HasDerivAt (fun y : ℝ => smoothStep' (y - N)) (smoothStep'' (x - N) * 1) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_smoothStep' (x - N)).comp x ((hasDerivAt_id' x).sub_const (N : ℝ))
  have h2 : HasDerivAt (fun y : ℝ => smoothStep (M - y)) (smoothStep' (M - x) * (-1)) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_smoothStep (M - x)).comp x ((hasDerivAt_id' x).const_sub (M : ℝ))
  have h3 : HasDerivAt (fun y : ℝ => smoothStep (y - N)) (smoothStep' (x - N) * 1) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_smoothStep (x - N)).comp x ((hasDerivAt_id' x).sub_const (N : ℝ))
  have h4 : HasDerivAt (fun y : ℝ => smoothStep' (M - y)) (smoothStep'' (M - x) * (-1)) x := by
    simpa only [Function.comp_def] using
      (hasDerivAt_smoothStep' (M - x)).comp x ((hasDerivAt_id' x).const_sub (M : ℝ))
  unfold cutoffWindow'
  exact ((h1.mul h2).sub (h3.mul h4)).congr_deriv (by unfold cutoffWindow''; ring)

lemma continuous_cutoffWindow (N M : ℕ) : Continuous (cutoffWindow N M) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cutoffWindow N M x).continuousAt

lemma continuous_cutoffWindow' (N M : ℕ) : Continuous (cutoffWindow' N M) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cutoffWindow' N M x).continuousAt

lemma continuous_cutoffWindow'' (N M : ℕ) : Continuous (cutoffWindow'' N M) := by
  have h1 : Continuous (fun x : ℝ => smoothStep'' (x - N)) :=
    continuous_smoothStep''.comp (continuous_id.sub continuous_const)
  have h2 : Continuous (fun x : ℝ => smoothStep (M - x)) :=
    continuous_smoothStep.comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun x : ℝ => smoothStep' (x - N)) :=
    continuous_smoothStep'.comp (continuous_id.sub continuous_const)
  have h4 : Continuous (fun x : ℝ => smoothStep' (M - x)) :=
    continuous_smoothStep'.comp (continuous_const.sub continuous_id)
  have h5 : Continuous (fun x : ℝ => smoothStep (x - N)) :=
    continuous_smoothStep.comp (continuous_id.sub continuous_const)
  have h6 : Continuous (fun x : ℝ => smoothStep'' (M - x)) :=
    continuous_smoothStep''.comp (continuous_const.sub continuous_id)
  exact ((h1.mul h2).sub ((continuous_const.mul h3).mul h4)).add (h5.mul h6)

lemma cutoffWindow_nonneg (N M : ℕ) (x : ℝ) : 0 ≤ cutoffWindow N M x :=
  mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _)

lemma cutoffWindow_le_one (N M : ℕ) (x : ℝ) : cutoffWindow N M x ≤ 1 := by
  unfold cutoffWindow
  exact (mul_le_mul_of_nonneg_right (smoothStep_le_one _) (smoothStep_nonneg _)).trans
    (by simpa using smoothStep_le_one _)

lemma cutoffWindow_eq_zero_of_le {N M : ℕ} {x : ℝ} (hx : x ≤ N) :
    cutoffWindow N M x = 0 := by
  simp [cutoffWindow, smoothStep_of_nonpos (by linarith : x - N ≤ 0)]

lemma cutoffWindow_eq_zero_of_ge {N M : ℕ} {x : ℝ} (hx : (M : ℝ) ≤ x) :
    cutoffWindow N M x = 0 := by
  simp [cutoffWindow, smoothStep_of_nonpos (by linarith : (M : ℝ) - x ≤ 0)]

lemma cutoffWindow'_eq_zero_of_le {N M : ℕ} {x : ℝ} (hx : x ≤ N) :
    cutoffWindow' N M x = 0 := by
  simp [cutoffWindow', smoothStep_of_nonpos (by linarith : x - N ≤ 0),
    smoothStep'_of_nonpos (by linarith : x - N ≤ 0)]

lemma cutoffWindow'_eq_zero_of_ge {N M : ℕ} {x : ℝ} (hx : (M : ℝ) ≤ x) :
    cutoffWindow' N M x = 0 := by
  simp [cutoffWindow', smoothStep_of_nonpos (by linarith : (M : ℝ) - x ≤ 0),
    smoothStep'_of_nonpos (by linarith : (M : ℝ) - x ≤ 0)]

lemma cutoffWindow_eq_left {N M : ℕ} (hNM : N + 2 ≤ M) {x : ℝ} (hx : x ≤ (N : ℝ) + 1) :
    cutoffWindow N M x = smoothStep (x - N) := by
  have hMx : 1 ≤ (M : ℝ) - x := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  simp [cutoffWindow, smoothStep_of_one_le hMx]

lemma cutoffWindow_eq_right {N M : ℕ} (hNM : N + 2 ≤ M) {x : ℝ} (hx : (M : ℝ) - 1 ≤ x) :
    cutoffWindow N M x = smoothStep (M - x) := by
  have hxN : 1 ≤ x - N := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  simp [cutoffWindow, smoothStep_of_one_le hxN]

lemma cutoffWindow_eq_one {N M : ℕ} (_hNM : N + 2 ≤ M) {x : ℝ}
    (hx1 : (N : ℝ) + 1 ≤ x) (hx2 : x ≤ (M : ℝ) - 1) :
    cutoffWindow N M x = 1 := by
  have hxN : 1 ≤ x - N := by linarith
  have hMx : 1 ≤ (M : ℝ) - x := by linarith
  simp [cutoffWindow, smoothStep_of_one_le hxN, smoothStep_of_one_le hMx]

lemma cutoffWindow'_eq_left {N M : ℕ} (hNM : N + 2 ≤ M) {x : ℝ} (hx : x ≤ (N : ℝ) + 1) :
    cutoffWindow' N M x = smoothStep' (x - N) := by
  have hMx : 1 ≤ (M : ℝ) - x := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  simp [cutoffWindow', smoothStep_of_one_le hMx, smoothStep'_of_one_le hMx]

lemma cutoffWindow'_eq_right {N M : ℕ} (hNM : N + 2 ≤ M) {x : ℝ} (hx : (M : ℝ) - 1 ≤ x) :
    cutoffWindow' N M x = -smoothStep' (M - x) := by
  have hxN : 1 ≤ x - N := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  simp [cutoffWindow', smoothStep_of_one_le hxN, smoothStep'_of_one_le hxN]

lemma cutoffWindow'_eq_zero_mid {N M : ℕ} (_hNM : N + 2 ≤ M) {x : ℝ}
    (hx1 : (N : ℝ) + 1 ≤ x) (hx2 : x ≤ (M : ℝ) - 1) :
    cutoffWindow' N M x = 0 := by
  have hxN : 1 ≤ x - N := by linarith
  have hMx : 1 ≤ (M : ℝ) - x := by linarith
  simp [cutoffWindow', smoothStep'_of_one_le hxN, smoothStep'_of_one_le hMx]

lemma cutoffWindow''_eq_left {N M : ℕ} (hNM : N + 2 ≤ M) {x : ℝ} (hx : x ≤ (N : ℝ) + 1) :
    cutoffWindow'' N M x = smoothStep'' (x - N) := by
  have hMx : 1 ≤ (M : ℝ) - x := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  simp [cutoffWindow'', smoothStep_of_one_le hMx, smoothStep'_of_one_le hMx,
    smoothStep''_of_one_le hMx]

lemma cutoffWindow''_eq_right {N M : ℕ} (hNM : N + 2 ≤ M) {x : ℝ} (hx : (M : ℝ) - 1 ≤ x) :
    cutoffWindow'' N M x = smoothStep'' (M - x) := by
  have hxN : 1 ≤ x - N := by
    have : (N : ℝ) + 2 ≤ M := by exact_mod_cast hNM
    linarith
  simp [cutoffWindow'', smoothStep_of_one_le hxN, smoothStep'_of_one_le hxN,
    smoothStep''_of_one_le hxN]

lemma cutoffWindow''_eq_zero_mid {N M : ℕ} (_hNM : N + 2 ≤ M) {x : ℝ}
    (hx1 : (N : ℝ) + 1 ≤ x) (hx2 : x ≤ (M : ℝ) - 1) :
    cutoffWindow'' N M x = 0 := by
  have hxN : 1 ≤ x - N := by linarith
  have hMx : 1 ≤ (M : ℝ) - x := by linarith
  simp [cutoffWindow'', smoothStep'_of_one_le hxN, smoothStep'_of_one_le hMx,
    smoothStep''_of_one_le hxN, smoothStep''_of_one_le hMx]

lemma integral_abs_cutoffWindow'_left {N M : ℕ} (hNM : N + 2 ≤ M) :
    ∫ x in (N : ℝ)..((N : ℝ) + 1), |cutoffWindow' N M x| = 1 := by
  have hcongr : ∫ x in (N : ℝ)..((N : ℝ) + 1), |cutoffWindow' N M x| =
      ∫ x in (N : ℝ)..((N : ℝ) + 1), smoothStep' (x - N) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [cutoffWindow'_eq_left hNM hx.2, abs_of_nonneg (smoothStep'_nonneg _)]
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => smoothStep' u) (N : ℝ)]
  simpa using integral_smoothStep'

lemma integral_abs_cutoffWindow'_right {N M : ℕ} (hNM : N + 2 ≤ M) :
    ∫ x in ((M : ℝ) - 1)..(M : ℝ), |cutoffWindow' N M x| = 1 := by
  have hcongr : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |cutoffWindow' N M x| =
      ∫ x in ((M : ℝ) - 1)..(M : ℝ), smoothStep' (M - x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [cutoffWindow'_eq_right hNM hx.1, abs_neg, abs_of_nonneg (smoothStep'_nonneg _)]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u => smoothStep' u) (M : ℝ)]
  simpa using integral_smoothStep'

lemma integral_abs_cutoffWindow''_left {N M : ℕ} (hNM : N + 2 ≤ M) :
    ∫ x in (N : ℝ)..((N : ℝ) + 1), |cutoffWindow'' N M x| = 15 / 4 := by
  have hcongr : ∫ x in (N : ℝ)..((N : ℝ) + 1), |cutoffWindow'' N M x| =
      ∫ x in (N : ℝ)..((N : ℝ) + 1), |smoothStep'' (x - N)| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [cutoffWindow''_eq_left hNM hx.2]
  rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => |smoothStep'' u|) (N : ℝ)]
  simpa using integral_abs_smoothStep''

lemma integral_abs_cutoffWindow''_right {N M : ℕ} (hNM : N + 2 ≤ M) :
    ∫ x in ((M : ℝ) - 1)..(M : ℝ), |cutoffWindow'' N M x| = 15 / 4 := by
  have hcongr : ∫ x in ((M : ℝ) - 1)..(M : ℝ), |cutoffWindow'' N M x| =
      ∫ x in ((M : ℝ) - 1)..(M : ℝ), |smoothStep'' (M - x)| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [cutoffWindow''_eq_right hNM hx.1]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u => |smoothStep'' u|) (M : ℝ)]
  simpa using integral_abs_smoothStep''

/-! ### Oscillatory modes and Poisson summation formula -/

/-- `k`-th Fourier mode of the smooth-cutoff Dirichlet summand on `[N, M]`. -/
noncomputable def oscMode (t : ℝ) (N M : ℕ) (k : ℤ) : ℂ :=
  ∫ x in (N : ℝ)..(M : ℝ),
    ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x))

private noncomputable def cutoffSummand (t : ℝ) (N M : ℕ) (x : ℝ) : ℂ :=
  ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I))

private lemma cutoffSummand_eq_zero_of_le {t : ℝ} {N M : ℕ} {x : ℝ} (hx : x ≤ N) :
    cutoffSummand t N M x = 0 := by
  simp [cutoffSummand, cutoffWindow_eq_zero_of_le hx]

private lemma cutoffSummand_eq_zero_of_ge {t : ℝ} {N M : ℕ} {x : ℝ} (hx : (M : ℝ) ≤ x) :
    cutoffSummand t N M x = 0 := by
  simp [cutoffSummand, cutoffWindow_eq_zero_of_ge hx]

private lemma continuous_cutoffSummand (t : ℝ) {N M : ℕ} (hN : 1 ≤ N) :
    Continuous (cutoffSummand t N M) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x (1 : ℝ) with hx | hx
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [eventually_lt_nhds hx] with y hy
    have hyN : y ≤ N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    exact (cutoffSummand_eq_zero_of_le hyN).symm
  · have hx0 : (0 : ℝ) < x := by linarith
    have hs : -(1 / 2 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hc1 : ContinuousAt (fun y : ℝ => ((cutoffWindow N M y : ℝ) : ℂ)) x :=
      (Complex.continuous_ofReal.comp (continuous_cutoffWindow N M)).continuousAt
    have hc2 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) x :=
      (hasDerivAt_ofReal_cpow_const hx0.ne' hs).continuousAt
    exact hc1.mul hc2

private lemma cexp_cutoff_eq {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (k : ℤ) {x : ℝ}
    (hx : (N : ℝ) ≤ x) :
    Complex.exp (↑(-2 * Real.pi * x * ((-k : ℤ) : ℝ)) * Complex.I) * cutoffSummand t N M x =
      ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x)) := by
  have hx_pos : 0 < x := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hcpow2 : (x : ℂ) ^ (-(t : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (-(t * Real.log x))) := by
    rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx_pos.le]
    congr 1
    ring
  have hcpow : (x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      (x : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (Complex.I * (-(t * Real.log x))) := by
    rw [show -(1 / 2 : ℂ) - (t : ℂ) * Complex.I =
        -(1 / 2 : ℂ) + (-(t : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ hx0, hcpow2]
  dsimp [cutoffSummand]
  rw [hcpow]
  have hexp : Complex.exp (↑(-2 * Real.pi * x * ((-k : ℤ) : ℝ)) * Complex.I) *
      Complex.exp (Complex.I * (-(t * Real.log x))) =
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * x - t * Real.log x)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (↑(-2 * Real.pi * x * ((-k : ℤ) : ℝ)) * Complex.I) *
        (((cutoffWindow N M x : ℝ) : ℂ) *
          ((x : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (Complex.I * (-(t * Real.log x)))))
      = ((cutoffWindow N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ))) *
          (Complex.exp (↑(-2 * Real.pi * x * ((-k : ℤ) : ℝ)) * Complex.I) *
            Complex.exp (Complex.I * (-(t * Real.log x)))) := by ring
    _ = _ := by rw [hexp]; push_cast; rfl

private lemma fourier_cutoffSummand_eq {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M)
    (k : ℤ) :
    𝓕 (cutoffSummand t N M) (-k) = oscMode t N M k := by
  rw [fourier_real_eq_integral_exp_smul]
  have hNM_le : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (N : ℝ) (M : ℝ) →
      Complex.exp (↑(-2 * Real.pi * x * -(k : ℝ)) * Complex.I) •
        cutoffSummand t N M x = 0 := fun x hx => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h1 | h2
    · simp [cutoffSummand_eq_zero_of_le h1]
    · simp [cutoffSummand_eq_zero_of_ge h2.le]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le hNM_le]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le hNM_le] at hx
  rw [smul_eq_mul]
  simpa using cexp_cutoff_eq hN k hx.1

private noncomputable def cutoffSummand' (t : ℝ) (N M : ℕ) (x : ℝ) : ℂ :=
  ((cutoffWindow' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) +
    ((cutoffWindow N M x : ℝ) : ℂ) *
      ((-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I - 1)))

private noncomputable def cutoffSummand'' (t : ℝ) (N M : ℕ) (x : ℝ) : ℂ :=
  ((cutoffWindow'' N M x : ℝ) : ℂ) * ((x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) +
    2 * ((cutoffWindow' N M x : ℝ) : ℂ) *
      ((-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I - 1))) +
    ((cutoffWindow N M x : ℝ) : ℂ) *
      ((-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I - 1) *
        ((x : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I - 2)))

private lemma summable_fourier_cutoffSummand {t : ℝ} {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M) :
    Summable (fun k : ℤ => 𝓕 (cutoffSummand t N M) k) := by
  have hNM_le : (N : ℝ) ≤ M := by exact_mod_cast (by omega : N ≤ M)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let s₀ : ℂ := -(1 / 2 : ℂ) - (t : ℂ) * Complex.I
  have hs₀ : s₀ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s₀] at this
  have hs₁ : s₀ - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
  have hd1 : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ),
      HasDerivAt (cutoffSummand t N M) (cutoffSummand' t N M x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hw := (hasDerivAt_cutoffWindow N M x).ofReal_comp
    have hp := hasDerivAt_ofReal_cpow_const hx0.ne' hs₀
    unfold cutoffSummand cutoffSummand'
    dsimp only [s₀] at hp
    exact hw.mul hp
  have hd2 : ∀ x ∈ Set.Icc (N : ℝ) (M : ℝ),
      HasDerivAt (cutoffSummand' t N M) (cutoffSummand'' t N M x) x := fun x hx => by
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hw := (hasDerivAt_cutoffWindow N M x).ofReal_comp
    have hw' := (hasDerivAt_cutoffWindow' N M x).ofReal_comp
    have hp := hasDerivAt_ofReal_cpow_const hx0.ne' hs₀
    have hp1 := (hasDerivAt_ofReal_cpow_const hx0.ne' hs₁).const_mul s₀
    unfold cutoffSummand' cutoffSummand''
    dsimp only [s₀] at hp hp1
    refine ((hw'.mul hp).add (hw.mul hp1)).congr_deriv ?_
    rw [show (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I - 1 - 1) =
      -(1 / 2 : ℂ) - (t : ℂ) * Complex.I - 2 by ring]
    ring
  have hc0 : ContinuousOn (cutoffSummand t N M) (Set.Icc (N : ℝ) (M : ℝ)) :=
    (continuous_cutoffSummand t hN).continuousOn
  have hc1 : ContinuousOn (cutoffSummand' t N M) (Set.Icc (N : ℝ) (M : ℝ)) := fun x hx =>
    (hd2 x hx).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (cutoffSummand'' t N M) (Set.Icc (N : ℝ) (M : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hN_pos hx.1
    have hs₂ : s₀ - 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s₀] at this; norm_num at this
    have hc_w'' : ContinuousAt (fun y : ℝ => ((cutoffWindow'' N M y : ℝ) : ℂ)) x :=
      (Complex.continuous_ofReal.comp (continuous_cutoffWindow'' N M)).continuousAt
    have hc_w' : ContinuousAt (fun y : ℝ => ((cutoffWindow' N M y : ℝ) : ℂ)) x :=
      (Complex.continuous_ofReal.comp (continuous_cutoffWindow' N M)).continuousAt
    have hc_w : ContinuousAt (fun y : ℝ => ((cutoffWindow N M y : ℝ) : ℂ)) x :=
      (Complex.continuous_ofReal.comp (continuous_cutoffWindow N M)).continuousAt
    have hc_p0 := (hasDerivAt_ofReal_cpow_const hx0.ne' hs₀).continuousAt
    have hc_p1 := (hasDerivAt_ofReal_cpow_const hx0.ne' hs₁).continuousAt
    have hc_p2 := (hasDerivAt_ofReal_cpow_const hx0.ne' hs₂).continuousAt
    refine (((hc_w''.mul hc_p0).add ((continuousAt_const.mul hc_w').mul
      (continuousAt_const.mul hc_p1))).add
      (hc_w.mul (continuousAt_const.mul hc_p2))).continuousWithinAt
  let B : ℝ := ∫ x in (N : ℝ)..(M : ℝ), ‖cutoffSummand'' t N M x‖
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hNM_le fun x _ => norm_nonneg _
  have hbound : ∀ k : ℤ, k ≠ 0 →
      ‖𝓕 (cutoffSummand t N M) k‖ ≤ B / (2 * Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2) := by
    intro k hk
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    let c : ℂ := -2 * Real.pi * (k : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hk_ne) Complex.I_ne_zero
    have hF_eq : 𝓕 (cutoffSummand t N M) k =
        ∫ x in (N : ℝ)..(M : ℝ), cutoffSummand t N M x * Complex.exp (c * x) := by
      rw [fourier_real_eq_integral_exp_smul]
      have hsupp : ∀ x : ℝ, x ∉ Set.Ioc (N : ℝ) (M : ℝ) →
          Complex.exp (↑(-2 * Real.pi * x * (k : ℝ)) * Complex.I) •
            cutoffSummand t N M x = 0 := fun x hx => by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with h1 | h2
        · simp [cutoffSummand_eq_zero_of_le h1]
        · simp [cutoffSummand_eq_zero_of_ge h2.le]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
        ← intervalIntegral.integral_of_le hNM_le]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [smul_eq_mul, mul_comm]
      congr 2
      dsimp [c]
      push_cast
      ring
    have he1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c)
        (Complex.exp (c * x)) x := fun x => by
      have hd : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x :=
        ((Complex.ofRealCLM.hasDerivAt).const_mul c)
      have h1 : HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c)
          (Complex.exp (c * x) * (c * 1) / c) x := (hd.cexp).div_const c
      rw [mul_one, mul_div_cancel_right₀ _ hc_ne] at h1
      exact h1
    have he2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c ^ 2)
        (Complex.exp (c * x) / c) x := fun x => by
      have hd : HasDerivAt (fun y : ℝ => c * (y : ℂ)) (c * 1) x :=
        ((Complex.ofRealCLM.hasDerivAt).const_mul c)
      have h1 : HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c ^ 2)
          (Complex.exp (c * x) * (c * 1) / c ^ 2) x := (hd.cexp).div_const (c ^ 2)
      have hderiv : Complex.exp (c * x) * (c * 1) / c ^ 2 = Complex.exp (c * x) / c := by
        rw [mul_one, sq, mul_div_mul_right _ _ hc_ne]
      exact hderiv ▸ h1
    have hcont_e1 : Continuous (fun y : ℝ => Complex.exp (c * y) / c) :=
      continuous_iff_continuousAt.mpr fun x => (he1 x).continuousAt
    have hcont_e2 : Continuous (fun y : ℝ => Complex.exp (c * y) / c ^ 2) :=
      continuous_iff_continuousAt.mpr fun x => (he2 x).continuousAt
    have hcont_e0 : Continuous (fun y : ℝ => Complex.exp (c * y)) := by continuity
    have hint1 : IntervalIntegrable (cutoffSummand' t N M) volume (N : ℝ) (M : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        (hc1.integrableOn_Icc)
    have hint2 : IntervalIntegrable (cutoffSummand'' t N M) volume (N : ℝ) (M : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2
        (hc2.integrableOn_Icc)
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rwa [Set.uIcc_of_le hNM_le]) (hcont_e1.continuousOn)
      (fun x hx => hd1 x (Set.Ioo_subset_Icc_self (by simpa [hNM_le] using hx)))
      (fun x _ => he1 x) hint1 (hcont_e0.intervalIntegrable _ _)
    have huN : cutoffSummand t N M N = 0 := cutoffSummand_eq_zero_of_le le_rfl
    have huM : cutoffSummand t N M M = 0 := cutoffSummand_eq_zero_of_ge le_rfl
    rw [huN, huM, zero_mul, zero_mul, sub_self, zero_sub] at hibp1
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rwa [Set.uIcc_of_le hNM_le]) (hcont_e2.continuousOn)
      (fun x hx => hd2 x (Set.Ioo_subset_Icc_self (by simpa [hNM_le] using hx)))
      (fun x _ => he2 x) hint2 (hcont_e1.intervalIntegrable _ _)
    have hu'N : cutoffSummand' t N M N = 0 := by
      simp [cutoffSummand', cutoffWindow_eq_zero_of_le le_rfl,
        cutoffWindow'_eq_zero_of_le le_rfl]
    have hu'M : cutoffSummand' t N M M = 0 := by
      simp [cutoffSummand', cutoffWindow_eq_zero_of_ge le_rfl,
        cutoffWindow'_eq_zero_of_ge le_rfl]
    rw [hu'N, hu'M, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
    rw [hF_eq, hibp1, norm_neg, hibp2, norm_neg]
    have hc_norm : ‖c ^ 2‖ = (2 * Real.pi) ^ 2 * (k : ℝ) ^ 2 := by
      rw [norm_pow]
      have hcn : ‖c‖ = 2 * Real.pi * |(k : ℝ)| := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, Complex.norm_I, mul_one]
      rw [hcn, mul_pow, sq_abs]
    have hnorm_le : ‖∫ x in (N : ℝ)..(M : ℝ),
        cutoffSummand'' t N M x * (Complex.exp (c * x) / c ^ 2)‖ ≤
        B / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hNM_le
        ((hc2.mul (hcont_e2.continuousOn)).norm.integrableOn_Icc |>
          (intervalIntegrable_iff_integrableOn_Icc_of_le hNM_le).2)
        ((hint2.norm.div_const ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2)))
        fun x _ => by
          rw [Pi.mul_apply, norm_mul, norm_div, Complex.norm_exp, show (c * (x : ℂ)).re = 0 by
            dsimp [c]; simp [Complex.mul_re]]
          simp only [Real.exp_zero, one_div, hc_norm]
          rw [← div_eq_mul_inv]
      have hdiv : ∫ x in (N : ℝ)..(M : ℝ),
          ‖cutoffSummand'' t N M x‖ / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2) =
          B / ((2 * Real.pi) ^ 2 * (k : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_div]
      exact (intervalIntegral.norm_integral_le_integral_norm hNM_le).trans (hmono.trans_eq hdiv)
    refine hnorm_le.trans_eq ?_
    ring
  have hsum_ref : Summable (fun k : ℤ => B / (2 * Real.pi) ^ 2 * (1 / (k : ℝ) ^ 2)) :=
    (summable_one_div_int_pow.mpr one_lt_two).mul_left _
  have hsum_zero : Summable (fun k : ℤ => if k = 0 then ‖𝓕 (cutoffSummand t N M) 0‖ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun k hk => by
      have hk0 : k ≠ 0 := by simpa [Finset.mem_singleton] using hk
      simp [hk0]
  have hcmp : Summable (fun k : ℤ => ‖𝓕 (cutoffSummand t N M) k‖) := by
    refine (hsum_ref.add hsum_zero).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    by_cases hk : k = 0
    · subst hk
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        div_zero, mul_zero, ↓reduceIte, zero_add, le_refl]
    · simp only [hk, ↓reduceIte, add_zero]
      exact hbound k hk
  exact hcmp.of_norm

theorem summable_oscMode {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M) :
    Summable (oscMode t N M) := by
  have _ := ht
  have hsum := (summable_fourier_cutoffSummand (t := t) hN hNM).comp_injective neg_injective
  refine hsum.congr fun k => ?_
  simpa using fourier_cutoffSummand_eq (t := t) hN hNM k

theorem poisson_tail_sum {t : ℝ} (ht : 0 < t) {N M : ℕ} (hN : 1 ≤ N) (hNM : N + 2 ≤ M) :
    ∑ n ∈ Finset.Icc (N + 1) (M - 1), (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      ∑' k : ℤ, oscMode t N M k := by
  have _ := ht
  let f : C(ℝ, ℂ) := ⟨cutoffSummand t N M, continuous_cutoffSummand t hN⟩
  have h_norm : ∀ K : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(f.comp <| ContinuousMap.addRight n).restrict K‖ := by
    intro K
    rcases Set.eq_empty_or_nonempty (K : Set ℝ) with hEmp | ⟨x₀, hx₀⟩
    · have hz : ∀ n : ℤ, ‖(f.comp <| ContinuousMap.addRight n).restrict K‖ = 0 := fun n => by
        rw [norm_eq_zero]
        ext ⟨x, hx⟩
        rw [hEmp] at hx
        exact absurd hx (Set.notMem_empty x)
      simp [hz]
    · obtain ⟨b, hb⟩ := K.isCompact.bddAbove
      obtain ⟨a, ha⟩ := K.isCompact.bddBelow
      let lo : ℤ := Int.floor ((N : ℝ) - b) - 1
      let hi : ℤ := Int.ceil ((M : ℝ) - a) + 1
      refine summable_of_ne_finset_zero (s := Finset.Icc lo hi) fun n hn => ?_
      rw [Finset.mem_Icc, not_and_or, not_le] at hn
      rw [norm_eq_zero]
      ext ⟨x, hx⟩
      simp only [ContinuousMap.restrict_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_addRight, ContinuousMap.zero_apply]
      rcases hn with hlt | hgt
      · have hle : x + (n : ℝ) ≤ (N : ℝ) := by
          have h1 : x ≤ b := hb hx
          have h2 : (n : ℝ) ≤ lo := by exact_mod_cast hlt.le
          have h3 : (lo : ℝ) ≤ (N : ℝ) - b - 1 := by
            have := Int.floor_le ((N : ℝ) - b)
            dsimp [lo]; push_cast; linarith
          linarith
        exact cutoffSummand_eq_zero_of_le hle
      · have hge : (M : ℝ) ≤ x + (n : ℝ) := by
          have h1 : a ≤ x := ha hx
          have h2 : (hi : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_not_ge hgt)
          have h3 : (M : ℝ) - a + 1 ≤ (hi : ℝ) := by
            have := Int.le_ceil ((M : ℝ) - a)
            dsimp [hi]; push_cast; linarith
          linarith
        exact cutoffSummand_eq_zero_of_ge hge
  have hpoi := Real.tsum_eq_tsum_fourier h_norm (summable_fourier_cutoffSummand hN hNM) 0
  have hlhs : (∑' n : ℤ, f (0 + n)) =
      ∑ n ∈ Finset.Icc (N + 1) (M - 1), (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
    have hfin : ∑' n : ℤ, f (0 + n) =
        ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((M : ℤ) - 1), f (0 + n) := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_Icc, not_and_or, not_le] at hn
      simp only [f, ContinuousMap.coe_mk, zero_add]
      rcases hn with h1 | h2
      · exact cutoffSummand_eq_zero_of_le (by exact_mod_cast (by omega : n ≤ N))
      · exact cutoffSummand_eq_zero_of_ge (by exact_mod_cast (by omega : (M : ℤ) ≤ n))
    rw [hfin]
    have hbij : ∑ n ∈ Finset.Icc ((N : ℤ) + 1) ((M : ℤ) - 1), f (0 + n) =
        ∑ n ∈ Finset.Icc (N + 1) (M - 1), f (0 + (n : ℤ)) := by
      refine Finset.sum_nbij (fun n : ℕ => (n : ℤ)) ?_ ?_ ?_ ?_ |>.symm
      · intro n hn
        rw [Finset.mem_Icc] at hn ⊢
        omega
      · intro a _ b _ h; exact Int.natCast_inj.mp h
      · intro z hz
        rw [Finset.mem_coe, Finset.mem_Icc] at hz
        refine ⟨z.toNat, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Icc]; omega
        · exact Int.toNat_of_nonneg (by omega)
      · intro _ _; rfl
    rw [hbij]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    simp only [f, ContinuousMap.coe_mk, zero_add, cutoffSummand, Int.cast_natCast]
    have h1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have h2 : (n : ℝ) ≤ (M : ℝ) - 1 := by
      have h1M : 1 ≤ M := by omega
      have hnM : n ≤ M - 1 := hn.2
      rw [← Nat.cast_one, ← Nat.cast_sub h1M]
      exact_mod_cast hnM
    rw [cutoffWindow_eq_one hNM h1 h2]
    simp
  have hrhs : (∑' k : ℤ, 𝓕 (f : ℝ → ℂ) k * fourier k ((0 : ℝ) : UnitAddCircle)) =
      ∑' k : ℤ, oscMode t N M k := by
    have h0 : ∀ k : ℤ, 𝓕 (f : ℝ → ℂ) k * fourier k ((0 : ℝ) : UnitAddCircle) =
        𝓕 (cutoffSummand t N M) k := fun k => by
      rw [fourier_coe_apply]
      simp [f]
    simp_rw [h0]
    rw [← (Equiv.neg ℤ).tsum_eq (fun k => 𝓕 (cutoffSummand t N M) k)]
    refine tsum_congr fun k => ?_
    simpa using fourier_cutoffSummand_eq (t := t) hN hNM k
  rw [← hlhs, hpoi, hrhs]

end Hiary

