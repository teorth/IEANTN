/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Buthe.v6.Conclusions
import Mathlib

/-!
# `Buthe.v6`: Büthe's Lemma 3, positivity clause

Proves `Buthe.v6.lemma_3_positivity`: if `t − θ(t) > 0` for all `t ∈ [2, T]`, then
`li(t) − π(t) > 0` for all `t ∈ [2, T]`.

* For `t ∈ [10, T]`, Büthe's partial-summation identity (6.17) at `a = 10` gives
  `li(t) − π(t) = (t − θ(t)) / log t + ∫₁₀ᵗ (u − θ(u)) / (u log² u) du + (−A(10))`,
  where the first term is positive by hypothesis, the integral is nonnegative by hypothesis,
  and `−A(10) > 0`.
* Lower bounds on `li` use the `[2/1]` Padé bound `log (1 + u) ≤ u (6 + u) / (6 + 4u)` (`u > −1`),
  which immediately yields `g(t) = 1 / log t − 1 / (t − 1) ≥ 3 / (t + 5)` on `(0, 2] \ {1}`, hence
  `li(2) ≥ 3 log (7 / 5) ≥ 120 / 119 > 1`, plus the midpoint rule on `[2, 3, 5, 6, 10]` for `Li`.
* For `t ∈ [2, 10]`, monotonicity of `li` on `[2, ∞)` and the bounds at `2, 3, 5, 6` give
  `li(t) > π(t)` on `[2, 3)`, `[3, 5)`, `[5, 7)`, `[7, 10]`.

The principal-value `li` representation, midpoint rule, and Stieltjes identity follow
`Solutions/ButheNumerics.v3` and `Solutions/Buthe.v5`.
-/

open Real MeasureTheory Set Filter Topology IEANTN

namespace Buthe.v6.Dev

/-! ### Principal-value `li` representation and monotonicity -/

noncomputable def g (t : ℝ) : ℝ := 1 / log t - 1 / (t - 1)

theorem g_mem_Icc {t : ℝ} (ht : 0 < t) : g t ∈ Icc 0 1 := by
  rcases eq_or_ne t 1 with rfl | h1
  · simp [g]
  have hP : 0 < log t * (t - 1) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact mul_pos_of_neg_of_neg (log_neg ht h) (by linarith)
    · exact mul_pos (log_pos h) (by linarith)
  have hu := log_le_sub_one_of_pos ht
  have hl := one_sub_inv_le_log_of_pos ht
  have hg : g t = (t - 1 - log t) / (log t * (t - 1)) := by
    have : log t ≠ 0 := by rintro h; simp [h] at hP
    have : t - 1 ≠ 0 := sub_ne_zero.mpr h1
    simp only [g]; field_simp
  rw [hg]
  refine ⟨div_nonneg (by linarith) hP.le, (div_le_one hP).mpr ?_⟩
  have : 1 - t⁻¹ = (t - 1) / t := by field_simp
  rw [this, div_le_iff₀ ht] at hl
  nlinarith

theorem integrableOn_g (x : ℝ) : IntegrableOn g (Ioc 0 x) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp)
    (by unfold g; fun_prop : Measurable g).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  have := g_mem_Icc ht.1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], this.2⟩

theorem integral_pole {x ε : ℝ} (hx : 2 ≤ x) (hε : ε ∈ Ioo 0 1) :
    ∫ t in Ioc 0 (1 - ε) ∪ Icc (1 + ε) x, 1 / (t - 1) = log (x - 1) := by
  obtain ⟨hε0, hε1⟩ := hε
  have hc₁ : ContinuousOn (fun t : ℝ ↦ 1 / (t - 1)) (Icc 0 (1 - ε)) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.2]
  have hc₂ : ContinuousOn (fun t : ℝ ↦ 1 / (t - 1)) (Icc (1 + ε) x) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.1]
  rw [setIntegral_union (Set.disjoint_left.mpr fun t h₁ h₂ ↦ by linarith [h₁.2, h₂.1])
    measurableSet_Icc
    ((hc₁.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    (hc₂.integrableOn_compact isCompact_Icc),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun t ↦ 1 / t),
    intervalIntegral.integral_comp_sub_right (fun t ↦ 1 / t),
    integral_one_div, integral_one_div]
  · rw [show (1 - ε - 1) / (0 - 1) = ε by ring, show 1 + ε - 1 = ε by ring,
      log_div (by linarith) hε0.ne']
    ring
  · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith
  · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith

theorem li_eq {x : ℝ} (hx : 2 ≤ x) : IEANTN.li x = log (x - 1) + ∫ t in Ioc 0 x, g t := by
  have hg := integrableOn_g x
  have hsplit : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / log t) =
        log (x - 1) + (∫ t in Ioc 0 x, g t) - ∫ t in Ioo (1 - ε) (1 + ε), g t := by
    intro ε hε
    have hsub : Ioo (1 - ε) (1 + ε) ⊆ Ioc 0 x := fun t ht ↦
      ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
    have hS : Ioc 0 x \ Ioo (1 - ε) (1 + ε) = Ioc 0 (1 - ε) ∪ Icc (1 + ε) x := by
      ext t
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_union, mem_Icc, not_and_or, not_lt]
      constructor
      · rintro ⟨⟨h0, hx'⟩, h | h⟩; exacts [Or.inl ⟨h0, h⟩, Or.inr ⟨h, hx'⟩]
      · rintro (⟨h0, h⟩ | ⟨h, hx'⟩)
        · exact ⟨⟨h0, by linarith [hε.1]⟩, Or.inl h⟩
        · exact ⟨⟨by linarith [hε.1], hx'⟩, Or.inr h⟩
    have hpole : IntegrableOn (fun t : ℝ ↦ 1 / (t - 1)) (Ioc 0 x \ Ioo (1 - ε) (1 + ε)) := by
      rw [hS]
      refine IntegrableOn.union
        ((ContinuousOn.integrableOn_compact isCompact_Icc
          (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.2, hε.1])).mono_set
            Ioc_subset_Icc_self)
        (ContinuousOn.integrableOn_compact isCompact_Icc
          (ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.1, hε.1]))
    have : (fun t ↦ 1 / log t) = fun t ↦ g t + 1 / (t - 1) := by ext t; simp [g]
    rw [this, integral_add (hg.mono_set sdiff_subset) hpole,
      setIntegral_sdiff measurableSet_Ioo hg hsub, hS, integral_pole hx hε]
    ring
  have hsmall : Tendsto (fun ε ↦ ∫ t in Ioo (1 - ε) (1 + ε), g t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) measure_Ioo_lt_top fun t ht ↦ ?_).trans_eq ?_
    · have := g_mem_Icc (show 0 < t by linarith [ht.1, hε.2])
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [this.1], this.2⟩
    · rw [Real.volume_real_Ioo_of_le (by linarith [hε.1])]; ring
  refine Tendsto.limUnder_eq (Tendsto.congr' ?_
    (by simpa using (tendsto_const_nhds (x := log (x - 1) + ∫ t in Ioc 0 x, g t)).sub hsmall))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact (hsplit ε hε).symm

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / log t) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt

theorem integral_g_Ioc_two {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Ioc 2 x, g t = IEANTN.Li x - log (x - 1) := by
  have hpole : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - 1)) volume 2 x :=
    ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le hx] at ht
      exact (continuousAt_const.div (by fun_prop) (by linarith [ht.1])).continuousWithinAt
  rw [← intervalIntegral.integral_of_le hx, IEANTN.Li]
  simp only [g]
  rw [intervalIntegral.integral_sub (intervalIntegrable_inv_log one_lt_two hx) hpole,
    intervalIntegral.integral_comp_sub_right (fun t ↦ 1 / t), integral_one_div]
  · norm_num
  · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith

theorem li_eq_const_add_Li {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.li x = (∫ t in Ioc 0 2, g t) + IEANTN.Li x := by
  rw [li_eq hx, ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) hx,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_right hx))
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_left (by norm_num))),
    integral_g_Ioc_two hx]
  ring

theorem li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : IEANTN.li a ≤ IEANTN.li b := by
  rw [li_eq_const_add_Li ha, li_eq_const_add_Li (ha.trans hab)]
  have hsplit : IEANTN.Li b = IEANTN.Li a + ∫ t in a..b, 1 / log t := by
    unfold IEANTN.Li
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log one_lt_two ha) (intervalIntegrable_inv_log (by linarith) hab)).symm
  have hnonneg : 0 ≤ ∫ t in a..b, 1 / log t :=
    intervalIntegral.integral_nonneg hab fun t ht ↦
      div_nonneg zero_le_one (log_pos (by linarith [ht.1])).le
  linarith

/-! ### `[2/1]` Padé bound for `log (1 + u)` and lower bound `li 2 ≥ 120 / 119` -/

theorem pade21_hasDerivAt {v : ℝ} (hv : -1 < v) :
    HasDerivAt (fun w : ℝ ↦ w * (6 + w) / (6 + 4 * w) - log (1 + w))
      (4 * v ^ 3 / ((6 + 4 * v) ^ 2 * (1 + v))) v := by
  have hD : (6 + 4 * v) ≠ 0 := by linarith
  have h1 : (1 + v) ≠ 0 := by linarith
  have hN : HasDerivAt (fun w : ℝ ↦ w * (6 + w)) (6 + 2 * v) v :=
    ((hasDerivAt_id' v).mul ((hasDerivAt_id' v).const_add 6)).congr_deriv (by ring)
  have hDd : HasDerivAt (fun w : ℝ ↦ 6 + 4 * w) 4 v :=
    (((hasDerivAt_id' v).const_mul 4).const_add 6).congr_deriv (by ring)
  have hL : HasDerivAt (fun w : ℝ ↦ log (1 + w)) (1 / (1 + v)) v := by
    simpa using ((hasDerivAt_id v).const_add 1).log (by simp; linarith)
  refine ((hN.div hDd hD).sub hL).congr_deriv ?_
  rw [div_sub_div _ _ (pow_ne_zero 2 hD) h1,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hD) h1) (mul_ne_zero (pow_ne_zero 2 hD) h1)]
  ring

/-- The `[2/1]` Padé approximant `u (6 + u) / (6 + 4 u)` lies above `log (1 + u)` for all `u > −1`. -/
theorem log_one_add_le_pade21 {u : ℝ} (hu : -1 < u) :
    log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  set F : ℝ → ℝ := fun w ↦ w * (6 + w) / (6 + 4 * w) - log (1 + w)
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousOn F (Ioi (-1)) := fun w hw ↦
    (pade21_hasDerivAt (mem_Ioi.mp hw)).continuousAt.continuousWithinAt
  suffices 0 ≤ F u by simp only [F] at this; linarith
  rcases le_or_gt 0 u with h0 | h0
  · have hmono : MonotoneOn F (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (hcont.mono fun w hw ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hw]))
        (fun w hw ↦ (pade21_hasDerivAt (by linarith [mem_Ioi.mp (by rwa [interior_Ici] at hw)])).hasDerivWithinAt)
        (fun w hw ↦ by
          rw [interior_Ici] at hw; have := mem_Ioi.mp hw
          have : (0 : ℝ) < 6 + 4 * w := by linarith
          positivity)
    linarith [hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h0) h0]
  · have hanti : AntitoneOn F (Ioc (-1) 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0)
        (hcont.mono fun w hw ↦ mem_Ioi.mpr hw.1)
        (fun w hw ↦ (pade21_hasDerivAt (by rw [interior_Ioc] at hw; exact hw.1)).hasDerivWithinAt)
        (fun w hw ↦ by
          rw [interior_Ioc] at hw
          have h3 : w ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hw.2.le
          have hden : 0 < (6 + 4 * w) ^ 2 * (1 + w) := by
            have : 0 < 6 + 4 * w := by linarith [hw.1]
            have : 0 < 1 + w := by linarith [hw.1]
            positivity
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
    linarith [hanti ⟨hu, h0.le⟩ ⟨by norm_num, le_rfl⟩ h0.le]

theorem three_div_le_g {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) : 3 / (t + 5) ≤ g t := by
  have hu1 : -1 < t - 1 := by linarith
  have hu0 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hN : 0 < t + 5 := by linarith
  have hD : 0 < 6 + 4 * (t - 1) := by linarith
  have hpade := log_one_add_le_pade21 hu1
  rw [show 1 + (t - 1) = t by ring, show 6 + (t - 1) = t + 5 by ring] at hpade
  have hinv : (6 + 4 * (t - 1)) / ((t - 1) * (t + 5)) ≤ 1 / log t := by
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have hP : (t - 1) * (t + 5) / (6 + 4 * (t - 1)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hN) hD
      simpa [one_div_div] using one_div_le_one_div_of_neg_of_le hP hpade
    · simpa [one_div_div] using one_div_le_one_div_of_le (log_pos (by linarith)) hpade
  have hsplit : (6 + 4 * (t - 1)) / ((t - 1) * (t + 5)) - 1 / (t - 1) = 3 / (t + 5) := by
    have hN' := hN.ne'
    field_simp; ring
  simp only [g]; linarith

theorem integral_g_two_ge : (120 : ℝ) / 119 ≤ ∫ t in Ioc 0 2, g t := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 3 / (t + 5)) (Icc 0 2) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ by linarith [ht.1]
  have hval : ∫ t in Ioc (0 : ℝ) 2, 3 / (t + 5) = 3 * log (7 / 5) := by
    rw [← intervalIntegral.integral_of_le (by norm_num)]
    have hD : ∀ t ∈ uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ ↦ 3 * log (x + 5)) (3 / (t + 5)) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      have hpos : (t + 5) ≠ 0 := by linarith [ht.1]
      exact (((hasDerivAt_id t).add_const 5).log hpos |>.const_mul 3).congr_deriv
        (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
      (hcont.intervalIntegrable_of_Icc (by norm_num))]
    rw [show (2 + 5 : ℝ) = 7 by norm_num, show (0 + 5 : ℝ) = 5 by norm_num, ← mul_sub,
      ← log_div (by norm_num) (by norm_num)]
  have hlog : (40 : ℝ) / 119 ≤ log (7 / 5) := by
    have h := log_one_add_le_pade21 (u := -(2 : ℝ) / 7) (by norm_num)
    rw [show 1 + -(2 : ℝ) / 7 = (7 / 5 : ℝ)⁻¹ by norm_num, log_inv] at h
    norm_num at h; linarith
  have hmono : ∫ t in Ioc (0 : ℝ) 2, 3 / (t + 5) ≤ ∫ t in Ioc 0 2, g t := by
    refine setIntegral_mono_ae_restrict
      ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (integrableOn_g 2) ?_
    have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton 1)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht h1
    exact three_div_le_g ht.1 h1
  linarith

/-! ### Midpoint rule and certified bounds on `[2, 10]` -/

theorem tangent_le_inv_log {m t : ℝ} (hm : 1 < m) (ht : 1 < t) :
    1 / log m - (t - m) / (m * log m ^ 2) ≤ 1 / log t := by
  have hL := log_pos hm; have hu := log_pos ht; have hm0 : 0 < m := by linarith
  have h := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < t) hm0)
  rw [log_div (by linarith) hm0.ne'] at h
  have h' : log t - log m ≤ (t - m) / m := by rw [sub_div, div_self hm0.ne']; exact h
  calc 1 / log m - (t - m) / (m * log m ^ 2)
      = 1 / log m - (t - m) / m / log m ^ 2 := by rw [div_div]
    _ ≤ 1 / log m - (log t - log m) / log m ^ 2 := by gcongr
    _ ≤ 1 / log t := by
      rw [← sub_nonneg]
      have : 1 / log t - (1 / log m - (log t - log m) / log m ^ 2) =
          (log m - log t) ^ 2 / (log t * log m ^ 2) := by field_simp; ring
      rw [this]; positivity

theorem midpoint_le_integral {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hc : log ((a + b) / 2) ≤ c) :
    (b - a) / c ≤ ∫ t in a..b, 1 / log t := by
  set m := (a + b) / 2
  have hm : 1 < m := by simp only [m]; linarith
  have hL := log_pos hm
  have hlin : Continuous fun t : ℝ ↦ 1 / log m - (t - m) / (m * log m ^ 2) := by fun_prop
  calc (b - a) / c ≤ (b - a) / log m := by gcongr
    _ = ∫ t in a..b, (1 / log m - (t - m) / (m * log m ^ 2)) := by
        have h1 : ∫ t in a..b, (t - m) / (m * log m ^ 2) = 0 := by
          rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun t ↦ t),
            integral_id]; simp only [m]; ring
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ ↦ (t - m) / (m * log m ^ 2)).intervalIntegrable _ _),
          h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div]
    _ ≤ ∫ t in a..b, 1 / log t :=
        intervalIntegral.integral_mono_on hab (hlin.intervalIntegrable _ _)
          (intervalIntegrable_inv_log ha hab) fun t ht ↦ tangent_le_inv_log hm (by linarith [ht.1])

theorem Li_midpoint_bounds :
    (1 : ℝ) < IEANTN.Li 3 ∧ (2 : ℝ) < IEANTN.Li 5 ∧
      (3 : ℝ) < IEANTN.Li 6 ∧ (5.04 : ℝ) < IEANTN.Li 10 := by
  have l2 := log_two_lt_d9
  have hc1 : log ((2 + 3) / 2) ≤ 0.6931471808 + 25 / 112 := by
    have h := log_one_add_le_pade21 (u := (1 : ℝ) / 4) (by norm_num)
    have heq : log ((2 + 3 : ℝ) / 2) = log 2 + log (1 + 1 / 4) := by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    norm_num at h; linarith
  have hc2 : log ((3 + 5) / 2) ≤ 2 * 0.6931471808 := by
    have : log ((3 + 5 : ℝ) / 2) = 2 * log 2 := by
      rw [show ((3 + 5 : ℝ) / 2) = 2 ^ 2 by norm_num, log_pow]; norm_num
    linarith
  have hc3 : log ((5 + 6) / 2) ≤ 2 * 0.6931471808 + 51 / 160 := by
    have h := log_one_add_le_pade21 (u := (3 : ℝ) / 8) (by norm_num)
    have heq : log ((5 + 6 : ℝ) / 2) = 2 * log 2 + log (1 + 3 / 8) := by
      rw [show (2 : ℝ) * log 2 = log (2 ^ 2 : ℝ) by rw [log_pow]; norm_num,
        ← log_mul (by norm_num) (by norm_num)]
      norm_num
    norm_num at h; linarith
  have hc4 : log ((6 + 10) / 2) ≤ 3 * 0.6931471808 := by
    have : log ((6 + 10 : ℝ) / 2) = 3 * log 2 := by
      rw [show ((6 + 10 : ℝ) / 2) = 2 ^ 3 by norm_num, log_pow]; norm_num
    linarith
  have p1 := midpoint_le_integral (by norm_num) (by norm_num) hc1
  have p2 := midpoint_le_integral (by norm_num) (by norm_num) hc2
  have p3 := midpoint_le_integral (by norm_num) (by norm_num) hc3
  have p4 := midpoint_le_integral (by norm_num) (by norm_num) hc4
  have I := fun (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) ↦ intervalIntegrable_inv_log ha hab
  have hLi3 : IEANTN.Li 3 = ∫ t in (2 : ℝ)..3, 1 / log t := rfl
  have hLi5 : IEANTN.Li 5 = IEANTN.Li 3 + ∫ t in (3 : ℝ)..5, 1 / log t := by
    rw [IEANTN.Li, IEANTN.Li, intervalIntegral.integral_add_adjacent_intervals
      (I 2 3 (by norm_num) (by norm_num)) (I 3 5 (by norm_num) (by norm_num))]
  have hLi6 : IEANTN.Li 6 = IEANTN.Li 5 + ∫ t in (5 : ℝ)..6, 1 / log t := by
    rw [IEANTN.Li, IEANTN.Li, intervalIntegral.integral_add_adjacent_intervals
      (I 2 5 (by norm_num) (by norm_num)) (I 5 6 (by norm_num) (by norm_num))]
  have hLi10 : IEANTN.Li 10 = IEANTN.Li 6 + ∫ t in (6 : ℝ)..10, 1 / log t := by
    rw [IEANTN.Li, IEANTN.Li, intervalIntegral.integral_add_adjacent_intervals
      (I 2 6 (by norm_num) (by norm_num)) (I 6 10 (by norm_num) (by norm_num))]
  norm_num at p1 p2 p3 p4 hLi3 hLi5 hLi6 hLi10
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem li_sub_pi_pos_small {t : ℝ} (ht2 : 2 ≤ t) (ht10 : t ≤ 10) :
    0 < IEANTN.li t - IEANTN.primeCounting t := by
  have hg2 := integral_g_two_ge
  obtain ⟨hLi3, hLi5, hLi6, _⟩ := Li_midpoint_bounds
  have hpi_le : ∀ (n k : ℕ), ⌊t⌋₊ ≤ n → Nat.primeCounting n = k →
      IEANTN.primeCounting t ≤ (k : ℝ) := fun n k hle hk ↦ by
    rw [IEANTN.primeCounting, ← hk]; exact_mod_cast Nat.monotone_primeCounting hle
  by_cases h3 : t < 3
  · have hfl : ⌊t⌋₊ ≤ 2 := by
      have : ⌊t⌋₊ < 3 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith); omega
    have hpi : IEANTN.primeCounting t ≤ 1 := by simpa using hpi_le 2 1 hfl (by decide)
    have hli2 : (1 : ℝ) < IEANTN.li 2 := by
      rw [li_eq_const_add_Li le_rfl, IEANTN.Li, intervalIntegral.integral_same]; linarith
    linarith [li_mono le_rfl ht2]
  push Not at h3
  by_cases h5 : t < 5
  · have hfl : ⌊t⌋₊ ≤ 4 := by
      have : ⌊t⌋₊ < 5 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith); omega
    have hpi : IEANTN.primeCounting t ≤ 2 := by simpa using hpi_le 4 2 hfl (by decide)
    have hli3 : (2 : ℝ) < IEANTN.li 3 := by rw [li_eq_const_add_Li (by norm_num)]; linarith
    linarith [li_mono (by norm_num) h3]
  push Not at h5
  by_cases h7 : t < 7
  · have hfl : ⌊t⌋₊ ≤ 6 := by
      have : ⌊t⌋₊ < 7 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith); omega
    have hpi : IEANTN.primeCounting t ≤ 3 := by simpa using hpi_le 6 3 hfl (by decide)
    have hli5 : (3 : ℝ) < IEANTN.li 5 := by rw [li_eq_const_add_Li (by norm_num)]; linarith
    linarith [li_mono (by norm_num) h5]
  push Not at h7
  have hpi : IEANTN.primeCounting t ≤ 4 := by
    simpa using hpi_le 10 4 (Nat.floor_le_of_le (by norm_num; linarith)) (by decide)
  have hli6 : (4 : ℝ) < IEANTN.li 6 := by rw [li_eq_const_add_Li (by norm_num)]; linarith
  linarith [li_mono (by norm_num) (show (6 : ℝ) ≤ t by linarith)]

theorem neg_A_ten_pos :
    0 < IEANTN.li 10 - IEANTN.primeCounting 10 - (10 - Chebyshev.theta 10) / log 10 := by
  have hpi : IEANTN.primeCounting 10 = 4 := by
    rw [IEANTN.primeCounting, Nat.floor_ofNat]
    exact_mod_cast (by decide : Nat.primeCounting 10 = 4)
  have htheta : Chebyshev.theta 10 = log 210 := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat, (by decide : primorial 10 = 210)]
    norm_num
  have l2' := log_two_gt_d9
  have h10 : 3 * 0.6931471803 + 29 / 130 ≤ log 10 := by
    have h := log_one_add_le_pade21 (u := -(1 : ℝ) / 5) (by norm_num)
    have heq : log (1 + -(1 : ℝ) / 5) = 3 * log 2 - log 10 := by
      rw [show (3 : ℝ) * log 2 = log (2 ^ 3 : ℝ) by rw [log_pow]; norm_num,
        ← log_div (by norm_num) (by norm_num)]
      norm_num
    norm_num at h; linarith
  have h210 : 8 * 0.6931471803 - 15019 / 75810 ≤ log 210 := by
    have h := log_one_add_le_pade21 (u := (23 : ℝ) / 105) (by norm_num)
    have heq : log (1 + (23 : ℝ) / 105) = 8 * log 2 - log 210 := by
      rw [show (8 : ℝ) * log 2 = log (2 ^ 8 : ℝ) by rw [log_pow]; norm_num,
        ← log_div (by norm_num) (by norm_num)]
      norm_num
    norm_num at h; linarith
  have hfrac : (10 - Chebyshev.theta 10) / log 10 ≤ 2.021 := by
    rw [div_le_iff₀ (by linarith), htheta]; linarith
  have hli : (120 : ℝ) / 119 + 5.04 < IEANTN.li 10 := by
    rw [li_eq_const_add_Li (by norm_num)]
    linarith [integral_g_two_ge, Li_midpoint_bounds.2.2.2]
  rw [hpi]; linarith

/-! ### Stieltjes partial-summation identity (6.17) and main theorem -/

theorem continuousOn_inv_log {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / (log t) ^ n) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]; intro t ht
  have hne : (log t) ^ n ≠ 0 := pow_ne_zero _ (log_pos (by linarith [ht.1])).ne'
  exact (continuousAt_const.div ((continuousAt_log (by linarith [ht.1])).pow n) hne).continuousWithinAt

theorem Li_eq {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / log x - 2 / log 2 + ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 1) volume 2 x :=
    (continuousOn_inv_log hx 1).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume 2 x :=
    (continuousOn_inv_log hx 2).intervalIntegrable
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ => s / log s) (1 / (log t) ^ 1 - 1 / (log t) ^ 2) t := by
    intro t ht; rw [Set.uIcc_of_le hx] at ht
    have hL : HasDerivAt log (1 / t) t := by simpa using Real.hasDerivAt_log (by linarith [ht.1])
    have hne : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    have htne : t ≠ 0 := by linarith [ht.1]
    exact ((hasDerivAt_id t).div hL hne).congr_deriv (by simp only [id_eq]; field_simp)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hsplit := intervalIntegral.integral_sub hint1 hint2
  unfold Li; simp only [pow_one] at hFTC hsplit hint1 ⊢; linarith [hFTC, hsplit]

theorem contOn_inv_t_log_sq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    ContinuousOn (fun t : ℝ => (t * (log t) ^ 2)⁻¹) (Set.uIcc x₀ x) := by
  rw [Set.uIcc_of_le hx]; intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hlog : 0 < log t := log_pos (lt_of_lt_of_le hx₀ ht.1)
  have hne : t * (log t) ^ 2 ≠ 0 := by positivity
  exact ((continuousAt_id.mul
    ((continuousAt_log (by linarith [ht.1])).pow 2)).inv₀ hne).continuousWithinAt

theorem intervalIntegrable_sub_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Chebyshev.theta t - t) / (t * (log t) ^ 2)) volume x₀ x := by
  simpa [div_eq_mul_inv] using (Chebyshev.theta_mono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable (μ := volume) x₀ x)).mul_continuousOn
      (contOn_inv_t_log_sq hx₀ hx)

theorem piMinusLi_eq {x : ℝ} (hx : 2 ≤ x) :
    primeCounting x - Li x
      = (Chebyshev.theta x - x) / log x + 2 / log 2
        + ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2) := by
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hli := Li_eq hx
  have htheta_int : IntervalIntegrable
      (fun t : ℝ => Chebyshev.theta t / (t * (log t) ^ 2)) volume 2 x := by
    simpa [div_eq_mul_inv] using
      Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq one_lt_two hx)
  have hcongr : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2))
      = (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (log t) ^ 2))
        - ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
    rw [← intervalIntegral.integral_sub htheta_int (continuousOn_inv_log hx 2).intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.1]
    have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    field_simp
  unfold primeCounting Li; rw [hcongr, sub_div]; unfold Li at hli; rw [hpi]; linarith [hli]

theorem li_sub_pi {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    li x - primeCounting x = (x - Chebyshev.theta x) / log x
      + (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2))
      + (li a - primeCounting a - (a - Chebyshev.theta a) / log a) := by
  have hx2 : (2 : ℝ) ≤ x := ha.trans hax
  have hsplit := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_sub_div one_lt_two hx2) (intervalIntegrable_sub_div one_lt_two ha)
  have hneg : (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2))
      = -∫ t in a..x, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext t; ring
  have e1 : (x - Chebyshev.theta x) / log x = -((Chebyshev.theta x - x) / log x) := by ring
  have e2 : (a - Chebyshev.theta a) / log a = -((Chebyshev.theta a - a) / log a) := by ring
  linarith [piMinusLi_eq hx2, piMinusLi_eq ha, li_eq_const_add_Li hx2, li_eq_const_add_Li ha,
    hsplit, hneg, e1, e2]

theorem challenge_proof : Buthe.v6.lemma_3_positivity := by
  intro T h t ht2 htT
  by_cases ht10 : t ≤ 10
  · exact li_sub_pi_pos_small ht2 ht10
  push Not at ht10
  rw [li_sub_pi (a := 10) (by norm_num) ht10.le]
  have hterm1 : 0 < (t - Chebyshev.theta t) / log t :=
    div_pos (h t ht2 htT) (log_pos (by linarith))
  have hterm2 : 0 ≤ ∫ u in (10 : ℝ)..t, (u - Chebyshev.theta u) / (u * log u ^ 2) :=
    intervalIntegral.integral_nonneg ht10.le fun u hu ↦
      div_nonneg (h u (by linarith [hu.1]) (hu.2.trans htT)).le
        (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))
  linarith [neg_A_ten_pos]

end Buthe.v6.Dev

theorem Buthe.v6.challenge_lemma_3_positivity : Buthe.v6.lemma_3_positivity :=
  Buthe.v6.Dev.challenge_proof
