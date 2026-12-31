/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import JYDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Pole subtraction and upper bounds for `li` from Joshua Pinckard's
`Solutions/ButheNumericsPi.v1/LogIntegral.lean`. -/

namespace JY

open Real IEANTN MeasureTheory Set Filter Topology

/-- `1 / log t` with its pole at `t = 1` subtracted off. -/
noncomputable def g (t : ℝ) : ℝ := 1 / Real.log t - 1 / (t - 1)

theorem g_mem_Icc {t : ℝ} (ht : 0 < t) : g t ∈ Icc 0 1 := by
  rcases eq_or_ne t 1 with rfl | h1
  · simp [g]
  have hP : 0 < Real.log t * (t - 1) := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact mul_pos_of_neg_of_neg (Real.log_neg ht h) (by linarith)
    · exact mul_pos (Real.log_pos h) (by linarith)
  have hu := Real.log_le_sub_one_of_pos ht
  have hl := Real.one_sub_inv_le_log_of_pos ht
  have hg : g t = (t - 1 - Real.log t) / (Real.log t * (t - 1)) := by
    have : Real.log t ≠ 0 := by rintro h; simp [h] at hP
    have : t - 1 ≠ 0 := sub_ne_zero.mpr h1
    simp only [g]
    field_simp
  rw [hg]
  refine ⟨div_nonneg (by linarith) hP.le, (div_le_one hP).mpr ?_⟩
  have : 1 - t⁻¹ = (t - 1) / t := by field_simp
  rw [this, div_le_iff₀ ht] at hl
  nlinarith

theorem measurable_g : Measurable g := by
  unfold g; fun_prop

theorem integrableOn_g (x : ℝ) : IntegrableOn g (Ioc 0 x) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_g.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  have := g_mem_Icc ht.1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], this.2⟩

private theorem integral_pole {x ε : ℝ} (hx : 2 ≤ x) (hε : ε ∈ Ioo 0 1) :
    ∫ t in Ioc 0 (1 - ε) ∪ Icc (1 + ε) x, 1 / (t - 1) = Real.log (x - 1) := by
  obtain ⟨hε0, hε1⟩ := hε
  have hc₁ : ContinuousOn (fun t : ℝ ↦ 1 / (t - 1)) (Icc 0 (1 - ε)) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
    linarith [ht.2]
  have hc₂ : ContinuousOn (fun t : ℝ ↦ 1 / (t - 1)) (Icc (1 + ε) x) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
    linarith [ht.1]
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
      Real.log_div (by linarith) hε0.ne']
    ring
  · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith
  · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith

theorem li_eq {x : ℝ} (hx : 2 ≤ x) : IEANTN.li x = Real.log (x - 1) + ∫ t in Ioc 0 x, g t := by
  have hg := integrableOn_g x
  have hsplit : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / Real.log t) =
        Real.log (x - 1) + (∫ t in Ioc 0 x, g t) - ∫ t in Ioo (1 - ε) (1 + ε), g t := by
    intro ε hε
    have hsub : Ioo (1 - ε) (1 + ε) ⊆ Ioc 0 x := fun t ht ↦
      ⟨by linarith [ht.1, hε.2], by linarith [ht.2, hε.2]⟩
    have hS : Ioc 0 x \ Ioo (1 - ε) (1 + ε) = Ioc 0 (1 - ε) ∪ Icc (1 + ε) x := by
      ext t
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_union, mem_Icc, not_and_or, not_lt]
      constructor
      · rintro ⟨⟨h0, hx'⟩, h | h⟩
        · exact Or.inl ⟨h0, h⟩
        · exact Or.inr ⟨h, hx'⟩
      · rintro (⟨h0, h⟩ | ⟨h, hx'⟩)
        · exact ⟨⟨h0, by linarith [hε.1]⟩, Or.inl h⟩
        · exact ⟨⟨by linarith [hε.1], hx'⟩, Or.inr h⟩
    have hpole : IntegrableOn (fun t : ℝ ↦ 1 / (t - 1)) (Ioc 0 x \ Ioo (1 - ε) (1 + ε)) := by
      rw [hS]
      refine IntegrableOn.union ?_ ?_
      · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
        linarith [ht.2, hε.1]
      · refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
        refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
        linarith [ht.1, hε.1]
    have : (fun t ↦ 1 / Real.log t) = fun t ↦ g t + 1 / (t - 1) := by ext t; simp [g]
    rw [this, integral_add (hg.mono_set sdiff_subset) hpole,
      setIntegral_sdiff measurableSet_Ioo hg hsub, hS, integral_pole hx hε]
    ring
  have hsmall : Tendsto (fun ε ↦ ∫ t in Ioo (1 - ε) (1 + ε), g t) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) measure_Ioo_lt_top
      fun t ht ↦ ?_).trans_eq ?_
    · have := g_mem_Icc (show 0 < t by linarith [ht.1, hε.2])
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [this.1], this.2⟩
    · rw [Real.volume_real_Ioo_of_le (by linarith [hε.1])]
      ring
  refine Tendsto.limUnder_eq ?_
  have hev : (fun ε ↦ Real.log (x - 1) + (∫ t in Ioc 0 x, g t) - ∫ t in Ioo (1 - ε) (1 + ε), g t)
      =ᶠ[𝓝[>] 0] fun ε ↦ ∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / Real.log t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (hsplit ε hε).symm
  refine Tendsto.congr' hev ?_
  simpa using (tendsto_const_nhds (x := Real.log (x - 1) + ∫ t in Ioc 0 x, g t)).sub hsmall

theorem integral_g_Ioc_two {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Ioc 2 x, g t = IEANTN.Li x - Real.log (x - 1) := by
  have hlog : IntervalIntegrable (fun t ↦ 1 / Real.log t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1])) this).continuousWithinAt
  have hpole : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - 1)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact (continuousAt_const.div (by fun_prop) (by linarith [ht.1])).continuousWithinAt
  rw [← intervalIntegral.integral_of_le hx, IEANTN.Li]
  simp only [g]
  rw [intervalIntegral.integral_sub hlog hpole,
    intervalIntegral.integral_comp_sub_right (fun t ↦ 1 / t), integral_one_div]
  · norm_num
  · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith

theorem li_two_eq : IEANTN.li 2 = ∫ t in Ioc 0 2, g t := by
  have h := li_eq (show (2 : ℝ) ≤ 2 by norm_num)
  norm_num at h
  exact h

theorem li_eq_li_two_add_Li {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.li x = IEANTN.li 2 + IEANTN.Li x := by
  rw [li_eq hx, li_two_eq,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) hx,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_right hx))
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_left (by norm_num))),
    integral_g_Ioc_two hx]
  ring

/-! ### Elementary upper bound `IEANTN.li 2 ≤ 112 / 100` -/

private lemma g_le_inv_sqrt_add_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    g t ≤ 1 / (Real.sqrt t + 1) := by
  set s := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hs1 : s < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt ht0.le ht1
  have hst : s ^ 2 = t := Real.sq_sqrt ht0.le
  -- Prove s - s⁻¹ ≤ 2 * log s for s ∈ (0, 1] by monotonicity of u ↦ 2 log u - u + u⁻¹.
  have hlog : s - s⁻¹ ≤ 2 * Real.log s := by
    let φ : ℝ → ℝ := fun u ↦ 2 * Real.log u - u + u⁻¹
    have hφ : ∀ u ∈ Icc s 1, HasDerivAt φ (-(1 - u⁻¹) ^ 2) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hs0 hu.1
      have h1 := ((Real.hasDerivAt_log hu0.ne').const_mul 2).sub (hasDerivAt_id u)
      have h2 := h1.add (hasDerivAt_inv hu0.ne')
      exact h2.congr_deriv (by field_simp [hu0.ne']; ring)
    have hanti : AntitoneOn φ (Icc s 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc s 1) ?_ ?_ ?_
      · exact fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt
      · exact fun u hu ↦ (hφ u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [(hφ u (interior_subset hu)).deriv]
        nlinarith [sq_nonneg (1 - u⁻¹)]
    have hle := hanti ⟨le_rfl, hs1.le⟩ ⟨hs1.le, le_rfl⟩ hs1.le
    have h1 : φ 1 = 0 := by simp [φ]
    rw [h1] at hle
    dsimp [φ] at hle
    linarith
  have hlogt : Real.log t = 2 * Real.log s := by
    rw [← hst, Real.log_pow]; norm_num
  have hlogt_neg : Real.log t < 0 := Real.log_neg ht0 ht1
  have h1mt : 0 < 1 - t := by linarith
  have hmul : (s - 1 / s) * s = t - 1 := by
    field_simp [hs0.ne']
    linarith [hst]
  have hbound : (t - 1) / s ≤ Real.log t := by
    rw [div_le_iff₀ hs0]
    have : s - 1 / s ≤ Real.log t := by rw [one_div]; linarith
    have := mul_le_mul_of_nonneg_right this hs0.le
    linarith [hmul]
  -- Since (t - 1) / s ≤ log t < 0, inverting gives 1 / log t ≤ s / (t - 1).
  have hinv : 1 / Real.log t ≤ s / (t - 1) := by
    have h1 : t - 1 ≤ s * Real.log t := by
      have := mul_le_mul_of_nonneg_left hbound hs0.le
      rw [mul_div_cancel₀ _ hs0.ne'] at this
      exact this
    have ht1_neg : t - 1 < 0 := by linarith
    have hprod_pos : 0 < (t - 1) * Real.log t := mul_pos_of_neg_of_neg ht1_neg hlogt_neg
    rw [← sub_nonneg]
    have heq : s / (t - 1) - 1 / Real.log t = (s * Real.log t - (t - 1)) / ((t - 1) * Real.log t) := by
      field_simp [ht1_neg.ne, hlogt_neg.ne]
    rw [heq]
    exact div_nonneg (by linarith) hprod_pos.le
  have halg : s / (t - 1) - 1 / (t - 1) = 1 / (s + 1) := by
    have ht1_ne : t - 1 ≠ 0 := by linarith
    have hs1_ne : s + 1 ≠ 0 := by linarith
    field_simp [ht1_ne, hs1_ne]
    nlinarith [hst]
  dsimp [g]
  linarith

private lemma g_le_half {t : ℝ} (ht1 : 1 < t) : g t ≤ 1 / 2 := by
  -- Prove 2 * (t - 1) / (t + 1) ≤ log t for t ≥ 1.
  have hlog : 2 * (t - 1) / (t + 1) ≤ Real.log t := by
    let φ : ℝ → ℝ := fun u ↦ Real.log u - 2 * (u - 1) / (u + 1)
    have hφ : ∀ u ∈ Icc 1 t, HasDerivAt φ ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hu1 : 0 < u + 1 := by linarith [hu.1]
      have hnum : HasDerivAt (fun v : ℝ ↦ 2 * (v - 1)) 2 u := by
        simpa using ((hasDerivAt_id u).sub_const 1).const_mul 2
      have hden : HasDerivAt (fun v : ℝ ↦ v + 1) 1 u := by
        simpa using (hasDerivAt_id u).add_const 1
      have hq := (Real.hasDerivAt_log hu0.ne').sub (hnum.div hden hu1.ne')
      exact hq.congr_deriv (by field_simp [hu0.ne', hu1.ne']; ring)
    have hmono : MonotoneOn φ (Icc 1 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 t) ?_ ?_ ?_
      · exact fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt
      · exact fun u hu ↦ (hφ u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hum := interior_subset hu
        rw [(hφ u hum).deriv]
        have hu0 : 0 < u := by linarith [hum.1]
        have hu1 : 0 < u + 1 := by linarith [hum.1]
        positivity
    have hle := hmono ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1.le
    have h1 : φ 1 = 0 := by simp [φ]
    rw [h1] at hle
    dsimp [φ] at hle
    linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  have ht1_pos : 0 < t - 1 := by linarith
  have ht1p_pos : 0 < t + 1 := by linarith
  have hinv : 1 / Real.log t ≤ (t + 1) / (2 * (t - 1)) := by
    rw [div_le_div_iff₀ hlog_pos (by positivity : 0 < 2 * (t - 1))]
    rw [div_le_iff₀ ht1p_pos] at hlog
    nlinarith
  dsimp [g]
  have halg : (t + 1) / (2 * (t - 1)) - 1 / (t - 1) = 1 / 2 := by
    field_simp [ht1_pos.ne']
    ring
  linarith

private lemma integral_inv_sqrt_add_one :
    ∫ t in (0 : ℝ)..1, 1 / (Real.sqrt t + 1) = 2 - 2 * Real.log 2 := by
  let F : ℝ → ℝ := fun t ↦ 2 * Real.sqrt t - 2 * Real.log (Real.sqrt t + 1)
  have hcont_f : ContinuousOn (fun t : ℝ ↦ 1 / (Real.sqrt t + 1)) (Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (Real.continuous_sqrt.continuousOn.add continuousOn_const) ?_
    intro t ht
    have : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    linarith
  have hcont_F : ContinuousOn F (Icc 0 1) := by
    refine (Real.continuous_sqrt.continuousOn.const_mul 2).sub ?_
    refine ContinuousOn.const_mul (ContinuousOn.log ?_ ?_) 2
    · exact Real.continuous_sqrt.continuousOn.add continuousOn_const
    · intro t ht; have := Real.sqrt_nonneg t; linarith
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (1 / (Real.sqrt t + 1)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hs1 : 0 < Real.sqrt t + 1 := by linarith
    have hsq := Real.hasDerivAt_sqrt ht0.ne'
    have h1 := hsq.const_mul 2
    have h2 := ((hsq.add_const 1).log hs1.ne').const_mul 2
    have hd := h1.sub h2
    exact hd.congr_deriv (by field_simp [hs0.ne', hs1.ne']; ring)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hcont_F hderiv (hcont_f.intervalIntegrable_of_Icc (by norm_num))
  rw [hFTC]
  dsimp [F]
  norm_num

theorem li_two_le : IEANTN.li 2 ≤ 112 / 100 := by
  rw [li_two_eq,
    ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_right (by norm_num)))
      ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_left (by norm_num)))]
  have h1 : ∫ t in Ioc (0 : ℝ) 1, g t ≤ 2 - 2 * Real.log 2 := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (Real.sqrt t + 1)) (Icc 0 1) := by
      refine ContinuousOn.div continuousOn_const (Real.continuous_sqrt.continuousOn.add continuousOn_const) ?_
      intro t ht; have := Real.sqrt_nonneg t; linarith
    have hint : IntegrableOn (fun t : ℝ ↦ 1 / (Real.sqrt t + 1)) (Ioc 0 1) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hle : ∫ t in Ioc (0 : ℝ) 1, g t ≤ ∫ t in Ioc (0 : ℝ) 1, 1 / (Real.sqrt t + 1) := by
      refine setIntegral_mono_on ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_right (by norm_num)))
        hint measurableSet_Ioc fun t ht ↦ ?_
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact g_le_inv_sqrt_add_one ht.1 hlt
      · norm_num [g]
    have hR : ∫ t in Ioc (0 : ℝ) 1, 1 / (Real.sqrt t + 1) = 2 - 2 * Real.log 2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_inv_sqrt_add_one
    linarith
  have h2 : ∫ t in Ioc (1 : ℝ) 2, g t ≤ 1 / 2 := by
    have hle : ∫ t in Ioc (1 : ℝ) 2, g t ≤ ∫ _ in Ioc (1 : ℝ) 2, (1 / 2 : ℝ) :=
      setIntegral_mono_on ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_left (by norm_num)))
        (integrableOn_const (by simp)) measurableSet_Ioc fun t ht ↦ g_le_half ht.1
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hle
    linarith
  have hl2 := Real.log_two_gt_d9
  linarith

/-! ### Reusable convex trapezoid upper bound and `Li` quadrature -/

/-- For any continuous convex function `f` on `[a, b]`, the trapezoid rule is an upper bound. -/
theorem convex_trapezoid_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hconv : ConvexOn ℝ (Icc a b) f) (hcont : ContinuousOn f (Icc a b)) :
    ∫ t in a..b, f t ≤ (b - a) / 2 * (f a + f b) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let L : ℝ → ℝ := fun t ↦ ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b
  have hle : ∀ t ∈ Icc a b, f t ≤ L t := by
    intro t ht
    have hθ0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    have h1θ0 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    have hcomb : ((b - t) / (b - a)) * a + ((t - a) / (b - a)) * b = t := by
      field_simp [hba.ne']; ring
    have hc := hconv.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ h1θ0 hθ0 hsum
    simpa [L, smul_eq_mul, hcomb] using hc
  have hL_cont : Continuous L := by unfold L; fun_prop
  have hint_mono : ∫ t in a..b, f t ≤ ∫ t in a..b, L t :=
    intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
      (hL_cont.intervalIntegrable a b) hle
  have hL_int : ∫ t in a..b, L t = (b - a) / 2 * (f a + f b) := by
    let FL : ℝ → ℝ := fun t ↦ -((b - t) ^ 2 / (2 * (b - a))) * f a +
      ((t - a) ^ 2 / (2 * (b - a))) * f b
    have hFL : ∀ t ∈ uIcc a b, HasDerivAt FL (L t) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ ↦ b - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub b
      have hd2 : HasDerivAt (fun u : ℝ ↦ u - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      have hp1 := (hd1.pow 2).div_const (2 * (b - a))
      have hp2 := (hd2.pow 2).div_const (2 * (b - a))
      have hsum := (hp1.neg.mul_const (f a)).add (hp2.mul_const (f b))
      refine hsum.congr_deriv ?_
      dsimp [L]
      field_simp [hba.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFL (hL_cont.intervalIntegrable a b)]
    dsimp [FL]
    field_simp [hba.ne']
    ring
  linarith

/-- `1 / log t` is convex on `(1, ∞)`. -/
theorem convexOn_inv_log : ConvexOn ℝ (Ioi (1 : ℝ)) (fun t : ℝ ↦ 1 / Real.log t) := by
  have hf1 : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun t : ℝ ↦ 1 / Real.log t)
      (-1 / (x * Real.log x ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hl : 0 < Real.log x := Real.log_pos hx
    have h := (Real.hasDerivAt_log hx0.ne').inv hl.ne'
    have h' : HasDerivAt (fun t : ℝ ↦ 1 / Real.log t) (-x⁻¹ / Real.log x ^ 2) x :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [one_div])
    exact h'.congr_deriv (by field_simp [hx0.ne', hl.ne'])
  have hf2 : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt (fun t : ℝ ↦ -1 / (t * Real.log t ^ 2))
      ((Real.log x + 2) / (x ^ 2 * Real.log x ^ 3)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hl : 0 < Real.log x := Real.log_pos hx
    have hlog := Real.hasDerivAt_log hx0.ne'
    have hsq : HasDerivAt (fun u : ℝ ↦ Real.log u ^ 2) (2 * Real.log x * x⁻¹) x := by
      have h := (hlog.mul hlog).congr_deriv (by ring : x⁻¹ * Real.log x + Real.log x * x⁻¹ = 2 * Real.log x * x⁻¹)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [sq])
    have hprod := (hasDerivAt_id x).mul hsq
    have hden_ne : x * Real.log x ^ 2 ≠ 0 := by positivity
    have hq := (hasDerivAt_const x (-1 : ℝ)).div hprod hden_ne
    exact hq.congr_deriv (by simp only [Pi.mul_apply, id_eq]; field_simp [hx0.ne', hl.ne']; ring)
  refine convexOn_of_deriv2_nonneg (convex_Ioi 1) ?_ ?_ ?_ ?_
  · exact fun x hx ↦ (hf1 x hx).continuousAt.continuousWithinAt
  · exact fun x hx ↦ (hf1 x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxm : x ∈ Ioi (1 : ℝ) := interior_subset hx
    have hderiv_eq : deriv (fun t : ℝ ↦ 1 / Real.log t) =ᶠ[nhds x]
        fun t : ℝ ↦ -1 / (t * Real.log t ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxm] with t ht
      exact (hf1 t ht).deriv
    exact ((hf2 x hxm).congr_of_eventuallyEq hderiv_eq).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxm : x ∈ Ioi (1 : ℝ) := interior_subset hx
    have hderiv_eq : deriv (fun t : ℝ ↦ 1 / Real.log t) =ᶠ[nhds x]
        fun t : ℝ ↦ -1 / (t * Real.log t ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hxm] with t ht
      exact (hf1 t ht).deriv
    have h2 := (hf2 x hxm).congr_of_eventuallyEq hderiv_eq
    change 0 ≤ deriv (deriv (fun t : ℝ ↦ 1 / Real.log t)) x
    rw [h2.deriv]
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hxm]
    have hl : 0 < Real.log x := Real.log_pos hxm
    positivity

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / Real.log t) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.mem_uIcc] at ht
  have ht1 : 1 < t := by rcases ht with h | h <;> linarith [h.1, h.2]
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos ht1).ne').continuousWithinAt

theorem Li_interval_le_trapezoid {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ≤ (b - a) / 2 * (1 / Real.log a + 1 / Real.log b) := by
  have hsub : Icc a b ⊆ Ioi (1 : ℝ) := fun t ht ↦ lt_of_lt_of_le ha ht.1
  have hconv : ConvexOn ℝ (Icc a b) (fun t : ℝ ↦ 1 / Real.log t) :=
    convexOn_inv_log.subset hsub (convex_Icc a b)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / Real.log t) (Icc a b) := fun t ht ↦ by
    have ht1 : 1 < t := mem_Ioi.mp (hsub ht)
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos ht1).ne').continuousWithinAt
  exact convex_trapezoid_le hab hconv hcont

theorem li_sub_li_le_trapezoid {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IEANTN.li b - IEANTN.li a ≤ (b - a) / 2 * (1 / Real.log a + 1 / Real.log b) := by
  have hb : 2 ≤ b := le_trans ha hab
  rw [li_eq_li_two_add_Li hb, li_eq_li_two_add_Li ha]
  have hadd : IEANTN.Li b - IEANTN.Li a = ∫ t in a..b, 1 / Real.log t := by
    unfold IEANTN.Li
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < a))
      (intervalIntegrable_inv_log (by linarith : 1 < a) (by linarith : 1 < b))
    linarith
  linarith [Li_interval_le_trapezoid (by linarith : 1 < a) hab]

theorem li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : IEANTN.li a ≤ IEANTN.li b := by
  have hb : 2 ≤ b := le_trans ha hab
  rw [li_eq_li_two_add_Li ha, li_eq_li_two_add_Li hb]
  have hadd : IEANTN.Li b - IEANTN.Li a = ∫ t in a..b, 1 / Real.log t := by
    unfold IEANTN.Li
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < a))
      (intervalIntegrable_inv_log (by linarith : 1 < a) (by linarith : 1 < b))
    linarith
  have hnn : 0 ≤ ∫ t in a..b, 1 / Real.log t :=
    intervalIntegral.integral_nonneg hab fun t ht ↦ by
      have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      positivity
  linarith

/-- The integral is nonnegative at the starting point of the quadrature. -/
theorem li_three_nonneg : 0 ≤ li 3 := by
  refine le_trans ?_ (li_mono le_rfl (by norm_num))
  rw [li_two_eq]
  exact setIntegral_nonneg measurableSet_Ioc fun _ ht ↦ (g_mem_Icc ht.1).1

/-- Start with two half-steps on the interval of greatest curvature. -/
theorem li_three_le : li 3 ≤ 2.255 := by
  have h₂ : 1 / log 2 ≤ 1.443 := by
    rw [div_le_iff₀ (log_pos (by norm_num))]; linarith [log_two_gt_d9]
  have h₅ : 1 / log (5 / 2) ≤ 1.092 := by
    rw [div_le_iff₀ (log_pos (by norm_num)), log_div (by norm_num) (by norm_num)]
    linarith [log_five_gt_d9, log_two_lt_d9]
  have h₃ : 1 / log 3 ≤ 0.911 := by
    rw [div_le_iff₀ (log_pos (by norm_num))]; linarith [log_three_gt_d9]
  linarith [li_two_le, li_sub_li_le_trapezoid (a := 2) (b := 5 / 2) le_rfl (by norm_num),
    li_sub_li_le_trapezoid (a := 5 / 2) (b := 3) (by norm_num) (by norm_num)]

/-- Right endpoint lower bound on the increase in `li`. -/
theorem li_sub_li_ge {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b - a) * (1 / log b) ≤ li b - li a := by
  have hb := ha.trans hab
  have hi := intervalIntegrable_inv_log (by linarith : 1 < a) (by linarith : 1 < b)
  have h := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const (c := 1 / log b)) hi (fun t ht ↦
      one_div_le_one_div_of_le (log_pos (by linarith [ht.1]))
        (log_le_log (by linarith [ht.1]) ht.2))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [li_eq_li_two_add_Li hb, li_eq_li_two_add_Li ha, IEANTN.Li, IEANTN.Li]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < a)) hi]

end JY
