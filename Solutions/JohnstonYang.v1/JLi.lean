/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import IEANTN.Nodes.JohnstonYang.v1.Conclusions
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Pole subtraction and upper bounds for `li` from Joshua Pinckard's
`Solutions/ButheNumericsPi.v1/LogIntegral.lean`. -/

namespace JClass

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

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / Real.log t) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.mem_uIcc] at ht
  have ht1 : 1 < t := by rcases ht with h | h <;> linarith [h.1, h.2]
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos ht1).ne').continuousWithinAt

end JClass
