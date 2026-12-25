/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Chebyshev

/-!
# The two analytic tools from ButheTheorem2Pi.v1

Extracted from Joshua Pinckard's `LogIntegralCert.lean` in the sibling solution.
These are the principal-value identity through `li_sub_pi_eq` and the `G3` tail,
without the basepoint quadrature, chord bounds or θ hypothesis. Keep the helpers
local to this solution so that spinoff export includes all the required sources.
-/

namespace ButheTransfer

open Real MeasureTheory Set Filter Topology IEANTN

/-! ### Principal value `li` and Stieltjes identity (6.17) -/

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
    simp only [g]
    field_simp
  rw [hg]
  refine ⟨div_nonneg (by linarith) hP.le, (div_le_one hP).mpr ?_⟩
  have : 1 - t⁻¹ = (t - 1) / t := by field_simp
  rw [this, div_le_iff₀ ht] at hl
  nlinarith

theorem measurable_g : Measurable g := by
  unfold g
  fun_prop

theorem integrableOn_g (x : ℝ) : IntegrableOn g (Ioc 0 x) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) measurable_g.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
  have := g_mem_Icc ht.1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], this.2⟩

theorem integral_pole {x ε : ℝ} (hx : 2 ≤ x) (hε : ε ∈ Ioo 0 1) :
    ∫ t in Ioc 0 (1 - ε) ∪ Icc (1 + ε) x, 1 / (t - 1) = log (x - 1) := by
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
    have : (fun t ↦ 1 / log t) = fun t ↦ g t + 1 / (t - 1) := by ext t; simp [g]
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
  have hev : (fun ε ↦ log (x - 1) + (∫ t in Ioc 0 x, g t) - ∫ t in Ioo (1 - ε) (1 + ε), g t)
      =ᶠ[𝓝[>] 0] fun ε ↦ ∫ t in Ioc 0 x \ Ioo (1 - ε) (1 + ε), 1 / log t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    exact (hsplit ε hε).symm
  refine Tendsto.congr' hev ?_
  simpa using (tendsto_const_nhds (x := log (x - 1) + ∫ t in Ioc 0 x, g t)).sub hsmall

theorem integral_g_Ioc_two {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in Ioc 2 x, g t = IEANTN.Li x - log (x - 1) := by
  have hlog : IntervalIntegrable (fun t ↦ 1 / log t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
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

theorem li_eq_li2_add_Li {x : ℝ} (hx : 2 ≤ x) :
    IEANTN.li x = (∫ t in Ioc 0 2, g t) + IEANTN.Li x := by
  have hunion : Ioc (0 : ℝ) x = Ioc 0 2 ∪ Ioc 2 x :=
    (Ioc_union_Ioc_eq_Ioc (by norm_num) hx).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) 2) (Ioc 2 x) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
  have hg := integrableOn_g x
  have hsplit : ∫ t in Ioc 0 x, g t = (∫ t in Ioc 0 2, g t) + ∫ t in Ioc 2 x, g t := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hg.mono_set (Ioc_subset_Ioc_right hx))
      (hg.mono_set (Ioc_subset_Ioc_left (by norm_num)))]
  rw [li_eq hx, hsplit, integral_g_Ioc_two hx]
  ring

theorem continuousOn_inv_log {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / (log t) ^ n) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : (1 : ℝ) < t := by linarith [ht.1]
  have hlog : 0 < log t := log_pos ht1
  have hne : (log t) ^ n ≠ 0 := pow_ne_zero _ hlog.ne'
  exact ((continuousAt_const.div ((continuousAt_log (by linarith)).pow n) hne)).continuousWithinAt

theorem Li_eq {x : ℝ} (hx : 2 ≤ x) :
    Li x = x / log x - 2 / log 2 + ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
  have hint1 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 1) volume 2 x :=
    (continuousOn_inv_log hx 1).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume 2 x :=
    (continuousOn_inv_log hx 2).intervalIntegrable
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun s : ℝ => s / log s) (1 / (log t) ^ 1 - 1 / (log t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have htpos : (0 : ℝ) < t := by linarith [ht.1]
    have hlog : 0 < log t := log_pos (by linarith [ht.1])
    have hL : HasDerivAt log (1 / t) t := by simpa using Real.hasDerivAt_log htpos.ne'
    have hne : log t ≠ 0 := hlog.ne'
    have htne : t ≠ 0 := htpos.ne'
    have h := (hasDerivAt_id t).div hL hne
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  have hsplit := intervalIntegral.integral_sub hint1 hint2
  unfold Li
  simp only [pow_one] at hFTC hsplit hint1 ⊢
  linarith [hFTC, hsplit]

theorem contOn_inv_t_log_sq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    ContinuousOn (fun t : ℝ => (t * (log t) ^ 2)⁻¹) (Set.uIcc x₀ x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hx₀ ht.1
  have hlog : 0 < log t := log_pos ht1
  have hne : t * (log t) ^ 2 ≠ 0 := by positivity
  exact ((continuousAt_id.mul
    ((continuousAt_log (by linarith)).pow 2)).inv₀ hne).continuousWithinAt

theorem intervalIntegrable_theta_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * (log t) ^ 2)) volume x₀ x := by
  simpa [div_eq_mul_inv] using
    Chebyshev.theta_mono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq hx₀ hx)

theorem intervalIntegrable_sub_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Chebyshev.theta t - t) / (t * (log t) ^ 2)) volume x₀ x := by
  have h := (Chebyshev.theta_mono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable (μ := volume) x₀ x)).mul_continuousOn (contOn_inv_t_log_sq hx₀ hx)
  simpa [div_eq_mul_inv] using h

theorem piMinusLi_eq {x : ℝ} (hx : 2 ≤ x) :
    primeCounting x - Li x
      = (Chebyshev.theta x - x) / log x + 2 / log 2
        + ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2) := by
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hli := Li_eq hx
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume 2 x :=
    (continuousOn_inv_log hx 2).intervalIntegrable
  have hcongr : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2))
      = (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (log t) ^ 2))
        - ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_theta_div one_lt_two hx) hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.1]
    have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    field_simp
  unfold primeCounting Li
  rw [hcongr, sub_div]
  unfold Li at hli
  rw [hpi]
  linarith [hli]

/-- Exact Stieltjes identity (6.17) for `li x - π(x)` relative to base point `a`. -/
theorem li_sub_pi_eq {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    li x - primeCounting x
      = (li a - primeCounting a - (a - Chebyshev.theta a) / log a)
        + (x - Chebyshev.theta x) / log x
        + ∫ t in a..x, (t - Chebyshev.theta t) / (t * (log t) ^ 2) := by
  have hx : 2 ≤ x := ha.trans hax
  have h1 := piMinusLi_eq hx
  have h2 := piMinusLi_eq ha
  have hsplit := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_sub_div one_lt_two hx) (intervalIntegrable_sub_div one_lt_two ha)
  have hneg : (∫ t in a..x, (t - Chebyshev.theta t) / (t * (log t) ^ 2))
      = -(∫ t in a..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hx_neg : (x - Chebyshev.theta x) / log x = -((Chebyshev.theta x - x) / log x) := by ring
  have ha_neg : (a - Chebyshev.theta a) / log a = -((Chebyshev.theta a - a) / log a) := by ring
  rw [li_eq_li2_add_Li hx, li_eq_li2_add_Li ha, hneg, hx_neg, ha_neg]
  linarith

/-! ### The `G₃` antiderivative -/

noncomputable def f (t : ℝ) : ℝ := 1 / (√t * log t ^ 2)

theorem f_nonneg (t : ℝ) : 0 ≤ f t := by unfold f; positivity

theorem continuousOn_f {a b : ℝ} (ha : 1 < a) : ContinuousOn f (Icc a b) := by
  intro t ht
  have h1 : 1 < t := lt_of_lt_of_le ha ht.1
  have hl := log_pos h1
  have hs : 0 < √t := sqrt_pos.mpr (by linarith)
  have hne : √t * log t ^ 2 ≠ 0 := by positivity
  exact (continuousAt_const.div (continuous_sqrt.continuousAt.mul
    ((continuousAt_log (by linarith)).pow 2)) hne).continuousWithinAt

theorem intervalIntegrable_f {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact continuousOn_f ha)

theorem integral_f_le {G G' : ℝ → ℝ} {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (G' t) t) (h : ∀ t ∈ Icc a b, f t ≤ G' t) :
    ∫ t in a..b, f t ≤ G b - G a :=
  intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hG t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    ((continuousOn_f ha).integrableOn_compact isCompact_Icc)
    (fun t ht ↦ h t (Ioo_subset_Icc_self ht))

/-- Tight 3-term antiderivative `G₃(t) = (2√t / log² t) (1 + 4 / log t + 48 / log² t)`, whose
derivative exceeds `1 / (√t log² t)` on `[e¹⁶, ∞)`. -/
noncomputable def G3 (t : ℝ) : ℝ :=
  2 * √t / log t ^ 2 * (1 + 4 / log t + 48 / log t ^ 2)

theorem hasDerivAt_G3 {t : ℝ} (ht : 1 < t) :
    HasDerivAt G3 (f t + (24 * log t - 384) / (√t * log t ^ 5)) t := by
  have h0 : 0 < t := by linarith
  have hl := log_pos ht
  have hs : 0 < √t := sqrt_pos.mpr h0
  have hsq : √t ^ 2 = t := sq_sqrt h0.le
  have hL := Real.hasDerivAt_log h0.ne'
  have hS := Real.hasDerivAt_sqrt h0.ne'
  have hfac1 : HasDerivAt (fun u : ℝ => 2 * √u / log u ^ 2)
      ((2 * (2 * √t)⁻¹ * log t ^ 2 - 2 * √t * (2 * log t * t⁻¹)) / (log t ^ 2) ^ 2) t := by
    have := (hS.const_mul 2).div (hL.pow 2) (pow_ne_zero 2 hl.ne')
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply]; ring
  have hfac2 : HasDerivAt (fun u : ℝ => 1 + 4 / log u + 48 / log u ^ 2)
      ((-4 * t⁻¹) / log t ^ 2 + (-48 * (2 * log t * t⁻¹)) / (log t ^ 2) ^ 2) t := by
    have h1 := ((hasDerivAt_const t (4 : ℝ)).div hL hl.ne').const_add 1
    have h2 := (hasDerivAt_const t (48 : ℝ)).div (hL.pow 2) (pow_ne_zero 2 hl.ne')
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.pow_apply]; ring
  refine (hfac1.mul hfac2).congr_deriv ?_
  unfold f
  rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [hsq]]
  field_simp
  ring

theorem tail_G3 {a b : ℝ} (ha : exp 16 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, f t ≤ G3 b - G3 a := by
  have h1 : 1 < a := lt_of_lt_of_le (one_lt_exp_iff.mpr (by norm_num)) ha
  refine integral_f_le h1 hab (fun t ht ↦ hasDerivAt_G3 (lt_of_lt_of_le h1 ht.1)) fun t ht ↦ ?_
  have ht1 : 1 < t := lt_of_lt_of_le h1 ht.1
  have hl : 16 ≤ log t := (le_log_iff_exp_le (by linarith)).mpr (ha.trans ht.1)
  have : 0 ≤ (24 * log t - 384) / (√t * log t ^ 5) :=
    div_nonneg (by linarith) (by positivity)
  linarith

end ButheTransfer
