/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant, Terence Tao (Stieltjes identity)
-/
import IEANTN.Nodes.Buthe.v3.Conclusions
import Mathlib

/-!
# Reduction of `Buthe.v3` to full weighted moments

The `li`, Stieltjes, partial summation and elementary integrability lemmas and the final
normalization below are adapted from `Solutions/Buthe.v5/Solution.lean`, including
the Stieltjes identity from `Solutions/FKS2.v2`. The remaining modules supply the inputs
to `of_primitive`.
-/

open Real MeasureTheory Set Filter Topology IEANTN
namespace Buthe.Weighted

/-! ### `li`, from `Solutions/ButheNumerics.v3` (Teddy Tennant, XBTDMT), unchanged -/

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

/-- `∫ 1 / (t - 1)` over the two sides of the pole, which is where the principal value comes from:
the two `log ε` cancel. -/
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

/-- The principal value `li x` is `log (x - 1)` plus an honest integral of the bounded `g`. -/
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

/-- `∫ (2, x] g = Li x − log (x − 1)`: on `[2, x]` the pole term integrates exactly. (The same
computation as inside `ButheNumerics.v2.Dev.Li_le_li`.) -/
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

/-! ### The Stieltjes identity, from `Solutions/FKS2.v2/Stieltjes.lean`, unchanged -/

theorem continuousOn_inv_log {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / (log t) ^ n) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : (1 : ℝ) < t := by linarith [ht.1]
  have hlog : 0 < log t := log_pos ht1
  have hne : (log t) ^ n ≠ 0 := pow_ne_zero _ hlog.ne'
  exact ((continuousAt_const.div ((continuousAt_log (by linarith)).pow n) hne)).continuousWithinAt

/-- `Li(x) = x/log x - 2/log 2 + ∫₂ˣ dt/log²t`, by parts. -/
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

/-- **The Stieltjes identity**: `π(x) − Li(x)` in terms of `θ`. -/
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


/-- The Stieltjes identity relative to a base point `x₀`, the paper's displayed rewrite. -/
theorem piMinusLi_sub {x₀ x : ℝ} (hx₀ : 2 ≤ x₀) (hx : x₀ ≤ x) :
    primeCounting x - Li x
      = (primeCounting x₀ - Li x₀ - (Chebyshev.theta x₀ - x₀) / log x₀)
        + (Chebyshev.theta x - x) / log x
        + ∫ t in x₀..x, (Chebyshev.theta t - t) / (t * (log t) ^ 2) := by
  have hx2 : (2 : ℝ) ≤ x := le_trans hx₀ hx
  have h1 := piMinusLi_eq hx2
  have h2 := piMinusLi_eq hx₀
  have hsplit := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_sub_div one_lt_two hx2) (intervalIntegrable_sub_div one_lt_two hx₀)
  linarith

/-! ### The integral bound -/

/-- The integrand of (6.14). -/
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

/-- The right side of (6.14). -/
noncomputable def G (t : ℝ) : ℝ := 2 * √t / log t ^ 2 * (1 + 5 / log t)
/-- `li − Li` is constant on `[2, ∞)`. -/
theorem li_sub_Li {x : ℝ} (hx : 2 ≤ x) : li x - Li x = ∫ t in Ioc 0 2, g t := by
  rw [li_eq hx, ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) hx,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_right hx))
      ((integrableOn_g x).mono_set (Ioc_subset_Ioc_left (by norm_num))),
    integral_g_Ioc_two hx]
  ring

/-- (6.17), solved for `li x − π x`. -/
theorem li_sub_pi {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    li x - primeCounting x = (x - Chebyshev.theta x) / log x
      + (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2)) - Buthe.v2.lemma3A a := by
  have h := piMinusLi_sub ha hax
  have h1 := li_sub_Li (ha.trans hax)
  have h2 := li_sub_Li ha
  have hneg : (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2))
      = -∫ t in a..x, (Chebyshev.theta t - t) / (t * log t ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    ext t
    ring
  have e1 : (x - Chebyshev.theta x) / log x = -((Chebyshev.theta x - x) / log x) := by ring
  have e2 : (a - Chebyshev.theta a) / log a = -((Chebyshev.theta a - a) / log a) := by ring
  unfold Buthe.v2.lemma3A
  rw [hneg, e1, e2]
  linarith

theorem integrand_eq {t : ℝ} (ht : 1 < t) :
    (t - Chebyshev.theta t) / (t * log t ^ 2) = (t - Chebyshev.theta t) / √t * f t := by
  have h0 : 0 < t := by linarith
  have hl := log_pos ht
  have hs : 0 < √t := sqrt_pos.mpr h0
  have hst : √t * √t = t := mul_self_sqrt h0.le
  unfold f
  rw [div_mul_div_comm, mul_one, ← mul_assoc, hst]

/-! ### Splitting the integral in (6.17) -/

noncomputable def E (t : ℝ) : ℝ := (t - Chebyshev.theta t) / (t * log t ^ 2)

private theorem intervalIntegrable_E {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) :
    IntervalIntegrable E volume a x := by
  have hi := (intervalIntegrable_sub_div ha hax).neg
  change IntervalIntegrable (fun t => -((Chebyshev.theta t - t) / (t * log t ^ 2))) volume a x at hi
  simp only [← neg_div, neg_sub] at hi
  exact hi
/-- The usual pointwise majorization, used only where the bound on `∫ f` is good enough. -/
private theorem compare_integrals {a x c C : ℝ} (ha : 1 < a) (hax : a ≤ x)
    (h : ∀ t ∈ Icc a x, c ≤ (t - Chebyshev.theta t) / √t ∧ (t - Chebyshev.theta t) / √t ≤ C) :
    c * (∫ t in a..x, f t) ≤ (∫ t in a..x, E t) ∧
    (∫ t in a..x, E t) ≤ C * (∫ t in a..x, f t) := by
  have hi := intervalIntegrable_E ha hax
  have hf := intervalIntegrable_f ha hax
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on hax (hf.const_mul c) hi fun t ht ↦ ?_
    rw [E, integrand_eq (ha.trans_le ht.1)]
    exact mul_le_mul_of_nonneg_right (h t ht).1 (f_nonneg t)
  · refine intervalIntegral.integral_mono_on hax hi (hf.const_mul C) fun t ht ↦ ?_
    rw [E, integrand_eq (ha.trans_le ht.1)]
    exact mul_le_mul_of_nonneg_right (h t ht).2 (f_nonneg t)

/-! ### Weighted moments and truncation -/

noncomputable def M (K : ℝ → ℝ) (s : ℝ) : ℝ := K s * √s
noncomputable def H (K : ℝ → ℝ) (y s : ℝ) : ℝ :=
  K s * ((y*s - Chebyshev.theta (y*s)) / √y)

structure Kernel (K : ℝ → ℝ) : Prop where
  measurable : Measurable K
  bounds : ∀ s ∈ Icc 0 1, 0 ≤ K s ∧ K s ≤ 0.72 ∧ s * K s ≤ 0.105
  mass : 0.100375 ≤ ∫ s in (0 : ℝ)..1, M K s

variable {K : ℝ → ℝ} {y u : ℝ}

theorem H_bounds (k : Kernel K) (hy : 0 < y) {s : ℝ} (hs : s ∈ Icc 0 1) :
    -(0.288 * √y) * s ≤ H K y s ∧ H K y s ≤ (0.72 * √y) * s := by
  obtain ⟨hk, hk', _⟩ := k.bounds s hs
  have hs0 := hs.1
  have h4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have hp := mul_nonneg hy.le hs0
  have hb := (Chebyshev.theta_le_log4_mul_x hp).trans (mul_le_mul_of_nonneg_right h4 hp)
  have hr := sqrt_pos.mpr hy
  unfold H
  rw [← mul_div_assoc, le_div_iff₀ hr, div_le_iff₀ hr]
  constructor
  · calc
      _ = (0.72:ℝ) * (-0.4 * (y*s)) := by
        linear_combination -0.288 * s * (sq_sqrt hy.le)
      _ ≤ K s * (-0.4 * (y*s)) := mul_le_mul_of_nonpos_right hk' (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk
  · calc
      _ ≤ K s * (y*s) := mul_le_mul_of_nonneg_left (sub_le_self _ (Chebyshev.theta_nonneg _)) hk
      _ ≤ 0.72 * (y*s) := mul_le_mul_of_nonneg_right hk' hp
      _ = _ := by linear_combination -0.72 * s * (sq_sqrt hy.le)

theorem H_int (k : Kernel K) (hy : 0 < y) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : IntervalIntegrable (H K y) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]
  have hm : Measurable (H K y) := by
    have := k.measurable
    have := Chebyshev.theta_mono.measurable
    unfold H
    fun_prop
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable (0.72 * √y) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
  have hs1 := hs.2.trans hr
  obtain ⟨lo, up⟩ := H_bounds k hy (s := s) ⟨hl.trans hs.1, hs1⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · nlinarith [sqrt_nonneg y]
  · nlinarith [sqrt_nonneg y]

theorem M_int (k : Kernel K) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r)
    (hr : r ≤ 1) : IntervalIntegrable (M K) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlr]
  have hm : Measurable (M K) := k.measurable.mul continuous_sqrt.measurable
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable 0.72 ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
  have hs1 := hs.2.trans hr
  obtain ⟨h0, hu, _⟩ := k.bounds s ⟨hl.trans hs.1, hs1⟩
  rw [Real.norm_eq_abs, M, abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right h0 (sqrt_le_iff.mpr ⟨by norm_num, by simpa using hs1⟩)).trans hu

theorem truncate (k : Kernel K) (hy : 0 < y) (hu : 0 ≤ u) (hu' : u ≤ 0.002)
    (hpow : √y * u^2 ≤ 0.01) :
    (∫ s in 0..u, M K s) ≤ 0.00008 ∧
    -0.00144 ≤ (∫ s in 0..u, H K y s) ∧ (∫ s in 0..u, H K y s) ≤ 0.0036 := by
  have hu1 : u ≤ 1 := by linarith
  have hi := H_int k hy le_rfl hu hu1
  have hid := continuous_id.intervalIntegrable (μ := volume) (0 : ℝ) u
  constructor
  · calc
      _ ≤ ∫ _s in 0..u, (0.72:ℝ) * 0.05 := by
        refine intervalIntegral.integral_mono_on hu (M_int k le_rfl hu hu1)
          intervalIntegrable_const fun s hs ↦ ?_
        exact mul_le_mul (k.bounds s ⟨hs.1, hs.2.trans hu1⟩).2.1
          (sqrt_le_iff.mpr ⟨by norm_num, by linarith [hs.2]⟩) (sqrt_nonneg _) (by norm_num)
      _ ≤ _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; linarith
  constructor
  · calc
      _ ≤ ∫ s in 0..u, -(0.288 * √y) * s := by
        rw [intervalIntegral.integral_const_mul, integral_id]; linarith
      _ ≤ _ := intervalIntegral.integral_mono_on hu (hid.const_mul _) hi fun s hs ↦
        (H_bounds k hy ⟨hs.1, hs.2.trans hu1⟩).1
  · calc
      _ ≤ ∫ s in 0..u, (0.72 * √y) * s :=
        intervalIntegral.integral_mono_on hu hi (hid.const_mul _) fun s hs ↦
          (H_bounds k hy ⟨hs.1, hs.2.trans hu1⟩).2
      _ ≤ _ := by rw [intervalIntegral.integral_const_mul, integral_id]; linarith

/-! ### Pointwise comparison, rescaling and integration -/

private theorem pointwise (k : Kernel K) {s D σ : ℝ} (hy : 0 < y)
    (hs : s ∈ Icc 0 1) (ht : 1 < y*s)
    (h : 0 ≤ σ * (D - (y*s - Chebyshev.theta (y*s)) / √(y*s))) :
    √y * (σ * (D * M K s - H K y s)) ≤
      0.105 * log y ^ 2 * y * (σ * (D * f (y*s) - E (y*s))) := by
  have ht' : 0 < y*s := by linarith
  have hr := sqrt_pos.mpr hy
  have ht'' := sqrt_pos.mpr ht'
  have hlt := log_pos ht
  have hys := mul_le_of_le_one_right hy.le hs.2
  have hk := k.bounds s hs
  have hw : K s * (y*s * log (y*s)^2) ≤ 0.105 * log y ^ 2 * y := by
    calc
      _ = s * K s * log (y*s)^2 * y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hk.2.2 (pow_le_pow_left₀ hlt.le (log_le_log ht' hys) 2)
          (sq_nonneg _) (by norm_num)) hy.le
  have hpos : 0 ≤ σ * (D * f (y*s) - E (y*s)) := by
    rw [E, integrand_eq ht, ← sub_mul, ← mul_assoc]
    exact mul_nonneg h (f_nonneg _)
  have hf : y*s * log (y*s)^2 * f (y*s) = √(y*s) := by
    unfold f
    field_simp
    rw [sq_sqrt ht'.le]
  have he : y*s * log (y*s)^2 * E (y*s) = y*s - Chebyshev.theta (y*s) := by
    unfold E
    exact mul_div_cancel₀ _ (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw hpos)
  rw [mul_assoc (K s), mul_left_comm (y*s * log (y*s)^2) σ, mul_sub (y*s * log (y*s)^2),
    mul_left_comm (y*s * log (y*s)^2) D, hf, he, sqrt_mul hy.le]
  unfold M H
  field_simp

private theorem rescale_int {g : ℝ → ℝ} {a : ℝ} (hy : 0 < y)
    (hi : IntervalIntegrable g volume a y) :
    IntervalIntegrable (fun s => g (y*s)) volume (a/y) 1 := by
  simpa [div_self hy.ne'] using hi.comp_mul_left (c := y)

private theorem rescale {a : ℝ} (hy : 0 < y) (g : ℝ → ℝ) :
    (∫ s in a/y..1, g (y*s)) = y⁻¹ * (∫ t in a..y, g t) := by
  rw [intervalIntegral.integral_comp_mul_left g hy.ne', mul_div_cancel₀ _ hy.ne',
    mul_one, smul_eq_mul]

/-- The sign is +1 on the upper side and -1 on the lower. No division by an error
constant is used: the lower bound applies even when `c = 0`. -/
theorem savings (k : Kernel K) {a D σ : ℝ} (ha : 1 < a) (hay : a ≤ y)
    (h : ∀ t ∈ Icc a y, 0 ≤ σ * (D - (t - Chebyshev.theta t) / √t)) :
    √y * (σ * (D * (∫ s in a/y..1, M K s) - ∫ s in a/y..1, H K y s)) ≤
      0.105 * log y ^ 2 * (σ * (D * (∫ t in a..y, f t) - ∫ t in a..y, E t)) := by
  have hy : 0 < y := by linarith
  have hu : 0 ≤ a/y := div_nonneg (by linarith) hy.le
  have hu1 := (div_le_one hy).mpr hay
  have hi := M_int k hu hu1 le_rfl
  have hj := H_int k hy hu hu1 le_rfl
  have hf := rescale_int hy (intervalIntegrable_f ha hay)
  have he := rescale_int hy (intervalIntegrable_E ha hay)
  have hpoint (s : ℝ) (hs : s ∈ Icc (a/y) 1) :
      √y * (σ * (D * M K s - H K y s)) ≤
        0.105 * log y ^ 2 * y * (σ * (D * f (y*s) - E (y*s))) := by
    have hys : a ≤ y*s := by rw [mul_comm]; exact (div_le_iff₀ hy).mp hs.1
    exact pointwise k hy ⟨hu.trans hs.1, hs.2⟩ (ha.trans_le hys)
      (h _ ⟨hys, mul_le_of_le_one_right hy.le hs.2⟩)
  have ht := intervalIntegral.integral_mono_on hu1
    ((((hi.const_mul D).sub hj).const_mul σ).const_mul (√y))
    ((((hf.const_mul D).sub he).const_mul σ).const_mul (0.105 * log y ^ 2 * y)) hpoint
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi.const_mul D) hj,
    intervalIntegral.integral_sub (hf.const_mul D) he, rescale hy f, rescale hy E] at ht
  refine ht.trans_eq ?_
  field_simp

noncomputable def β (y : ℝ) : ℝ := if log y < 22 then 0.297 else 0.12

/-- A bound on the full weighted integral, *before* truncation or using an upper
pointwise constant. This is the arithmetic cancellation input. -/
def Moments (K : ℝ → ℝ) : Prop := ∀ y ∈ Icc (exp 16) (exp 30),
    0.043 ≤ (∫ s in (0:ℝ)..1, H K y s) ∧
    (∫ s in (0:ℝ)..1, H K y s) ≤
      if log y < 22 then 1.04 * (∫ s in (0:ℝ)..1, M K s) + 0.0185
      else 1.48 * (∫ s in (0:ℝ)..1, M K s) + 0.007

private theorem truncated_margins (k : Kernel K) (mom : Moments K)
    (hy : y ∈ Icc (exp 16) (exp 30)) (hu : 0 ≤ u) (hu' : u ≤ 0.002)
    (hpow : √y * u^2 ≤ 0.01) {c C : ℝ} (hc : c ≤ 0) (hC : 1.8 ≤ C) :
    let m := ∫ s in u..1, M K s
    let n := ∫ s in u..1, H K y s
    (-c) * (0.105 * β y) ≤ -1 * (c * m - n) ∧ C * (0.105 * β y) ≤ C * m - n := by
  have hy0 := (exp_pos _).trans_le hy.1
  have hu1 : u ≤ 1 := by linarith
  obtain ⟨m₀, n₀, n₁⟩ := truncate k hy0 hu hu' hpow
  have hm := intervalIntegral.integral_add_adjacent_intervals (M_int k le_rfl hu hu1)
    (M_int k hu hu1 le_rfl)
  have hn := intervalIntegral.integral_add_adjacent_intervals (H_int k hy0 le_rfl hu hu1)
    (H_int k hy0 hu hu1 le_rfl)
  obtain ⟨lo, hi⟩ := mom y hy
  have mass := k.mass
  have hb : β y ≤ 0.297 := by unfold β; split <;> norm_num
  have hdiff : 0 ≤ (∫ s in u..1, M K s) - 0.105 * β y := by linarith only [hb, mass, hm, m₀]
  constructor
  · linarith only [hn, lo, n₁, mul_nonpos_of_nonpos_of_nonneg hc hdiff]
  · have h := mul_le_mul_of_nonneg_right hC hdiff
    unfold β at h ⊢
    split_ifs at h hi ⊢ <;> linarith only [hm, hn, mass, hi, m₀, n₀, h]

/-- From an elementary calculus bound on the shortfall of `G` and the full moments,
pay for the shortfall on both sides of the estimate. -/
theorem weighted_comparison (k : Kernel K) (mom : Moments K) {a c C : ℝ}
    (ha : 1 < a) (hay : a ≤ y) (hy : y ∈ Icc (exp 16) (exp 30))
    (hu : a/y ≤ 0.002) (hpow : √y * (a/y)^2 ≤ 0.01) (hc : c ≤ 0) (hC : 1.8 ≤ C)
    (h : ∀ t ∈ Icc a y, c ≤ (t - Chebyshev.theta t) / √t ∧ (t - Chebyshev.theta t) / √t ≤ C)
    (hF : (∫ t in a..y, f t) - G y ≤ β y * √y / log y ^ 2) :
    c * G y ≤ (∫ t in a..y, E t) ∧ (∫ t in a..y, E t) ≤ C * G y := by
  have hy0 := (exp_pos _).trans_le hy.1
  have hl := log_pos (ha.trans_le hay)
  obtain ⟨l, r⟩ := truncated_margins k mom hy (div_nonneg (by linarith) hy0.le) hu hpow hc hC
  have lo := savings k (D := c) (σ := -1) ha hay (fun t ht ↦ by linarith [(h t ht).1])
  have up := savings k (D := C) (σ := 1) ha hay (fun t ht ↦ by linarith [(h t ht).2])
  have hl' := (mul_le_mul_of_nonneg_left l (sqrt_nonneg y)).trans lo
  rw [one_mul, one_mul] at up
  have hu' := (mul_le_mul_of_nonneg_left r (sqrt_nonneg y)).trans up
  have hf := (le_div_iff₀ (sq_pos_of_pos hl)).mp hF
  have hpos : 0 < 0.105 * log y ^ 2 := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [hl', mul_le_mul_of_nonpos_left hf hc]
  · apply le_of_mul_le_mul_left _ hpos
    linarith only [hu', mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ C)]

/-! ### Elementary calculus of the excess -/

theorem hasDerivAt_G {t : ℝ} (ht : 1 < t) :
    HasDerivAt G (f t + (log t - 30) / (√t * log t ^ 4)) t := by
  have h0 : 0 < t := by linarith
  have hl := log_pos ht
  have hs : 0 < √t := sqrt_pos.mpr h0
  have hsq : √t ^ 2 = t := sq_sqrt h0.le
  have hL := Real.hasDerivAt_log h0.ne'
  have hS := Real.hasDerivAt_sqrt h0.ne'
  have h := ((hS.const_mul 2).div (hL.pow 2) (pow_ne_zero 2 hl.ne')).mul
    (((hasDerivAt_const t (5 : ℝ)).div hL hl.ne').const_add 1)
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply]
  unfold f
  rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [hsq]]
  field_simp
  ring
private theorem exp_nat_lower (n : ℕ) : 2.7182818283 ^ n ≤ exp n := by
  simpa only [← exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

private theorem exp_nat_upper (n : ℕ) : exp n ≤ 2.7182818286 ^ n := by
  simpa only [← exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n

theorem witness₁_le : 3593310 ≤ exp 16 := by
  have h := exp_nat_lower 16
  norm_num at h
  linarith

theorem exp16_le : exp 16 ≤ 10 ^ 7 := by
  have h := exp_nat_upper 16
  norm_num at h
  linarith

private theorem witness₂_le_exp18 : 36917098 ≤ exp 18 := by
  have h := exp_nat_lower 18
  norm_num at h
  linarith

noncomputable def F (x : ℝ) : ℝ := ∫ t in (12:ℝ)..x, f t
noncomputable def D (L : ℝ) : ℝ := F (exp L) - G (exp L)

private theorem F_sub {a b : ℝ} (ha : 12 ≤ a) (hb : 12 ≤ b) :
    F b - F a = ∫ t in a..b, f t :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_f (by norm_num) hb)
    (intervalIntegrable_f (by norm_num) ha)

private theorem F_mono : MonotoneOn F (Ici 12) := by
  intro a ha b hb hab
  rw [← sub_nonneg, F_sub ha hb]
  exact intervalIntegral.integral_nonneg hab fun t _ ↦ f_nonneg t

private theorem F_nonneg {a : ℝ} (ha : 12 ≤ a) : 0 ≤ F a :=
  intervalIntegral.integral_nonneg ha fun t _ ↦ f_nonneg t

private theorem deriv_F {x : ℝ} (hx : 12 ≤ x) : HasDerivAt F (f x) x := by
  have hc : ∀ t ∈ Ioi (1:ℝ), ContinuousAt f t := by
    intro t ht
    have hl := log_pos ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    exact continuousAt_const.div (continuous_sqrt.continuousAt.mul
      ((continuousAt_log hp.ne').pow 2)) (by positivity)
  have hx' : x ∈ Ioi (1:ℝ) := by exact show 1 < x by linarith
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_f (by norm_num) hx)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc _ hx') (hc _ hx')

private theorem deriv_D {L : ℝ} (hL : 16 ≤ L) :
    HasDerivAt D ((30-L) * exp (L/2) / L^4) L := by
  have hx : 12 ≤ exp L := le_trans (by linarith [witness₁_le] : (12:ℝ) ≤ exp 16)
    (exp_le_exp.mpr hL)
  refine (((deriv_F hx).sub (hasDerivAt_G (by linarith : 1 < exp L))).comp L
    (Real.hasDerivAt_exp L)).congr_deriv ?_
  rw [log_exp, exp_half]
  have : 0 < L := by linarith
  have h : 0 < √(exp L) := by positivity
  field_simp
  linear_combination (L-30) * (sq_sqrt (exp_pos L).le)

private theorem mono_of_deriv {p p' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt p (p' t) t) (hn : ∀ t ∈ Icc a b, 0 ≤ p' t) :
    p a ≤ p b := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (f' := p') (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hn t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem D_mono : MonotoneOn D (Icc 16 30) := by
  intro a ha b hb hab
  refine mono_of_deriv (p' := fun t ↦ (30-t) * exp (t/2) / t^4) hab
    (fun t ht ↦ deriv_D (ha.1.trans ht.1)) fun t ht ↦ ?_
  have := sub_nonneg.mpr (ht.2.trans hb.2)
  positivity

private theorem D_anti : AntitoneOn D (Ici 30) := by
  intro a ha b _ hab
  apply neg_le_neg_iff.mp
  refine mono_of_deriv (p := fun t ↦ -D t) (p' := fun t ↦ -((30-t) * exp (t/2) / t^4)) hab
    (fun t ht ↦ (deriv_D (show 16 ≤ t from le_trans (by norm_num : (16:ℝ) ≤ 30)
      (le_trans ha ht.1))).neg) fun t ht ↦ ?_
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_trans ha ht.1)) (exp_pos _).le)
    (by positivity))

private theorem D_bound {u b L : ℝ} (hu : 16 ≤ u) (hb : 0 ≤ b) (hL : u ≤ L)
    (h₀ : D u ≤ b * exp (u/2) / u^2) (hs : 30-u ≤ b * (u^2 / 2 - 2*u)) :
    D L ≤ b * exp (L/2) / L^2 := by
  have ht (t : ℝ) (h : t ∈ Icc u L) : 0 < t := by linarith [h.1]
  refine sub_nonneg.mp ((sub_nonneg.mpr h₀).trans ?_)
  refine mono_of_deriv (p := fun t ↦ b * exp (t/2) / t^2 - D t)
    (p' := fun t ↦ ((b * (t^2 / 2 - 2*t) - (30-t)) * exp (t/2) / t^4)) hL ?_ ?_
  · intro t h
    have hpos := ht t h
    refine (((((hasDerivAt_id' t).div_const 2).exp.const_mul b).div
      ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 hpos.ne')).sub (deriv_D (hu.trans h.1))).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp
    ring
  · intro t h
    have h' : u^2 / 2 - 2*u ≤ t^2 / 2 - 2*t := by
      nlinarith [h.1]
    have : 0 ≤ b * (t^2 / 2 - 2*t) - (30-t) := by
      linarith [mul_le_mul_of_nonneg_left h' hb, h.1]
    positivity

/-- The only explicit numerical comparisons involving integrals in our hypotheses.
Each concerns the elementary integral `F` at a fixed endpoint. -/
structure Endpoints : Prop where
  small : D 16 ≤ 0.297 * exp (16/2) / 16^2
  large : D 22 ≤ 0.12 * exp (22/2) / 22^2
  initial : D 16 ≤ F (exp 12 / 10)
  terminal : D 30 ≤ F 36917098

structure Witnesses : Prop where
  small : 1.8 ≤ (302830 - Chebyshev.theta 302830) / √302830
  large : 1.8 ≤ (36917098 - Chebyshev.theta 36917098) / √36917098

private theorem exp_four_mul (z : ℝ) : exp (4*z) = exp z ^ 4 := by
  simpa using exp_nat_mul z 4

/-- A global envelope for the factor `(30-L) * exp (L/8)`, tangent at `L=22`. -/
private theorem envelope (L : ℝ) : (30-L) * exp (L/8) ≤ 128 := by
  have h : exp (22/8) ≤ 16 := by
    by_contra! hn
    have hh := pow_lt_pow_left₀ hn (by norm_num) (show 4 ≠ 0 by decide)
    rw [← exp_four_mul, show (4:ℝ)*(22/8) = 11 by norm_num] at hh
    have hu := exp_nat_upper 11
    norm_num at hu
    linarith
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp ((22-L)/8)) (exp_pos (L/8)).le
  rw [← exp_add, show (22-L)/8 + L/8 = 22/8 by ring] at h₁
  linarith

private theorem log10_bounds : (2.25:ℝ) ≤ log 10 ∧ log 10 ≤ 3 := by
  rw [show (10:ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  constructor
  · linarith [log_two_gt_d9, log_five_gt_d9]
  · linarith [log_two_lt_d9, log_five_lt_d9]

private noncomputable def R (L : ℝ) := 3/4 * L - log 10

private theorem R_lower {L : ℝ} (hL : 16 ≤ L) : 12 ≤ exp (R L) := by
  have h₃ := exp_nat_lower 3
  norm_num at h₃
  refine le_trans (by linarith : 12 ≤ exp 3) (exp_le_exp.mpr ?_)
  unfold R
  linarith [log10_bounds.2]

private theorem scale_deriv {L : ℝ} (hL : 16 ≤ L) (hL' : L ≤ 30) :
    (30-L) * exp (L/2) / L^4 ≤ (3/4) * exp (R L / 2) / (R L)^2 := by
  have hR : 0 < R L := by unfold R; linarith [log10_bounds.2]
  have hR' : R L ≤ 0.675 * L := by unfold R; linarith [log10_bounds.1]
  have hR'' := pow_le_pow_left₀ hR.le hR' 2
  have ht : 0 < L := by linarith
  have he : exp (log 10 / 2) ≤ 3.2 := by
    rw [exp_half, exp_log (by norm_num)]
    exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have splitexp : exp (L/2) = exp (L/8) * exp (log 10 / 2) * exp (R L / 2) := by
    rw [← exp_add, ← exp_add]
    unfold R
    congr 1
    ring
  have hen : (30-L) * exp (L/2) ≤ 128 * 3.2 * exp (R L / 2) := by
    rw [splitexp, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (envelope L) he (exp_pos _).le
      (by norm_num)) (exp_pos _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul hen hR'' (sq_nonneg _) (by positivity)).trans ?_
  have h₀ : (256:ℝ) ≤ L^2 := by nlinarith
  have h₁ : 128 * 3.2 * (0.675 * L)^2 ≤ 3/4 * L^4 := by
    nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg L)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos (R L / 2)).le]

private theorem scale_bound (e : Endpoints) {L : ℝ} (hL : L ∈ Icc 16 30) :
    D L ≤ F (exp (R L)) := by
  have he : exp (R 16) = exp 12 / 10 := by
    rw [R, exp_sub, exp_log (by norm_num)]
    norm_num
  have h₀ := e.initial
  rw [← he] at h₀
  refine sub_nonneg.mp ((sub_nonneg.mpr h₀).trans ?_)
  refine mono_of_deriv (p := fun t ↦ F (exp (R t)) - D t)
    (p' := fun t ↦ (3/4) * exp (R t/2) / (R t)^2 - (30-t) * exp (t/2) / t^4)
    hL.1 ?_ (fun t ht ↦ sub_nonneg.mpr (scale_deriv ht.1 (ht.2.trans hL.2)))
  intro t ht
  have hR : HasDerivAt R (3/4) t := by
    unfold R
    have d := (((hasDerivAt_id' t).const_mul ((3:ℝ)/4)).sub_const (log 10))
    rw [mul_one] at d
    exact d
  have h₁ : HasDerivAt (fun z ↦ F (exp (R z))) ((3/4) * exp (R t/2) / (R t)^2) t := by
    refine ((deriv_F (R_lower ht.1)).comp t hR.exp).congr_deriv ?_
    have hR0 : 0 < R t := by unfold R; linarith [ht.1, log10_bounds.2]
    simp only [f, log_exp, exp_half]
    have hs : 0 < √(exp (R t)) := by positivity
    field_simp
    rw [sq_sqrt (exp_pos _).le]
  exact h₁.sub (deriv_D ht.1)

private theorem cutoff {a : ℝ} (e : Endpoints) (hy : y ∈ Icc (exp 16) (exp 30))
    (ha : 12 ≤ a) (hd : F a < D (log y)) :
    a/y ≤ 0.002 ∧ √y * (a/y)^2 ≤ 0.01 ∧
      (a ≤ 302830 ∧ 302830 ≤ y ∨ a ≤ 36917098 ∧ 36917098 ≤ y) := by
  have hy0 := (exp_pos _).trans_le hy.1
  have hL : log y ∈ Icc (16:ℝ) 30 :=
    ⟨(le_log_iff_exp_le hy0).mpr hy.1, (log_le_iff_le_exp hy0).mpr hy.2⟩
  have hs : a ≤ exp (R (log y)) := by
    by_contra! h
    exact (hd.trans_le (scale_bound e hL)).not_ge (F_mono (R_lower hL.1) ha h.le)
  have hu : a/y ≤ exp (-(log y / 4)) / 10 := by
    refine (div_le_div_of_nonneg_right hs hy0.le).trans_eq ?_
    rw [R, exp_sub, exp_log (by norm_num), div_right_comm, ← exp_log hy0, log_exp,
      ← exp_sub, show 3/4 * log y - log y = -(log y / 4) by ring]
  constructor
  · refine hu.trans ?_
    rw [exp_neg]
    have h₄ := exp_nat_lower 4
    norm_num at h₄
    have h₅ : 50 ≤ exp (log y / 4) := le_trans (by linarith : 50 ≤ exp 4)
      (exp_le_exp.mpr (by linarith [hL.1]))
    rw [div_le_iff₀ (by norm_num), inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith
  constructor
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (by linarith) hy0.le) hu 2) (sqrt_nonneg y)).trans_eq ?_
    have he : √y = exp (log y / 2) := by rw [exp_half, exp_log hy0]
    rw [he, div_pow, ← exp_nat_mul, ← mul_div_assoc, ← exp_add]
    norm_num [show log y / 2 + 2 * -(log y / 4) = 0 by ring]
    ring
  rcases le_total (log y) 18 with h | h
  · left
    refine ⟨hs.trans ?_, (le_trans (by norm_num) witness₁_le).trans hy.1⟩
    rw [R, exp_sub, exp_log (by norm_num)]
    have h₁₄ := exp_nat_upper 14
    norm_num at h₁₄
    exact (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith : 3/4 * log y ≤ 14))
      (by norm_num : (0:ℝ) ≤ 10)).trans (by linarith)
  · right
    refine ⟨?_, witness₂_le_exp18.trans ((le_log_iff_exp_le hy0).mp h)⟩
    by_contra! h'
    have hd' := hd.trans_le ((D_mono hL ⟨by norm_num, le_rfl⟩ hL.2).trans e.terminal)
    exact hd'.not_ge (F_mono (by norm_num : (12:ℝ) ≤ 36917098) ha h'.le)

private theorem shortfall (e : Endpoints) (hy : y ∈ Icc (exp 16) (exp 30)) :
    F y - G y ≤ β y * √y / log y ^ 2 := by
  have hy0 := (exp_pos _).trans_le hy.1
  have hL := (le_log_iff_exp_le hy0).mpr hy.1
  have h : D (log y) ≤ β y * exp (log y / 2) / log y ^ 2 := by
    unfold β
    split_ifs with h
    · exact D_bound le_rfl (by norm_num) hL e.small (by norm_num)
    · exact D_bound (by norm_num) (by norm_num) (le_of_not_gt h) e.large (by norm_num)
  simpa only [D, exp_half, exp_log hy0] using h

/-- The only nontrivial case of the estimate, on `[a,y]` ending at or before `exp 30`. -/
private theorem short_range (k : Kernel K) (mom : Moments K) (e : Endpoints) (w : Witnesses)
    {a c C : ℝ} (ha : 12 ≤ a) (hy : y ∈ Icc (exp 16) (exp 30)) (hc : c ≤ 0)
    (h : ∀ t ∈ Icc a y, c ≤ (t - Chebyshev.theta t) / √t ∧ (t - Chebyshev.theta t) / √t ≤ C)
    (hd : F a < F y - G y) :
    a ≤ y ∧ c * G y ≤ (∫ t in a..y, E t) ∧ (∫ t in a..y, E t) ≤ C * G y := by
  have hy0 := (exp_pos _).trans_le hy.1
  obtain ⟨hu, hp, hw⟩ := cutoff e hy ha (by rw [D, exp_log hy0]; exact hd)
  have hay : a ≤ y := by rcases hw with h|h <;> exact h.1.trans h.2
  have hC : 1.8 ≤ C := by
    rcases hw with h₁ | h₂
    · exact w.small.trans (h 302830 h₁).2
    · exact w.large.trans (h 36917098 h₂).2
  refine ⟨hay, weighted_comparison k mom (by linarith) hay hy hu hp hc hC h ?_⟩
  rw [← F_sub ha (ha.trans hay)]
  linarith only [shortfall e hy, F_nonneg ha]

/-- Continuous normalized comparison, for every admissible starting and ending point. -/
theorem integral_comparison (k : Kernel K) (mom : Moments K) (e : Endpoints) (w : Witnesses)
    {a x c C : ℝ} (ha : 12 ≤ a) (hax : a ≤ x) (hx : exp 16 ≤ x) (hc : c ≤ 0) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a x, c ≤ (t - Chebyshev.theta t) / √t ∧ (t - Chebyshev.theta t) / √t ≤ C) :
    c * G x ≤ (∫ t in a..x, E t) ∧ (∫ t in a..x, E t) ≤ C * G x := by
  have ha1 : 1 < a := by linarith
  rcases le_or_gt (F x - G x) (F a) with he | he
  · have hf : (∫ t in a..x, f t) ≤ G x := by rw [← F_sub ha (ha.trans hax)]; linarith
    obtain ⟨lo, up⟩ := compare_integrals ha1 hax h
    exact ⟨(mul_le_mul_of_nonpos_left hf hc).trans lo,
      up.trans (mul_le_mul_of_nonneg_left hf hC)⟩
  rcases le_total x (exp 30) with hₓ | hₓ
  · exact (short_range k mom e w ha ⟨hx, hₓ⟩ hc h he).2
  have hx0 := (exp_pos _).trans_le hₓ
  have hl := (le_log_iff_exp_le hx0).mpr hₓ
  have ht : F x - G x ≤ F (exp 30) - G (exp 30) := by
    simpa only [D, exp_log hx0] using D_anti (le_refl (30:ℝ)) hl hl
  have h₁ := fun t (ht : t ∈ Icc a (exp 30)) ↦ h t ⟨ht.1, ht.2.trans hₓ⟩
  obtain ⟨hay, lo, up⟩ := short_range k mom e w ha ⟨exp_le_exp.mpr (by norm_num), le_rfl⟩
    hc h₁ (he.trans_le ht)
  have hy := ha1.trans_le hay
  have h₂ := fun t (ht : t ∈ Icc (exp 30) x) ↦ h t ⟨hay.trans ht.1, ht.2⟩
  obtain ⟨lo', up'⟩ := compare_integrals hy hₓ h₂
  have hf : (∫ t in exp 30..x, f t) ≤ G x - G (exp 30) := by
    rw [← F_sub (ha.trans hay) (ha.trans hax)]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_E ha1 hay) (intervalIntegrable_E hy hₓ)]
  constructor
  · linarith only [lo, lo', mul_le_mul_of_nonpos_left hf hc]
  · linarith only [up, up', mul_le_mul_of_nonneg_left hf hC]

/-- Reduction to full moments and six isolated numerical comparisons. -/
theorem of_moments (k : Kernel K) (mom : Moments K) (e : Endpoints) (w : Witnesses) :
    Buthe.v3.lemma_3_bounds := by
  intro a b c C _ ha _ hc hC h x hx
  obtain ⟨hx1, hxb⟩ := hx
  have hax : a ≤ x := (le_max_left _ _).trans hx1
  have hx7 : (10 : ℝ) ^ 7 ≤ x := (le_max_right _ _).trans hx1
  have h0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hs : 0 < √x := sqrt_pos.mpr h0
  have h' := fun t (ht : t ∈ Icc a x) ↦ h t ⟨ht.1, ht.2.trans hxb⟩
  obtain ⟨hlo, hup⟩ := integral_comparison k mom e w ha.le hax (exp16_le.trans hx7) hc hC h'
  unfold E at hlo hup
  have hk : 0 < log x / √x := by positivity
  have hG : ∀ D : ℝ, D * G x * (log x / √x) = 2 * D / log x * (1 + 5 / log x) := fun D ↦ by
    unfold G; field_simp
  have hmain : (li x - primeCounting x) / (√x / log x) = (x - Chebyshev.theta x) / √x
      + (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2)) * (log x / √x)
      - Buthe.v2.lemma3A a * log x / √x := by
    rw [li_sub_pi (by linarith) hax]
    field_simp
  have u := mul_le_mul_of_nonneg_right hup hk.le
  have l := mul_le_mul_of_nonneg_right hlo hk.le
  rw [hG] at u l
  rw [hmain]
  exact ⟨by linarith, by linarith⟩

/-! ### From weighted cancellation of `ψ` to the weighted moments of `θ` -/

open Chebyshev

noncomputable def J (K : ℝ → ℝ) (y s : ℝ) : ℝ := K s * (y*s - psi (y*s))

/-- Three further elementary integrals of the kernel. -/
structure PowerMass (K : ℝ → ℝ) : Prop where
  zero : (∫ s in (0:ℝ)..1, K s) ≤ 0.219
  cube : (∫ s in (0:ℝ)..1, K s * s ^ (3:ℝ)⁻¹) ≤ 0.185
  fifth : (∫ s in (0:ℝ)..1, K s * s ^ (5:ℝ)⁻¹) ≤ 0.197

/-- Only the finite-range upper bound. -/
structure PsiBounds : Prop where
  upper : ∀ t ∈ Icc (0:ℝ) 60000, psi t ≤ 1.04 * t

private theorem psi_lower (t : ℝ) (ht : 0 ≤ t) : 0.5 * t - 4 ≤ psi t := by
  have h := log_le_sub_one_of_pos (show 0 < (t + 2)/8 by positivity)
  rw [log_div (by positivity) (by norm_num), show (8:ℝ) = 2^3 by norm_num, log_pow] at h
  norm_num at h
  linarith [psi_ge' ht, log_two_lt_d9, mul_le_mul_of_nonneg_left log_two_gt_d9.le ht]

/-- For the kernel `K(s) = P(s) + 3 P(4s)` this is the sum of the two estimates
for the discrepancy of the logarithmic sum at `y` and `y/4`. -/
def Cancellation (K : ℝ → ℝ) : Prop := ∀ y ∈ Icc (exp 16) (exp 30),
  -0.56 * 1.75 * (log y + 1) ≤ (∫ s in (0:ℝ)..1, J K y s) ∧
  (∫ s in (0:ℝ)..1, J K y s) ≤ 1.75 * (0.304 * log y + 0.56)

private theorem K_int (k : Kernel K) : IntervalIntegrable K volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine IntegrableOn.of_bound (by simp) k.measurable.aestronglyMeasurable 0.72 ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (k.bounds s hs).1]
  exact (k.bounds s hs).2.1

private theorem J_int (k : Kernel K) (hy : 0 < y) : IntervalIntegrable (J K y) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hm : Measurable (J K y) := by
    have := k.measurable
    have := psi_mono.measurable
    unfold J
    fun_prop
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable (0.72 * (y + psi y)) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
  rw [Real.norm_eq_abs, J, abs_mul, abs_of_nonneg (k.bounds s hs).1]
  refine mul_le_mul (k.bounds s hs).2.1 (abs_le.mpr ?_) (abs_nonneg _) (by norm_num)
  have hy' := mul_le_of_le_one_right hy.le hs.2
  constructor <;> linarith [psi_mono hy', mul_nonneg hy.le hs.1, psi_nonneg y, psi_nonneg (y*s)]

private theorem psi_large (b : PsiBounds) {t : ℝ} (ht : 0 ≤ t) : psi t ≤ 1.48 * t := by
  rcases le_total t 60000 with h|h
  · linarith [b.upper t ⟨ht, h⟩]
  have h₁₁ := exp_nat_upper 11
  norm_num at h₁₁
  have hl : 11 ≤ log t := (le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have he : 244 ≤ exp (11/2) := by
    rw [exp_half]
    have h₁₁' := exp_nat_lower 11
    norm_num at h₁₁'
    exact le_sqrt_of_sq_le (by linarith)
  have he' : 244 * ((log t - 11)/2 + 1) ≤ √t := by
    have h₀ : 0 ≤ (log t - 11)/2 + 1 := by linarith
    refine (mul_le_mul he (add_one_le_exp _) h₀ (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show 11/2 + (log t - 11)/2 = log t / 2 by ring,
      exp_half, exp_log (by linarith)]
  have hlog : log 4 ≤ 1.387 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9]
  have ha : 2 * log t ≤ 0.093 * √t := by linarith
  linarith [psi_le (show 1 ≤ t by linarith), mul_le_mul_of_nonneg_right hlog ht,
    mul_le_mul_of_nonneg_right ha (sqrt_nonneg t), sq_sqrt ht]

private theorem root_bound {p : ℝ} (hp : 0 ≤ p) (hu : log y * p ≤ 11) (hy : 0 < y)
    {s : ℝ} (hs : s ∈ Icc 0 1) : (y*s)^p ≤ 60000 := by
  have h₁₁ := exp_nat_upper 11
  norm_num at h₁₁
  refine (rpow_le_rpow (mul_nonneg hy.le hs.1)
    (mul_le_of_le_one_right hy.le hs.2) hp).trans ?_
  rw [rpow_def_of_pos hy]
  exact (exp_le_exp.mpr hu).trans (by linarith)

private theorem powers_upper (b : PsiBounds) (hy : y ∈ Icc (exp 16) (exp 30))
    {s : ℝ} (hs : s ∈ Icc 0 1) :
    psi (y*s) - Chebyshev.theta (y*s) ≤
      (if log y < 22 then 1.04 else 1.48) * (√y * √s) +
      1.04 * (y^(3:ℝ)⁻¹ * s^(3:ℝ)⁻¹) + 1.04 * (y^(5:ℝ)⁻¹ * s^(5:ℝ)⁻¹) := by
  have hy0 := (exp_pos _).trans_le hy.1
  have hl := (log_le_iff_le_exp hy0).mpr hy.2
  have hs0 := hs.1
  have hp (p : ℝ) (hp : 0 ≤ p) (hu : log y * p ≤ 11) :
      psi ((y*s)^p) ≤ 1.04 * (y^p * s^p) := by
    rw [← mul_rpow hy0.le hs0]
    exact b.upper _ ⟨by positivity, root_bound hp hu hy0 hs⟩
  refine (psi_sub_theta_le_psi_add_psi_add_psi (y*s)).trans (add_le_add
    (add_le_add ?_ (hp _ (by norm_num) (by linarith))) (hp _ (by norm_num) (by linarith)))
  rw [← sqrt_mul hy0.le, sqrt_eq_rpow, one_div]
  split_ifs with h
  · exact b.upper _ ⟨by positivity, root_bound (by norm_num) (by linarith) hy0 hs⟩
  · exact psi_large b (by positivity)

private theorem powers_lower (hy : 0 < y) {s : ℝ} (hs : s ∈ Icc 0 1) :
    0.5 * (√y * √s) - 4 ≤ psi (y*s) - Chebyshev.theta (y*s) := by
  have ht := mul_nonneg hy.le hs.1
  rw [← sqrt_mul hy.le, sqrt_eq_rpow, one_div]
  refine (psi_lower _ (by positivity)).trans ?_
  linarith [psi_sub_theta_ge_psi_add_psi_add_psi ht,
    psi_nonneg ((y*s)^(3:ℝ)⁻¹), psi_nonneg ((y*s)^(7:ℝ)⁻¹)]

private theorem root_ratio {p A B : ℝ} (n m : ℕ) (hn : n ≠ 0) (hp : p ≤ 1/2)
    (hy : 0 < y) (ha : A ≤ log y) (hb : 0 < B) (hm : ↑m = ↑n * (A * (1/2 - p)))
    (h : (1/B)^n ≤ 2.7182818283 ^ m) : y^p ≤ B * √y := by
  have he : 1/B ≤ exp (A * (1/2 - p)) := by
    apply le_of_pow_le_pow_left₀ hn (exp_pos _).le
    rw [← exp_nat_mul, ← hm]
    exact h.trans (exp_nat_lower m)
  have he' := he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hp)))
  rw [← rpow_def_of_pos hy, rpow_sub hy, ← sqrt_eq_rpow, div_le_div_iff₀ hb (by positivity)] at he'
  linarith

private theorem linear_exp {L A B : ℝ} (hy : 0 < y) (hl : L ≤ log y)
    (he : B ≤ exp (L/2)) (hb : 0 ≤ A) :
    A * (B * ((log y - L)/2 + 1)) ≤ A * √y := by
  have h : 0 ≤ (log y - L)/2 + 1 := by linarith
  refine mul_le_mul_of_nonneg_left ((mul_le_mul he (add_one_le_exp _) h (exp_pos _).le).trans_eq ?_) hb
  rw [← exp_add, show L/2 + (log y - L)/2 = log y / 2 by ring, exp_half, exp_log hy]

private theorem errors (hy : y ∈ Icc (exp 16) (exp 30)) :
    0.56 * 1.75 * (log y + 1) + 4 * 0.219 ≤ (0.5 * 0.100375 - 0.043) * √y ∧
    1.75 * (0.304 * log y + 0.56) + 1.04 * y^(3:ℝ)⁻¹ * 0.185 +
      1.04 * y^(5:ℝ)⁻¹ * 0.197 ≤ (if log y < 22 then 0.0185 else 0.007) * √y := by
  have hy0 := (exp_pos _).trans_le hy.1
  have hl := (le_log_iff_exp_le hy0).mpr hy.1
  have h₈ := exp_nat_lower 8
  norm_num at h₈
  have he : 2980 ≤ exp (16/2) := by norm_num; linarith
  constructor
  · linarith only [hl, linear_exp hy0 hl he (by norm_num : (0:ℝ) ≤ (0.5 * 0.100375 - 0.043))]
  split_ifs with h
  · have h₃ : y^(3:ℝ)⁻¹ ≤ 0.07 * √y :=
      root_ratio 3 8 (by norm_num) (by norm_num) hy0 hl (by norm_num) (by norm_num) (by norm_num)
    have h₅ : y^(5:ℝ)⁻¹ ≤ 0.0083 * √y :=
      root_ratio 5 24 (by norm_num) (by norm_num) hy0 hl (by norm_num) (by norm_num) (by norm_num)
    linarith only [hl, h₃, h₅, linear_exp hy0 hl he (by norm_num : (0:ℝ) ≤ 0.0032), sqrt_nonneg y]
  · have hl' := le_of_not_gt h
    have h₁₁ := exp_nat_lower 11
    norm_num at h₁₁
    have he' : 59800 ≤ exp (22/2) := by norm_num; linarith
    have h₃ : y^(3:ℝ)⁻¹ ≤ 0.026 * √y :=
      root_ratio 3 11 (by norm_num) (by norm_num) hy0 hl' (by norm_num) (by norm_num) (by norm_num)
    have h₅ : y^(5:ℝ)⁻¹ ≤ 0.0014 * √y :=
      root_ratio 5 33 (by norm_num) (by norm_num) hy0 hl' (by norm_num) (by norm_num) (by norm_num)
    linarith only [hl', h₃, h₅, linear_exp hy0 hl' he' (by norm_num : (0:ℝ) ≤ 0.00022), sqrt_nonneg y]

private theorem H_lower (k : Kernel K) (hy : 0 < y) :
    (∫ s in (0:ℝ)..1, J K y s) + 0.5 * √y * (∫ s in (0:ℝ)..1, M K s) -
      4 * (∫ s in (0:ℝ)..1, K s) ≤ √y * (∫ s in (0:ℝ)..1, H K y s) := by
  have h₁ := J_int k hy
  have h₂ := (M_int k le_rfl (by norm_num : (0:ℝ) ≤ 1) le_rfl).const_mul (0.5 * √y)
  have h₃ := (K_int k).const_mul 4
  have h₄ := (H_int k hy le_rfl (by norm_num : (0:ℝ) ≤ 1) le_rfl).const_mul (√y)
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    ((h₁.add h₂).sub h₃) h₄ (fun s hs ↦ by
      have hp := mul_le_mul_of_nonneg_left (powers_lower hy hs) (k.bounds s hs).1
      unfold J M H
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (√y), mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
      linarith only [hp])
  simpa only [intervalIntegral.integral_sub (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul] using h

private theorem H_upper (k : Kernel K) (b : PsiBounds) (hy : y ∈ Icc (exp 16) (exp 30)) :
    √y * (∫ s in (0:ℝ)..1, H K y s) ≤ (∫ s in (0:ℝ)..1, J K y s) +
      (if log y < 22 then 1.04 else 1.48) * √y * (∫ s in (0:ℝ)..1, M K s) +
      1.04 * y^(3:ℝ)⁻¹ * (∫ s in (0:ℝ)..1, K s * s ^ (3:ℝ)⁻¹) +
      1.04 * y^(5:ℝ)⁻¹ * (∫ s in (0:ℝ)..1, K s * s ^ (5:ℝ)⁻¹) := by
  have hy0 := (exp_pos _).trans_le hy.1
  have h₁ := J_int k hy0
  have h₂ := (M_int k le_rfl (by norm_num : (0:ℝ) ≤ 1) le_rfl).const_mul
    ((if log y < 22 then 1.04 else 1.48) * √y)
  have h₃ := ((K_int k).mul_continuousOn
    (continuous_rpow_const (by norm_num : 0 ≤ (3:ℝ)⁻¹)).continuousOn).const_mul (1.04 * y^(3:ℝ)⁻¹)
  have h₄ := ((K_int k).mul_continuousOn
    (continuous_rpow_const (by norm_num : 0 ≤ (5:ℝ)⁻¹)).continuousOn).const_mul (1.04 * y^(5:ℝ)⁻¹)
  have h₅ := (H_int k hy0 le_rfl (by norm_num : (0:ℝ) ≤ 1) le_rfl).const_mul (√y)
  have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    h₅ (((h₁.add h₂).add h₃).add h₄) (fun s hs ↦ by
      have hp := mul_le_mul_of_nonneg_left (powers_upper b hy hs) (k.bounds s hs).1
      unfold J M H
      rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (√y), mul_div_cancel_right₀ _ (by positivity)]
      linarith only [hp])
  simpa only [intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_const_mul] using h

/-- Cancellation for `ψ` suffices, without an independent `θ` moment hypothesis. -/
theorem moments_of_cancellation (k : Kernel K) (p : PowerMass K) (b : PsiBounds)
    (j : Cancellation K) : Moments K := by
  intro y hy
  have hy0 := (exp_pos _).trans_le hy.1
  have hs := sqrt_pos.mpr hy0
  obtain ⟨j₁, j₂⟩ := j y hy
  obtain ⟨e₁, e₂⟩ := errors hy
  constructor
  · apply le_of_mul_le_mul_left _ hs
    have hm := mul_le_mul_of_nonneg_left k.mass hs.le
    linarith only [e₁, j₁, hm, p.zero, H_lower k hy0]
  · apply le_of_mul_le_mul_left _ hs
    have h₃ := mul_le_mul_of_nonneg_left p.cube (by positivity : 0 ≤ 1.04 * y^(3:ℝ)⁻¹)
    have h₅ := mul_le_mul_of_nonneg_left p.fifth (by positivity : 0 ≤ 1.04 * y^(5:ℝ)⁻¹)
    have h := H_upper k b hy
    split_ifs at e₂ h ⊢ <;> linarith only [e₂, j₂, h₃, h₅, h]

/-- The original conclusion with the explicit `ψ` cancellation input. -/
theorem of_cancellation (k : Kernel K) (p : PowerMass K) (b : PsiBounds)
    (j : Cancellation K) (e : Endpoints) (w : Witnesses) : Buthe.v3.lemma_3_bounds :=
  of_moments k (moments_of_cancellation k p b j) e w

/-! ### Reduction to one primitive kernel on the unit interval -/

variable {P : ℝ → ℝ}

noncomputable def mix (P : ℝ → ℝ) (s : ℝ) := P s + 3 * P (4*s)

structure Primitive (P : ℝ → ℝ) : Prop where
  meas : Measurable P
  negative : ∀ t : ℝ, t < 0 → P t = 0
  bounds : ∀ s : ℝ, 0 ≤ s → 0 ≤ P s ∧ P s ≤ 0.18
  support : ∀ s : ℝ, 1 ≤ s → P s = 0
  last : ∀ s ∈ Icc (0:ℝ) 0.5, P (1-s) = s^2 * (5*(1-s)-2)
  mass : (∫ s in (0:ℝ)..1, P s) = 0.125
  weighted : 0.073 ≤ (∫ s in (0:ℝ)..1, P s * √s)
  discrepancy : ∀ z : ℝ, 1 ≤ z →
    -0.56 * (log z + 1) ≤ (∫ s in (0:ℝ)..1, J P z s) ∧
    (∫ s in (0:ℝ)..1, J P z s) ≤ 0.304 * log z + 0.56

private theorem tail_small {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) (h₀ : 0.5 ≤ x) :
    x * (0.18 + 3 * ((1-x)^2 * (5*x-2))) ≤ 0.42 ∧
    x * ((1-x)^2 * (5*x-2)) ≤ 0.105 := by
  have aux : x^2 ≤ 1.5*x-0.5 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h.2)]
  constructor
  · have hq : 0 ≤ 5.0484375 - 3.75*(x-0.6625) - 15*(x-0.6625)^2 := by
      linarith [h.2]
    linarith only [mul_nonneg (sq_nonneg (x-0.6625)) hq, h₀]
  · have hq : 0 ≤ 1.73925 - 0.9*(x-0.645) - 5*(x-0.645)^2 := by
      linarith [h.2]
    linarith only [mul_nonneg (sq_nonneg (x-0.645)) hq, h₀]

private theorem Primitive.mixed (p : Primitive P) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    s * mix P s ≤ 0.105 := by
  have hu := (p.bounds s hs.1).2
  have last (x : ℝ) (hx : 0.5 ≤ x) (hx' : x ≤ 1) :
      x * (0.18 + 3 * P x) ≤ 0.42 ∧ x * P x ≤ 0.105 := by
    have hl := p.last (1-x) ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at hl
    rw [hl]
    exact tail_small ⟨by linarith, hx'⟩ hx
  unfold mix
  rcases le_total (4*s) 0.5 with ha|ha
  · have hv := (p.bounds (4*s) (by linarith [hs.1])).2
    linarith [mul_le_mul_of_nonneg_left hu hs.1, mul_le_mul_of_nonneg_left hv hs.1]
  rcases le_total (4*s) 1 with hb|hb
  · linarith [(last (4*s) ha hb).1, mul_le_mul_of_nonneg_left hu hs.1]
  rw [p.support _ hb, mul_zero, add_zero]
  rcases le_total s 0.5 with hc|hc
  · linarith [mul_le_mul_of_nonneg_left hu hs.1]
  exact (last s hc hs.2).2

private theorem mixed_integral (p : Primitive P) {g h : ℝ → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ s ∈ Icc (0:ℝ) 1, |g s| ≤ B)
    (hneg : ∀ t : ℝ, ¬ 0 ≤ t → P (4*t) = 0) (hh : ∀ t : ℝ, 0 ≤ t → h (4*t) = g t) :
    (∫ s in (0:ℝ)..1, mix P s * g s) = (∫ s in (0:ℝ)..1, P s * g s) +
      3/4 * (∫ s in (0:ℝ)..1, P s * h s) := by
  have hi (u : ℝ → ℝ) (hu : Measurable u) (hp : ∀ s : ℝ, 0 ≤ s → 0 ≤ u s ∧ u s ≤ 0.18) :
      IntervalIntegrable (fun s ↦ u s * g s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    refine IntegrableOn.of_bound (by simp) (hu.mul hg).aestronglyMeasurable (0.18 * B) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
    rw [norm_eq_abs, abs_mul, abs_of_nonneg (hp s hs.1).1]
    exact mul_le_mul (hp s hs.1).2 (hb s hs) (abs_nonneg _) (by norm_num)
  have h₁ := hi _ p.meas p.bounds
  have h₂ := hi (fun s ↦ P (4*s)) (p.meas.comp (by fun_prop : Measurable fun s : ℝ ↦ 4*s))
    (fun s hs ↦ p.bounds _ (by positivity))
  have hh' : (fun s ↦ P (4*s) * g s) = fun s ↦ P (4*s) * h (4*s) := by
    ext s; by_cases hs : 0 ≤ s
    · rw [hh s hs]
    · simp [hneg s hs]
  have hz : Set.EqOn (fun s ↦ P s * h s) (fun _ ↦ (0:ℝ)) (uIcc 1 4) := by
    rw [uIcc_of_le (by norm_num)]
    intro s hs
    simp [p.support _ hs.1]
  have hx : IntervalIntegrable (fun s ↦ P s * h s) volume 1 4 :=
    (intervalIntegrable_const (c := (0:ℝ))).congr (hz.symm.mono uIoc_subset_uIcc)
  have hy : IntervalIntegrable (fun s ↦ P s * h s) volume 0 4 := by
    rw [hh'] at h₂
    have hv := h₂.comp_mul_left (c := (4:ℝ)⁻¹)
    simpa [← mul_assoc] using hv
  simp only [mix, add_mul, mul_assoc]
  rw [intervalIntegral.integral_add h₁ (h₂.const_mul 3), intervalIntegral.integral_const_mul, hh',
    intervalIntegral.integral_comp_mul_left (fun s ↦ P s * h s) (by norm_num : (4:ℝ) ≠ 0),
    smul_eq_mul, mul_zero, mul_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hy.trans hx.symm) hx,
    intervalIntegral.integral_congr hz]
  simp
  ring

private theorem mixed_powers (p : Primitive P) {q : ℝ} (hq : 0 ≤ q) :
    (∫ s in (0:ℝ)..1, mix P s * s^q) =
      (1 + 0.75 / (4:ℝ)^q) * (∫ s in (0:ℝ)..1, P s * s^q) := by
  have h := mixed_integral p (h := fun s ↦ s^q / (4:ℝ)^q) (B := 1)
    (continuous_rpow_const hq).measurable (fun s hs ↦ by
      rw [abs_of_nonneg (rpow_nonneg hs.1 q)]
      exact rpow_le_one hs.1 hs.2 hq) (fun t ht ↦ p.negative _ (by linarith)) (fun t ht ↦ by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) ht, mul_div_cancel_left₀ _ (by positivity)])
  simp only [← mul_div_assoc, intervalIntegral.integral_div] at h
  rw [h]
  ring

private theorem mixed_kernel (p : Primitive P) : Kernel (mix P) := by
  refine ⟨?_, fun s hs ↦ ?_, ?_⟩
  · have := p.meas
    unfold mix
    fun_prop
  · have h₁ := p.bounds s hs.1
    have h₂ := p.bounds (4*s) (by linarith [hs.1])
    refine ⟨?_, ?_, p.mixed s hs⟩ <;> unfold mix <;> linarith
  · have h := mixed_powers p (by norm_num : (0:ℝ) ≤ 1/2)
    simp only [← sqrt_eq_rpow, show √(4:ℝ) = 2 by norm_num] at h
    unfold M
    linarith only [h, p.weighted]

private theorem mixed_power_bound (p : Primitive P) {q : ℝ} (hq : 0 ≤ q) :
    (∫ s in (0:ℝ)..1, mix P s * s^q) ≤ (1 + 0.75 / (4:ℝ)^q) * 0.125 := by
  rw [mixed_powers p hq, ← p.mass]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : IntervalIntegrable P volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    refine IntegrableOn.of_bound (by simp) p.meas.aestronglyMeasurable 0.18 ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_
    rw [norm_eq_abs, abs_of_nonneg (p.bounds s hs.1).1]
    exact (p.bounds s hs.1).2
  apply intervalIntegral.integral_mono_on (by norm_num)
    (hi.mul_continuousOn (continuous_rpow_const hq).continuousOn) hi
  exact fun s hs ↦ mul_le_of_le_one_right (p.bounds s hs.1).1 (rpow_le_one hs.1 hs.2 hq)

private theorem mixed_mass (p : Primitive P) : PowerMass (mix P) := by
  constructor
  · have h := mixed_power_bound p (le_refl (0:ℝ))
    norm_num at h
    linarith
  · have h := mixed_power_bound p (by norm_num : (0:ℝ) ≤ (3:ℝ)⁻¹)
    have hr : 1.58 ≤ (4:ℝ)^(3:ℝ)⁻¹ := by
      apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
      rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.75) (by norm_num) hr]
  · have h := mixed_power_bound p (by norm_num : (0:ℝ) ≤ (5:ℝ)⁻¹)
    have hr : 1.31 ≤ (4:ℝ)^(5:ℝ)⁻¹ := by
      apply le_of_pow_le_pow_left₀ (show (5:ℕ) ≠ 0 by decide) (by positivity)
      rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.75) (by norm_num) hr]

private theorem mixed_cancel (p : Primitive P) : Cancellation (mix P) := by
  intro y hy
  have h₁₆ := exp_nat_lower 16
  norm_num at h₁₆
  have hy1 : 1 ≤ y/4 := by linarith [hy.1]
  have hy0 : 0 < y := by linarith
  have hl : log (y/4) ≤ log y := log_le_log (by positivity) (by linarith)
  have h : (∫ s in (0:ℝ)..1, J (mix P) y s) = (∫ s in (0:ℝ)..1, J P y s) +
      3/4 * (∫ s in (0:ℝ)..1, J P (y/4) s) := by
    have := psi_mono.measurable
    apply mixed_integral p (g := fun s ↦ y*s - psi (y*s))
      (h := fun s ↦ y/4*s - psi (y/4*s)) (by fun_prop) (B := y + psi y)
    · intro s hs
      have h' := mul_le_of_le_one_right hy0.le hs.2
      apply abs_le.mpr; constructor <;> linarith [psi_mono h', psi_nonneg y, psi_nonneg (y*s), mul_nonneg hy0.le hs.1]
    · exact fun t ht ↦ p.negative _ (by linarith)
    · intro t _; rw [show y/4 * (4*t) = y*t by ring]
  rw [h]
  constructor <;> linarith [p.discrepancy y (by linarith), p.discrepancy (y/4) hy1]

/-- Primitive discrepancy, kernel checks, and separate finite numerical obligations. -/
theorem of_primitive (p : Primitive P) (b : PsiBounds) (e : Endpoints) (w : Witnesses) :
    Buthe.v3.lemma_3_bounds :=
  of_cancellation (mixed_kernel p) (mixed_mass p) b (mixed_cancel p) e w

end Buthe.Weighted
