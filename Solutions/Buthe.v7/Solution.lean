/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v7.Conclusions
import IEANTN.Nodes.ButheMoments.v1.Conclusions

import Mathlib

/-!
# Büthe's Lemma 3 with `1 + 5 / log x`

As in `Solutions/Buthe.v5`, (6.17) reduces the problem to integrating the normalized
error `(t - θ(t)) / √t` against `f(t) = 1 / (√t log² t)`. The paper's bound (6.14) for
`∫ f` fails: `G' - f` is negative up to `exp 30`. We use two substitutes:

* `middle` and `tail` bound the integral of `f` from a cutoff `y` to `x` by `G x - B`,
  for `(y,B) = (exp 16,23)` or `(exp 20,98)`, respectively.
* `split_bound` uses the numerical inputs to control the part before the cutoff, without
  replacing the normalized error by `C` when the interval starts too early.

The sections on `li` and the Stieltjes identity and the proof of (6.17) are from
`Solutions/Buthe.v5`, with the original credits below.
-/

open Real MeasureTheory Set Filter Topology IEANTN

namespace Buthe.v7.Dev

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

theorem integral_f_le {G G' : ℝ → ℝ} {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (G' t) t) (h : ∀ t ∈ Icc a b, f t ≤ G' t) :
    ∫ t in a..b, f t ≤ G b - G a :=
  intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (fun t ht ↦ (hG t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hG t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    ((continuousOn_f ha).integrableOn_compact isCompact_Icc)
    (fun t ht ↦ h t (Ioo_subset_Icc_self ht))

/-- The right side of (6.14). -/
noncomputable def G (t : ℝ) : ℝ := 2 * √t / log t ^ 2 * (1 + 5 / log t)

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

/-- On `20 ≤ log t ≤ 30`, the derivative of `K` covers the shortfall of `G'` below `f`.
The coefficients give equality when we replace `1/2 - 4/log t` in `K'` by its lower bound `3/10`. -/
private noncomputable def K (t : ℝ) : ℝ :=
  √t / log t ^ 4 * (100 / 9 + 10 / 3 * (30 - log t))

private noncomputable def K' (t : ℝ) : ℝ :=
  ((1 / 2 - 4 / log t) * (100 / 9 + 10 / 3 * (30 - log t)) - 10 / 3) / (√t * log t ^ 4)

private theorem hasDerivAt_K {t : ℝ} (ht : 1 < t) : HasDerivAt K (K' t) t := by
  have h0 : 0 < t := by linarith
  have hl := log_pos ht
  have hs := sqrt_pos.mpr h0
  have hL := Real.hasDerivAt_log h0.ne'
  have hS := Real.hasDerivAt_sqrt h0.ne'
  have h := (hS.div (hL.pow 4) (pow_ne_zero 4 hl.ne')).mul
    (((hL.const_sub 30).const_mul (10 / 3)).const_add (100 / 9))
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply, K']
  rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [sq_sqrt h0.le]]
  field_simp
  ring

private theorem K'_lower {t : ℝ} (ht : t ∈ Icc (exp 20) (exp 30)) :
    0 ≤ (30 - log t) / (√t * log t ^ 4) ∧ (30 - log t) / (√t * log t ^ 4) ≤ K' t := by
  have h0 := (exp_pos 20).trans_le ht.1
  have hl := (le_log_iff_exp_le h0).mpr ht.1
  have hu := (log_le_iff_le_exp h0).mpr ht.2
  have hdiff := sub_nonneg.mpr hu
  refine ⟨div_nonneg hdiff (by positivity), div_le_div_of_nonneg_right ?_ (by positivity)⟩
  have h : 4 / log t ≤ 1 / 5 := (div_le_iff₀ (by linarith : 0 < log t)).mpr (by linarith)
  calc
    30 - log t = 3 / 10 * (100 / 9 + 10 / 3 * (30 - log t)) - 10 / 3 := by ring
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) le_rfl

private theorem monotoneOn_K : MonotoneOn K (Icc (exp 20) (exp 30)) := by
  have h1 : 1 < exp 20 := one_lt_exp_iff.mpr (by norm_num)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := K')
  · exact fun t ht ↦ (hasDerivAt_K (h1.trans_le ht.1)).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hasDerivAt_K (h1.trans_le (interior_subset ht).1)).hasDerivWithinAt
  · intro t ht
    obtain ⟨h, h'⟩ := K'_lower (interior_subset ht)
    exact h.trans h'

/-- Even at its maximum, the correction leaves a margin of at least `98`. -/
private theorem correction_bound : K (exp 30) + 98 ≤ G (exp 20) + K (exp 20) := by
  have lo := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 10
  have up := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 15
  rw [← exp_nat_mul] at lo up
  simp only [G, K, log_exp, ← exp_half]
  norm_num at lo up ⊢
  linarith

private theorem tail_to_thirty {x : ℝ} (hx : exp 20 ≤ x) (hx' : x ≤ exp 30) :
    (∫ t in exp 20..x, f t) ≤ G x - 98 := by
  have h1 : 1 < exp 20 := one_lt_exp_iff.mpr (by norm_num)
  have h := integral_f_le (G := G + K) h1 hx
    (fun t ht ↦ (hasDerivAt_G (h1.trans_le ht.1)).add (hasDerivAt_K (h1.trans_le ht.1))) ?_
  · simp only [Pi.add_apply] at h
    have hk := monotoneOn_K ⟨hx, hx'⟩ ⟨hx.trans hx', le_rfl⟩ hx'
    linarith only [h, hk, correction_bound]
  · intro t ht
    have hk := (K'_lower ⟨ht.1, ht.2.trans hx'⟩).2
    rw [← neg_sub (log t) 30, neg_div] at hk
    linarith only [hk]

/-- The tail of (6.14) from `exp 20`. Beyond `exp 30`, `G'` itself majorizes `f`. -/
theorem tail {x : ℝ} (hx : exp 20 ≤ x) : (∫ t in exp 20..x, f t) ≤ G x - 98 := by
  rcases le_total x (exp 30) with hx' | hx'
  · exact tail_to_thirty hx hx'
  have h1 : 1 < exp 20 := one_lt_exp_iff.mpr (by norm_num)
  have h20 : exp 20 ≤ exp 30 := exp_le_exp.mpr (by norm_num)
  have h30 := h1.trans_le h20
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_f h1 h20) (intervalIntegrable_f h30 hx')]
  have h := integral_f_le h30 hx' (fun t ht ↦ hasDerivAt_G (h30.trans_le ht.1)) ?_
  · linarith only [tail_to_thirty h20 le_rfl, h]
  · intro t ht
    have hl := (le_log_iff_exp_le ((exp_pos 30).trans_le ht.1)).mpr ht.1
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hl) (by positivity))

/-- If `n * (30 - L) ≤ L²`, the shortfall of `G'` is at most `f / n` above `exp L`. -/
private theorem integral_f_le_scaled {a b L n : ℝ} (hL : 0 < L) (hn : 1 < n)
    (h : n * (30 - L) ≤ L ^ 2) (ha : exp L ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, f t) ≤ n / (n - 1) * (G b - G a) := by
  have h1 := (one_lt_exp_iff.mpr hL).trans_le ha
  rw [mul_sub]
  refine integral_f_le h1 hab
    (fun t ht ↦ (hasDerivAt_G (h1.trans_le ht.1)).const_mul (n / (n - 1))) ?_
  intro t ht
  have ht0 := (exp_pos L).trans_le (ha.trans ht.1)
  have hl := (le_log_iff_exp_le ht0).mpr (ha.trans ht.1)
  have hl0 := hL.trans_le hl
  have hs := sqrt_pos.mpr ht0
  have hn0 := sub_pos.mpr hn
  have hbound : n * (30 - log t) ≤ log t ^ 2 := calc
    _ ≤ n * (30 - L) := mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (by linarith)
    _ ≤ L ^ 2 := h
    _ ≤ _ := pow_le_pow_left₀ hL.le hl 2
  unfold f
  field_simp
  linarith only [hbound]

private theorem exp_nat_lower (n : ℕ) : 2.7182818283 ^ n ≤ exp n := by
  simpa only [← exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

private theorem exp_nat_upper (n : ℕ) : exp n ≤ 2.7182818286 ^ n := by
  simpa only [← exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n

private theorem le_witness₁ : exp 15 ≤ 3593310 := by
  have h := exp_nat_upper 15
  norm_num at h
  linarith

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

theorem witness₂_le : 36917098 ≤ exp 20 :=
  witness₂_le_exp18.trans (exp_le_exp.mpr (by norm_num))

private theorem G_lower {x s L : ℝ} (hx : 1 < x) (hs : 0 ≤ s) (hsx : s ^ 2 ≤ x)
    (hL : x ≤ exp L) : 2 * s / L ^ 2 * (1 + 5 / L) ≤ G x := by
  have hl := log_pos hx
  have hx0 := zero_lt_one.trans hx
  have hlog := (log_le_iff_le_exp hx0).mpr hL
  have hL0 := hl.trans_le hlog
  have hsq := (le_sqrt hs hx0.le).mpr hsx
  unfold G
  gcongr

private theorem G_exp16 : 30.5 ≤ G (exp 16) ∧ G (exp 16) ≤ 31 := by
  have lo := exp_nat_lower 8
  have up := exp_nat_upper 8
  simp only [G, log_exp, ← exp_half]
  norm_num at lo up ⊢
  constructor <;> linarith

private theorem G_exp20 : G (exp 20) ≤ 138 := by
  have h := exp_nat_upper 10
  simp only [G, log_exp, ← exp_half]
  norm_num at h ⊢
  linarith

/-- On the middle interval, use the sharper factor `18/17` to retain a margin of `23`. -/
theorem middle {x : ℝ} (hx : exp 16 ≤ x) (hx' : x ≤ exp 20) :
    (∫ t in exp 16..x, f t) ≤ G x - 23 := by
  have h := integral_f_le_scaled (n := 18) (by norm_num) (by norm_num) (by norm_num) le_rfl hx
  have hG : G x ≤ G (exp 20) := by
    have h' := integral_f_le_scaled (n := 18) (by norm_num) (by norm_num) (by norm_num) hx hx'
    have h0 := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx' f_nonneg
    linarith only [h', h0]
  linarith only [h, G_exp16.1, hG.trans G_exp20]

theorem short₁ : (∫ t in (3593310 : ℝ)..exp 16, f t) ≤ 23 := by
  have h := integral_f_le_scaled (n := 15) (by norm_num) (by norm_num) (by norm_num)
    le_witness₁ witness₁_le
  have lo := G_lower (s := 1800) (by norm_num) (by norm_num) (by norm_num) witness₁_le
  linarith only [h, lo, G_exp16.2]

theorem short₂ : (∫ t in (36917098 : ℝ)..exp 20, f t) ≤ 98 := by
  have ha : exp 15 ≤ 36917098 := le_witness₁.trans (by norm_num)
  have h := integral_f_le_scaled (n := 15) (by norm_num) (by norm_num) (by norm_num) ha witness₂_le
  have lo := G_lower (s := 6000) (by norm_num) (by norm_num) (by norm_num) witness₂_le_exp18
  linarith only [h, lo, G_exp20]

/-! ### The Stieltjes identity for `li` -/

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

private noncomputable def E (t : ℝ) : ℝ := (t - Chebyshev.theta t) / (t * log t ^ 2)

private theorem intervalIntegrable_E {a x : ℝ} (ha : 1 < a) (hax : a ≤ x) :
    IntervalIntegrable E volume a x := by
  have hi := (intervalIntegrable_sub_div ha hax).neg
  change IntervalIntegrable (fun t => -((Chebyshev.theta t - t) / (t * log t ^ 2))) volume a x at hi
  simp only [← neg_div, neg_sub] at hi
  exact hi

/-- The integral in (6.17) is a difference of two endpoint values. -/
private theorem integral_E_eq {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    (∫ t in a..x, E t) = Buthe.v2.lemma3A a - Buthe.v2.lemma3A x := by
  have h := li_sub_pi ha hax
  unfold E Buthe.v2.lemma3A
  unfold Buthe.v2.lemma3A at h
  linarith only [h]

private theorem integral_E_nonneg (hs : ButheMoments.v1.theta_le)
    {a x : ℝ} (ha : 10 ≤ a) (hax : a ≤ x) (hx : x ≤ exp 20) :
    0 ≤ ∫ t in a..x, E t := by
  refine intervalIntegral.integral_nonneg hax fun t ht ↦ ?_
  have ht' := ha.trans ht.1
  have h0 : 0 < t := by linarith
  exact div_nonneg (sub_nonneg.mpr (hs t ⟨ht', ht.2.trans hx⟩)) (by positivity)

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

/-- Split at `y`. The estimate for the tail leaves `B` to spend on the initial interval.
If `a` is after the witness `w`, this covers even the integral of `f` from `a` to `y`.
Otherwise `C ≥ 1.7`, so `C * B` covers the actual integral of `E` up to `y`. -/
private theorem split_bound (hs : ButheMoments.v1.theta_le)
    {a x c C w y B : ℝ} (ha : 10 ≤ a) (hax : a ≤ x) (hc : c ≤ 0) (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc a x, c ≤ (t - Chebyshev.theta t) / √t ∧ (t - Chebyshev.theta t) / √t ≤ C)
    (hw : 1 < w) (hwy : w ≤ y) (hy : y ≤ exp 20) (hyx : y ≤ x) (hB : 0 ≤ B)
    (hwit : 17 / 10 ≤ (w - Chebyshev.theta w) / √w)
    (hm : Buthe.v2.lemma3A 10 - Buthe.v2.lemma3A y ≤ 17 / 10 * B)
    (hshort : (∫ t in w..y, f t) ≤ B) (htail : (∫ t in y..x, f t) ≤ G x - B) :
    c * G x ≤ (∫ t in a..x, E t) ∧ (∫ t in a..x, E t) ≤ C * G x := by
  have ha1 : 1 < a := by linarith
  have hy1 := hw.trans_le hwy
  rcases le_total w a with hwa | haw
  · have hf : (∫ t in a..x, f t) ≤ G x := by
      refine le_trans (intervalIntegral.integral_mono_interval hwa hax le_rfl
        (Eventually.of_forall f_nonneg) (intervalIntegrable_f hw (hwa.trans hax))) ?_
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_f hw hwy) (intervalIntegrable_f hy1 hyx)]
      linarith only [hshort, htail]
    obtain ⟨lo, up⟩ := compare_integrals ha1 hax h
    exact ⟨(mul_le_mul_of_nonpos_left hf hc).trans lo, up.trans (mul_le_mul_of_nonneg_left hf hC)⟩
  · have hay := haw.trans hwy
    have hc' := hwit.trans (h w ⟨haw, hwy.trans hyx⟩).2
    have lo₁ := integral_E_nonneg hs ha hay hy
    have up₁ : (∫ t in a..y, E t) ≤ C * B := by
      have hn := integral_E_nonneg hs le_rfl ha (hay.trans hy)
      rw [integral_E_eq (by norm_num) ha] at hn
      rw [integral_E_eq (by linarith) hay]
      exact le_trans (by linarith only [hn, hm]) (mul_le_mul_of_nonneg_right hc' hB)
    obtain ⟨lo₂, up₂⟩ := compare_integrals hy1 hyx
      (fun t ht ↦ h t ⟨hay.trans ht.1, ht.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_E ha1 hay) (intervalIntegrable_E hy1 hyx)]
    constructor
    · linarith only [lo₁, lo₂, mul_le_mul_of_nonpos_left htail hc, mul_nonpos_of_nonpos_of_nonneg hc hB]
    · linarith only [up₁, up₂, mul_le_mul_of_nonneg_left htail hC]

end Buthe.v7.Dev

open Buthe.v7.Dev in
theorem Buthe.v7.challenge_lemma_3_bounds
    (buthemoments_v1_theta_le : ButheMoments.v1.theta_le)
    (buthemoments_v1_witnesses : ButheMoments.v1.witnesses)
    (buthemoments_v1_moments : ButheMoments.v1.moments) :
    Buthe.v7.lemma_3_bounds := by
  intro a b c C _ ha _ hc hC h x hx
  obtain ⟨hx1, hxb⟩ := hx
  have hax : a ≤ x := (le_max_left _ _).trans hx1
  have hx7 : (10 : ℝ) ^ 7 ≤ x := (le_max_right _ _).trans hx1
  have ha1 : 1 < a := by linarith
  have h0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hs : 0 < √x := sqrt_pos.mpr h0
  have h' := fun t (ht : t ∈ Icc a x) ↦ h t ⟨ht.1, ht.2.trans hxb⟩
  obtain ⟨hlo, hup⟩ : c * G x ≤ (∫ t in a..x, E t) ∧ (∫ t in a..x, E t) ≤ C * G x := by
    rcases le_total x (exp 20) with hx20 | hx20
    · have hx16 := exp16_le.trans hx7
      exact split_bound buthemoments_v1_theta_le (by linarith) hax hc hC h' (by norm_num)
        witness₁_le (exp_le_exp.mpr (by norm_num)) hx16 (by norm_num)
        buthemoments_v1_witnesses.1 (buthemoments_v1_moments.1.trans (by norm_num))
        short₁ (middle hx16 hx20)
    · exact split_bound buthemoments_v1_theta_le (by linarith) hax hc hC h' (by norm_num)
        witness₂_le le_rfl hx20 (by norm_num) buthemoments_v1_witnesses.2
        (buthemoments_v1_moments.2.trans (by norm_num)) short₂ (tail hx20)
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
