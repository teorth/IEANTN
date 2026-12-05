/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v5.Conclusions
import Mathlib

/-!
# `Buthe.v5`: Lemma 3 with `1 + 8 / log x`

* (6.17) comes from `Chebyshev.primeCounting_eq_theta_div_log_add_integral`, through the Stieltjes
  identity in `Solutions/FKS2.v2`. That identity is for `Li`; `li − Li` is constant on `[2, ∞)`.
* `integral_f_le_G` is (6.14) with `8` in place of `5`: for `12 ≤ a ≤ x` and `10⁷ ≤ x`,
  `∫ₐˣ dt/(√t log² t) ≤ G x`, where `G x = (2√x/log² x)(1 + 8/log x)`.
  - `G' t − 1/(√t log² t) = (4 log t − 48)/(√t log⁴ t)`, which is nonnegative for `log t ≥ 12`.
  - So it is enough that `∫ ≤ G` from `e^2.4 ≤ 12` to `e^16 ≤ 10⁷`. On each of the seven pieces
    `log t ∈ [2.4, 4], [4, 6], …, [14, 16]`, `1/u²` is at most its chord, and the chord integrates
    exactly. The total is `34.661` against `G (e^16) = 34.933`.
-/

open Real MeasureTheory Set Filter Topology IEANTN

namespace Buthe.v5.Dev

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

/-- The right side of (6.14) with `8` in place of `5`. -/
noncomputable def G (t : ℝ) : ℝ := 2 * √t / log t ^ 2 * (1 + 8 / log t)

theorem hasDerivAt_G {t : ℝ} (ht : 1 < t) :
    HasDerivAt G (f t + (4 * log t - 48) / (√t * log t ^ 4)) t := by
  have h0 : 0 < t := by linarith
  have hl := log_pos ht
  have hs : 0 < √t := sqrt_pos.mpr h0
  have hsq : √t ^ 2 = t := sq_sqrt h0.le
  have hL := Real.hasDerivAt_log h0.ne'
  have hS := Real.hasDerivAt_sqrt h0.ne'
  have h := ((hS.const_mul 2).div (hL.pow 2) (pow_ne_zero 2 hl.ne')).mul
    (((hasDerivAt_const t (8 : ℝ)).div hL hl.ne').const_add 1)
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, Pi.pow_apply]
  unfold f
  rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [hsq]]
  field_simp
  ring

theorem tail {a b : ℝ} (ha : exp 12 ≤ a) (hab : a ≤ b) : ∫ t in a..b, f t ≤ G b - G a := by
  have h1 : 1 < a := lt_of_lt_of_le (one_lt_exp_iff.mpr (by norm_num)) ha
  refine integral_f_le h1 hab (fun t ht ↦ hasDerivAt_G (lt_of_lt_of_le h1 ht.1)) fun t ht ↦ ?_
  have ht1 : 1 < t := lt_of_lt_of_le h1 ht.1
  have hl : 12 ≤ log t := (le_log_iff_exp_le (by linarith)).mpr (ha.trans ht.1)
  have : 0 ≤ (4 * log t - 48) / (√t * log t ^ 4) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- The chord of `1 / u²` on `[p, q]` bounds it above, so `f` integrates to at most this. -/
theorem piece {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    ∫ t in exp p..exp q, f t ≤ exp (q / 2) * (2 / q ^ 2 + 4 * (p + q) / (p ^ 2 * q ^ 2))
      - exp (p / 2) * (2 / p ^ 2 + 4 * (p + q) / (p ^ 2 * q ^ 2)) := by
  have hq : 0 < q := hp.trans hpq
  set k : ℝ := (p + q) / (p ^ 2 * q ^ 2) with hk
  have h1 : 1 < exp p := one_lt_exp_iff.mpr hp
  have key := integral_f_le (G := fun t ↦ √t * (2 * (1 / p ^ 2 + k * p) + 4 * k - 2 * k * log t))
    (G' := fun t ↦ (1 / p ^ 2 + k * p - k * log t) / √t) h1 (exp_le_exp.mpr hpq.le) ?_ ?_
  · have e1 : √(exp q) = exp (q / 2) := (exp_half q).symm
    have e2 : √(exp p) = exp (p / 2) := (exp_half p).symm
    simp only [log_exp, e1, e2] at key
    refine key.trans_eq ?_
    rw [hk]
    field_simp
    ring
  · intro t ht
    have h0 : 0 < t := (exp_pos p).trans_le ht.1
    have hs : 0 < √t := sqrt_pos.mpr h0
    have hsq : √t ^ 2 = t := sq_sqrt h0.le
    have h := (Real.hasDerivAt_sqrt h0.ne').mul
      (((Real.hasDerivAt_log h0.ne').const_mul (2 * k)).const_sub
        (2 * (1 / p ^ 2 + k * p) + 4 * k))
    refine h.congr_deriv ?_
    rw [show t⁻¹ = (√t ^ 2)⁻¹ by rw [hsq]]
    field_simp
    ring
  · intro t ht
    have h0 : 0 < t := (exp_pos p).trans_le ht.1
    have hs : 0 < √t := sqrt_pos.mpr h0
    have hl1 : p ≤ log t := (le_log_iff_exp_le h0).mpr ht.1
    have hl2 : log t ≤ q := (log_le_iff_le_exp h0).mpr ht.2
    set L := log t
    have hL : 0 < L := hp.trans_le hl1
    have hf : f t = (1 / L ^ 2) / √t := by
      change 1 / (√t * L ^ 2) = _
      field_simp
    rw [hf]
    refine div_le_div_of_nonneg_right ?_ hs.le
    have : 1 / p ^ 2 + k * p - k * L - 1 / L ^ 2
        = (L - p) * (q - L) * (L * (p + q) + p * q) / (p ^ 2 * q ^ 2 * L ^ 2) := by
      rw [hk]; field_simp; ring
    have : 0 ≤ 1 / p ^ 2 + k * p - k * L - 1 / L ^ 2 := by
      rw [this]
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
        (by positivity)
    linarith

theorem base : ∫ t in exp 2.4..exp 16, f t ≤ G (exp 16) := by
  have hi : ∀ {p q : ℝ}, 0 < p → p ≤ q → IntervalIntegrable f volume (exp p) (exp q) :=
    fun hp hpq ↦ intervalIntegrable_f (one_lt_exp_iff.mpr hp) (exp_le_exp.mpr hpq)
  have s : ∀ {q r : ℝ}, 2.4 ≤ q → q ≤ r → ∫ t in exp 2.4..exp r, f t
      = (∫ t in exp 2.4..exp q, f t) + ∫ t in exp q..exp r, f t := fun h1 h2 ↦
    (intervalIntegral.integral_add_adjacent_intervals (hi (by norm_num) h1)
      (hi (by linarith) h2)).symm
  rw [s (q := 14) (by norm_num) (by norm_num), s (q := 12) (by norm_num) (by norm_num),
    s (q := 10) (by norm_num) (by norm_num), s (q := 8) (by norm_num) (by norm_num),
    s (q := 6) (by norm_num) (by norm_num), s (q := 4) (by norm_num) (by norm_num)]
  have p1 := piece (p := 2.4) (q := 4) (by norm_num) (by norm_num)
  have p2 := piece (p := 4) (q := 6) (by norm_num) (by norm_num)
  have p3 := piece (p := 6) (q := 8) (by norm_num) (by norm_num)
  have p4 := piece (p := 8) (q := 10) (by norm_num) (by norm_num)
  have p5 := piece (p := 10) (q := 12) (by norm_num) (by norm_num)
  have p6 := piece (p := 12) (q := 14) (by norm_num) (by norm_num)
  have p7 := piece (p := 14) (q := 16) (by norm_num) (by norm_num)
  have hG : G (exp 16) = exp 8 * (3 / 256) := by
    unfold G
    rw [log_exp, ← exp_half, show (16 : ℝ) / 2 = 8 by norm_num]
    ring
  have hpow : ∀ n : ℕ, exp (n : ℝ) = exp 1 ^ n := fun n ↦ by rw [← exp_nat_mul, mul_one]
  have up : ∀ n : ℕ, exp (n : ℝ) ≤ 2.7182818286 ^ n := fun n ↦ by
    rw [hpow]; exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n
  have lo : ∀ n : ℕ, (2.7182818283 : ℝ) ^ n ≤ exp (n : ℝ) := fun n ↦ by
    rw [hpow]; exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n
  have h12 : (3.3 : ℝ) ≤ exp 1.2 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (exp_pos _).le ?_
    rw [← exp_nat_mul, show ((5 : ℕ) : ℝ) * 1.2 = ((6 : ℕ) : ℝ) by norm_num]
    exact le_trans (by norm_num) (lo 6)
  have u2 := up 2; have u3 := up 3; have u4 := up 4; have u5 := up 5
  have u6 := up 6; have u7 := up 7; have l8 := lo 8
  rw [hG]
  norm_num at p1 p2 p3 p4 p5 p6 p7 u2 u3 u4 u5 u6 u7 l8 h12 ⊢
  linarith

/-- (6.14) with `8` in place of `5`. -/
theorem integral_f_le_G {a x : ℝ} (ha : 12 ≤ a) (hax : a ≤ x) (hx : (10 : ℝ) ^ 7 ≤ x) :
    ∫ t in a..x, f t ≤ G x := by
  have hpow : ∀ n : ℕ, exp (n : ℝ) ≤ 2.7182818286 ^ n := fun n ↦ by
    rw [show exp (n : ℝ) = exp 1 ^ n by rw [← exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n
  have h16 : exp 16 ≤ x := by
    have := hpow 16
    norm_num at this hx
    linarith
  have h24 : exp 2.4 ≤ a := by
    refine le_trans ?_ ha
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← exp_nat_mul, show ((5 : ℕ) : ℝ) * 2.4 = ((12 : ℕ) : ℝ) by norm_num]
    exact (hpow 12).trans (by norm_num)
  have h1 : 1 < exp 2.4 := one_lt_exp_iff.mpr (by norm_num)
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_f h1 h24) (intervalIntegrable_f (h1.trans_le h24) hax)
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_f h1 (exp_le_exp.mpr (by norm_num : (2.4 : ℝ) ≤ 16)))
    (intervalIntegrable_f (one_lt_exp_iff.mpr (by norm_num)) h16)
  have hpos : 0 ≤ ∫ t in exp 2.4..a, f t :=
    intervalIntegral.integral_nonneg h24 fun t _ ↦ f_nonneg t
  have ht := tail (exp_le_exp.mpr (by norm_num : (12 : ℝ) ≤ 16)) h16
  linarith [base]

/-! ### The lemma -/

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

theorem challenge_proof : Buthe.v5.lemma_3_bounds := by
  intro a b c C _ ha _ hc hC h x hx
  obtain ⟨hx1, hxb⟩ := hx
  have hax : a ≤ x := (le_max_left _ _).trans hx1
  have hx7 : (10 : ℝ) ^ 7 ≤ x := (le_max_right _ _).trans hx1
  have ha1 : 1 < a := by linarith
  have h0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hs : 0 < √x := sqrt_pos.mpr h0
  have hfi := intervalIntegrable_f ha1 hax
  have hri : IntervalIntegrable (fun t ↦ (t - Chebyshev.theta t) / (t * log t ^ 2)) volume a x := by
    refine (intervalIntegrable_sub_div ha1 hax).neg.congr_ae ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simp only [Pi.neg_apply]
    ring
  have hF := integral_f_le_G ha.le hax hx7
  have hF0 : 0 ≤ ∫ t in a..x, f t := intervalIntegral.integral_nonneg hax fun t _ ↦ f_nonneg t
  have hup : (∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2)) ≤ C * G x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hF hC)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax hri (hfi.const_mul C) fun t ht ↦ ?_
    rw [integrand_eq (ha1.trans_le ht.1)]
    exact mul_le_mul_of_nonneg_right (h t ⟨ht.1, ht.2.trans hxb⟩).2 (f_nonneg t)
  have hlo : c * G x ≤ ∫ t in a..x, (t - Chebyshev.theta t) / (t * log t ^ 2) := by
    refine le_trans (mul_le_mul_of_nonpos_left hF hc) ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hax (hfi.const_mul c) hri fun t ht ↦ ?_
    rw [integrand_eq (ha1.trans_le ht.1)]
    exact mul_le_mul_of_nonneg_right (h t ⟨ht.1, ht.2.trans hxb⟩).1 (f_nonneg t)
  have hk : 0 < log x / √x := by positivity
  have hG : ∀ D : ℝ, D * G x * (log x / √x) = 2 * D / log x * (1 + 8 / log x) := fun D ↦ by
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

end Buthe.v5.Dev

theorem Buthe.v5.challenge_lemma_3_bounds : Buthe.v5.lemma_3_bounds :=
  Buthe.v5.Dev.challenge_proof
