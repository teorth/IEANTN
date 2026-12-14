/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Buthe.v4.Conclusions
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Chebyshev
import PrimesCert

/-!
# Stieltjes identity, `-A(1500)` bound, and `G₃` integral bound for `ButheTheorem2Pi.v1`

Establishes:
* The exact Stieltjes identity (6.17) at `a = 1500`:
  `li x - π(x) = (x - θ(x)) / log x + ∫_{1500}^x (t - θ(t)) / (t log² t) dt - A(1500)`.
* An upper bound `-A(1500) ≤ 3.76`, combining:
  - `∫₀² g ≤ 1.081` from antitonicity of `g(t) = 1/log t - 1/(t - 1)` on `(0, 1)` and `(1, ∞)`,
  - `Li 1500 ≤ 246.845` from convexity of `1 / log t` (80-step dyadic trapezoid rule),
  - `π(1500) = 239` and `θ(1500) ≤ (4219 / 2) log 2` from `PrimesCert`.
* An upper bound `∫_{1500}^x dt / (√t log² t) ≤ 31.51 + G₃(x) - G₃(e¹⁶)` for all `x ≥ e¹⁶`, where
  `G₃(t) = (2√t / log² t) (1 + 4 / log t + 48 / log² t)` satisfies `G₃'(t) ≥ 1 / (√t log² t)` on
  `[e¹⁶, ∞)`.
* Because `1.94 * (31.51 - G₃(e¹⁶)) + 3.76 ≤ 0`, the constant term drops out completely, leaving
  `(li x - π(x)) / (√x / log x) ≤ (x - θ(x))/√x + 3.88/log x + 15.52/log² x + 186.24/log³ x`
  for every `x ∈ [10⁷, 10¹⁹]`.
-/

namespace ButheTheorem2PiSol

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

/-! ### Elementary logarithm Taylor bounds & antitonicity of `g` -/

theorem log_one_add_ge {r : ℝ} (hr : 0 ≤ r) :
    r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4 ≤ log (1 + r) := by
  let h : ℝ → ℝ := fun s => log (1 + s) - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4)
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp hs]
      exact ((continuousAt_log hpos.ne').comp (by fun_prop)).sub (by fun_prop) |>.continuousWithinAt
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp (interior_subset hs)]
      have hd : HasDerivAt h (s ^ 4 / (1 + s)) s := by
        have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + s)⁻¹ * 1) s :=
          (Real.hasDerivAt_log hpos.ne').comp s ((hasDerivAt_id s).const_add 1)
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
            (1 - s + s ^ 2 - s ^ 3) s := by
          have := (((hasDerivAt_id s).sub (((hasDerivAt_pow 2 s).div_const 2))).add
            ((hasDerivAt_pow 3 s).div_const 3)).sub ((hasDerivAt_pow 4 s).div_const 4)
          refine this.congr_deriv ?_
          ring
        refine (h1.sub h2).congr_deriv ?_
        field_simp
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp (interior_subset hs)]
      have hd : HasDerivAt h (s ^ 4 / (1 + s)) s := by
        have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + s)⁻¹ * 1) s :=
          (Real.hasDerivAt_log hpos.ne').comp s ((hasDerivAt_id s).const_add 1)
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
            (1 - s + s ^ 2 - s ^ 3) s := by
          have := (((hasDerivAt_id s).sub (((hasDerivAt_pow 2 s).div_const 2))).add
            ((hasDerivAt_pow 3 s).div_const 3)).sub ((hasDerivAt_pow 4 s).div_const 4)
          refine this.congr_deriv ?_
          ring
        refine (h1.sub h2).congr_deriv ?_
        field_simp
        ring
      rw [hd.deriv]
      positivity
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hr) hr
  simp only [h, add_zero, log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h0
  linarith

theorem log_one_add_le {r : ℝ} (hr : 0 ≤ r) :
    log (1 + r) ≤ r - r ^ 2 / 2 + r ^ 3 / 3 := by
  let h : ℝ → ℝ := fun s => (s - s ^ 2 / 2 + s ^ 3 / 3) - log (1 + s)
  have hmono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp hs]
      exact (ContinuousAt.sub (by fun_prop)
        ((continuousAt_log hpos.ne').comp (by fun_prop))).continuousWithinAt
    · intro s hs
      have hpos : (0 : ℝ) < 1 + s := by linarith [mem_Ici.mp (interior_subset hs)]
      have hd : HasDerivAt h (s ^ 3 / (1 + s)) s := by
        have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + s)⁻¹ * 1) s :=
          (Real.hasDerivAt_log hpos.ne').comp s ((hasDerivAt_id s).const_add 1)
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3)
            (1 - s + s ^ 2) s := by
          have := ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 3 s).div_const 3)
          refine this.congr_deriv ?_
          ring
        refine (h2.sub h1).congr_deriv ?_
        field_simp
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := mem_Ici.mp (interior_subset hs)
      have hpos : (0 : ℝ) < 1 + s := by linarith
      have hd : HasDerivAt h (s ^ 3 / (1 + s)) s := by
        have h1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + s)⁻¹ * 1) s :=
          (Real.hasDerivAt_log hpos.ne').comp s ((hasDerivAt_id s).const_add 1)
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2 + t ^ 3 / 3)
            (1 - s + s ^ 2) s := by
          have := ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 3 s).div_const 3)
          refine this.congr_deriv ?_
          ring
        refine (h2.sub h1).congr_deriv ?_
        field_simp
        ring
      rw [hd.deriv]
      positivity
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (mem_Ici.mpr hr) hr
  simp only [h, add_zero, log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h0
  linarith

theorem two_log_le_sub_inv {s : ℝ} (hs : 1 ≤ s) : 2 * log s ≤ s - s⁻¹ := by
  let q : ℝ → ℝ := fun t => t - t⁻¹ - 2 * log t
  have hmono : MonotoneOn q (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [mem_Ici.mp ht]
      exact ((continuousAt_id.sub (continuousAt_inv₀ ht0.ne')).sub
        (continuousAt_const.mul (continuousAt_log ht0.ne'))).continuousWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [mem_Ici.mp (interior_subset ht)]
      have hd : HasDerivAt q ((1 - t⁻¹) ^ 2) t := by
        have h1 : HasDerivAt (fun u : ℝ => u - u⁻¹) (1 - -(t ^ 2)⁻¹) t :=
          (hasDerivAt_id t).sub (hasDerivAt_inv ht0.ne')
        have h2 : HasDerivAt (fun u : ℝ => 2 * log u) (2 * t⁻¹) t :=
          (Real.hasDerivAt_log ht0.ne').const_mul 2
        refine (h1.sub h2).congr_deriv ?_
        field_simp
        ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [mem_Ici.mp (interior_subset ht)]
      have hd : HasDerivAt q ((1 - t⁻¹) ^ 2) t := by
        have h1 : HasDerivAt (fun u : ℝ => u - u⁻¹) (1 - -(t ^ 2)⁻¹) t :=
          (hasDerivAt_id t).sub (hasDerivAt_inv ht0.ne')
        have h2 : HasDerivAt (fun u : ℝ => 2 * log u) (2 * t⁻¹) t :=
          (Real.hasDerivAt_log ht0.ne').const_mul 2
        refine (h1.sub h2).congr_deriv ?_
        field_simp
        ring
      rw [hd.deriv]
      positivity
  have h0 := hmono (show (1 : ℝ) ∈ Ici 1 by simp) (mem_Ici.mpr hs) hs
  simp only [q, inv_one, sub_self, log_one, mul_zero] at h0
  linarith

theorem mul_sq_log_le_sq_sub {t : ℝ} (ht : 0 < t) : t * (log t) ^ 2 ≤ (t - 1) ^ 2 := by
  rcases le_or_gt 1 t with h1 | h1
  · set s := √t
    have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt h1
    have hs0 : 0 < s := by linarith
    have hsq : s ^ 2 = t := sq_sqrt ht.le
    have hlog : log t = 2 * log s := by rw [← hsq, log_pow]; norm_num
    have h2 := two_log_le_sub_inv hs1
    have hnonneg : 0 ≤ 2 * log s := mul_nonneg (by norm_num) (log_nonneg hs1)
    have hmul : s * (2 * log s) ≤ s * (s - s⁻¹) := mul_le_mul_of_nonneg_left h2 hs0.le
    have hsimp : s * (s - s⁻¹) = t - 1 := by
      have : s * (s - s⁻¹) = s ^ 2 - 1 := by field_simp
      rw [this, hsq]
    rw [hsimp] at hmul
    have hsq2 : (s * (2 * log s)) ^ 2 ≤ (t - 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs0.le hnonneg) hmul 2
    rw [hlog]
    calc t * (2 * log s) ^ 2 = (s * (2 * log s)) ^ 2 := by rw [← hsq]; ring
      _ ≤ (t - 1) ^ 2 := hsq2
  · have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr h1.le
    set s := √(t⁻¹)
    have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hinv
    have hs0 : 0 < s := by linarith
    have hsq : s ^ 2 = t⁻¹ := sq_sqrt (inv_pos.mpr ht).le
    have hlog : log (t⁻¹) = 2 * log s := by rw [← hsq, log_pow]; norm_num
    have h2 := two_log_le_sub_inv hs1
    have hnonneg : 0 ≤ 2 * log s := mul_nonneg (by norm_num) (log_nonneg hs1)
    have hmul : s * (2 * log s) ≤ s * (s - s⁻¹) := mul_le_mul_of_nonneg_left h2 hs0.le
    have hsimp : s * (s - s⁻¹) = t⁻¹ - 1 := by
      have : s * (s - s⁻¹) = s ^ 2 - 1 := by field_simp
      rw [this, hsq]
    rw [hsimp] at hmul
    have hsq2 : (s * (2 * log s)) ^ 2 ≤ (t⁻¹ - 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs0.le hnonneg) hmul 2
    have hlogt : log t ^ 2 = (2 * log s) ^ 2 := by
      rw [← hlog, log_inv, neg_sq]
    have hmul_t : t ^ 2 * (t⁻¹ * (2 * log s) ^ 2) ≤ t ^ 2 * (t⁻¹ - 1) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc t⁻¹ * (2 * log s) ^ 2 = (s * (2 * log s)) ^ 2 := by rw [← hsq]; ring
        _ ≤ (t⁻¹ - 1) ^ 2 := hsq2
    have hlhs : t ^ 2 * (t⁻¹ * (2 * log s) ^ 2) = t * (2 * log s) ^ 2 := by field_simp
    have hrhs : t ^ 2 * (t⁻¹ - 1) ^ 2 = (t - 1) ^ 2 := by field_simp; ring
    rw [hlhs, hrhs] at hmul_t
    rw [hlogt]
    exact hmul_t

theorem hasDerivAt_g {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    HasDerivAt g ((t * (log t) ^ 2 - (t - 1) ^ 2) / (t * (log t) ^ 2 * (t - 1) ^ 2)) t := by
  have hlog : log t ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne h1 with h | h
    · exact (log_neg ht h).ne h0
    · exact (log_pos h).ne' h0
  have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hL : HasDerivAt (fun u : ℝ => 1 / log u) (-(t⁻¹) / (log t) ^ 2) t := by
    have := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht.ne') hlog
    refine this.congr_deriv ?_
    ring
  have hP : HasDerivAt (fun u : ℝ => 1 / (u - 1)) (-1 / (t - 1) ^ 2) t := by
    have := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).sub_const 1) hsub
    refine this.congr_deriv ?_
    simp only [id_eq]; ring
  refine (hL.sub hP).congr_deriv ?_
  field_simp
  ring

theorem g_antitoneOn_Ioo : AntitoneOn g (Ioo 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
  · intro t ht
    exact (hasDerivAt_g ht.1 ht.2.ne).continuousAt.continuousWithinAt
  · intro t ht
    have h := interior_subset ht
    exact (hasDerivAt_g h.1 h.2.ne).differentiableAt.differentiableWithinAt
  · intro t ht
    have h := interior_subset ht
    have ht0 : 0 < t := h.1
    rw [(hasDerivAt_g ht0 h.2.ne).deriv]
    have hnum : t * (log t) ^ 2 - (t - 1) ^ 2 ≤ 0 := by linarith [mul_sq_log_le_sq_sub ht0]
    have hden : 0 ≤ t * (log t) ^ 2 * (t - 1) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden

theorem g_antitoneOn_Ioi : AntitoneOn g (Ioi 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 1) ?_ ?_ ?_
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    exact (hasDerivAt_g (by linarith) ht1.ne').continuousAt.continuousWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    exact (hasDerivAt_g (by linarith) ht1.ne').differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have ht0 : 0 < t := by linarith
    rw [(hasDerivAt_g ht0 ht1.ne').deriv]
    have hnum : t * (log t) ^ 2 - (t - 1) ^ 2 ≤ 0 := by linarith [mul_sq_log_le_sq_sub ht0]
    have hden : 0 ≤ t * (log t) ^ 2 * (t - 1) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg hnum hden

theorem g_le_half_of_gt_one {t : ℝ} (ht : 1 < t) : g t ≤ 1 / 2 := by
  have hlog_ge : 2 * (t - 1) / (t + 1) ≤ log t := by
    let h : ℝ → ℝ := fun u => log u - 2 * (u - 1) / (u + 1)
    have hmono : MonotoneOn h (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · intro u hu
        have hu1 : 1 ≤ u := mem_Ici.mp hu
        exact ((continuousAt_log (by linarith)).sub
          ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
            (continuousAt_id.add continuousAt_const) (by change u + 1 ≠ 0; linarith))).continuousWithinAt
      · intro u hu
        have hu1 : 1 ≤ u := mem_Ici.mp (interior_subset hu)
        have hd : HasDerivAt h ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := by
          have h1 := Real.hasDerivAt_log (show u ≠ 0 by linarith)
          have h2 : HasDerivAt (fun v : ℝ => 2 * (v - 1) / (v + 1)) (4 / (u + 1) ^ 2) u := by
            have := (((hasDerivAt_id u).sub_const 1).const_mul 2).div
              ((hasDerivAt_id u).add_const 1) (by change u + 1 ≠ 0; linarith)
            refine this.congr_deriv ?_
            simp only [id_eq]; ring
          refine (h1.sub h2).congr_deriv ?_
          field_simp; ring
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        have hu1 : 1 ≤ u := mem_Ici.mp (interior_subset hu)
        have hd : HasDerivAt h ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := by
          have h1 := Real.hasDerivAt_log (show u ≠ 0 by linarith)
          have h2 : HasDerivAt (fun v : ℝ => 2 * (v - 1) / (v + 1)) (4 / (u + 1) ^ 2) u := by
            have := (((hasDerivAt_id u).sub_const 1).const_mul 2).div
              ((hasDerivAt_id u).add_const 1) (by change u + 1 ≠ 0; linarith)
            refine this.congr_deriv ?_
            simp only [id_eq]; ring
          refine (h1.sub h2).congr_deriv ?_
          field_simp; ring
        rw [hd.deriv]; positivity
    have h0 := hmono (show (1 : ℝ) ∈ Ici 1 by simp) (mem_Ici.mpr ht.le) ht.le
    simp only [h, log_one, sub_self, mul_zero, zero_div] at h0
    linarith
  have hlog_pos : 0 < log t := log_pos ht
  have ht1 : 0 < t - 1 := by linarith
  have hmul : 2 * (t - 1) ≤ log t * (t + 1) := (div_le_iff₀ (by linarith : (0 : ℝ) < t + 1)).mp hlog_ge
  unfold g
  rw [div_sub_div _ _ hlog_pos.ne' ht1.ne', div_le_div_iff₀ (mul_pos hlog_pos ht1) (by norm_num)]
  nlinarith

/-! ### Certified upper bound `∫₀² g ≤ 1.077` -/

private lemma integral_g_Ioc_le {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hM : ∀ t ∈ Ioo a b, g t ≤ M) :
    ∫ t in Ioc a b, g t ≤ (b - a) * M := by
  have hint : IntegrableOn g (Ioc a b) :=
    (integrableOn_g b).mono_set (Ioc_subset_Ioc_left ha)
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc a b) := integrableOn_const (by simp)
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), g t ≤ M := by
    have hmeas : volume.restrict (Ioc a b) {b} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton b)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [compl_mem_ae_iff.mpr hmeas, self_mem_ae_restrict measurableSet_Ioc] with t hne ht
    have ht_ioo : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 (by simpa using hne)⟩
    exact hM t ht_ioo
  calc ∫ t in Ioc a b, g t ≤ ∫ _ in Ioc a b, M := setIntegral_mono_ae_restrict hint hconst hae
    _ = (b - a) * M := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]

/-- Elementary certified lower bound on `log t` for `t > 1`, writing `t = 2^m * (1 + r)` or
`t = 2^(m+1) / (1 + s)`. -/
private lemma log_ge_of_dyadic_lo {t : ℝ} (m : ℕ) {r c : ℝ}
    (hr : 0 ≤ r) (ht : t = (2 : ℝ) ^ m * (1 + r))
    (hc : c ≤ (m : ℝ) * 0.6931471803 + (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4)) :
    c ≤ log t := by
  rw [ht, log_mul (by positivity) (by linarith), log_pow]
  have hl2 : (0.6931471803 : ℝ) ≤ log 2 := log_two_gt_d9.le
  have h1 : (m : ℝ) * 0.6931471803 ≤ (m : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg m)
  have h2 := log_one_add_ge hr
  linarith

private lemma log_ge_of_dyadic_hi {t : ℝ} (m : ℕ) {s c : ℝ}
    (hs : 0 ≤ s) (ht : t = (2 : ℝ) ^ (m + 1) / (1 + s))
    (hc : c ≤ ((m + 1 : ℕ) : ℝ) * 0.6931471803 - (s - s ^ 2 / 2 + s ^ 3 / 3)) :
    c ≤ log t := by
  rw [ht, log_div (by positivity) (by linarith), log_pow]
  have hl2 : (0.6931471803 : ℝ) ≤ log 2 := log_two_gt_d9.le
  have h1 : ((m + 1 : ℕ) : ℝ) * 0.6931471803 ≤ ((m + 1 : ℕ) : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
  have h2 := log_one_add_le hs
  linarith

private lemma log_le_of_dyadic_lo {t : ℝ} (m : ℕ) {r c : ℝ}
    (hr : 0 ≤ r) (ht : t = (2 : ℝ) ^ m * (1 + r))
    (hc : (m : ℝ) * 0.6931471808 + (r - r ^ 2 / 2 + r ^ 3 / 3) ≤ c) :
    log t ≤ c := by
  rw [ht, log_mul (by positivity) (by linarith), log_pow]
  have hl2 : log 2 ≤ (0.6931471808 : ℝ) := log_two_lt_d9.le
  have h1 : (m : ℝ) * log 2 ≤ (m : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg m)
  have h2 := log_one_add_le hr
  linarith

private lemma log_le_of_dyadic_hi {t : ℝ} (m : ℕ) {s c : ℝ}
    (hs : 0 ≤ s) (ht : t = (2 : ℝ) ^ (m + 1) / (1 + s))
    (hc : ((m + 1 : ℕ) : ℝ) * 0.6931471808 - (s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4) ≤ c) :
    log t ≤ c := by
  rw [ht, log_div (by positivity) (by linarith), log_pow]
  have hl2 : log 2 ≤ (0.6931471808 : ℝ) := log_two_lt_d9.le
  have h1 : ((m + 1 : ℕ) : ℝ) * log 2 ≤ ((m + 1 : ℕ) : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
  have h2 := log_one_add_ge hs
  linarith

private lemma g_le_of_lt_one_log_ub {a M : ℝ} (c : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hc : log a⁻¹ ≤ c) (hM : 1 / (1 - a) - 1 / c ≤ M) :
    g a ≤ M := by
  have ha1_inv : 1 < a⁻¹ := (one_lt_inv₀ ha0).mpr ha1
  have hlog_pos : 0 < log a⁻¹ := log_pos ha1_inv
  have hlog : log a = -log a⁻¹ := by rw [log_inv, neg_neg]
  have hga : g a = 1 / (1 - a) - 1 / log a⁻¹ := by
    unfold g
    rw [hlog]
    have h1 : a - 1 ≠ 0 := by linarith
    have h2 : 1 - a ≠ 0 := by linarith
    have h3 : log a⁻¹ ≠ 0 := hlog_pos.ne'
    field_simp
    ring
  rw [hga]
  have hinv : 1 / c ≤ 1 / log a⁻¹ := one_div_le_one_div_of_le hlog_pos hc
  linarith

private lemma g_le_of_gt_one_log_lb {a M : ℝ} (c : ℝ)
    (hc0 : 0 < c) (hc : c ≤ log a) (hM : 1 / c - 1 / (a - 1) ≤ M) :
    g a ≤ M := by
  unfold g
  have hinv : 1 / log a ≤ 1 / c := one_div_le_one_div_of_le hc0 hc
  linarith

theorem li_2_le : ∫ t in Ioc (0 : ℝ) 2, g t ≤ 1.081 := by
  have hsplit : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c →
      ∫ t in Ioc a c, g t = (∫ t in Ioc a b, g t) + ∫ t in Ioc b c, g t := by
    intro a b c ha hab hbc
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
      setIntegral_union (Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1])
        measurableSet_Ioc
        ((integrableOn_g c).mono_set (Ioc_subset_Ioc ha hbc))
        ((integrableOn_g c).mono_set (Ioc_subset_Ioc_left (ha.trans hab)))]
  -- Split [0, 2] at 1/32, 1/16, 1/8, 3/16, 1/4, 3/8, 1/2, 5/8, 3/4, 7/8, 1, 5/4, 3/2, 7/4, 2.
  have h_0_1 : ∫ t in Ioc (0 : ℝ) 1, g t ≤ 0.6005 := by
    have p1 : ∫ t in Ioc (0 : ℝ) (1/32), g t ≤ (1/32 - 0) * 1 :=
      integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => (g_mem_Icc ht.1).2
    have p2 : ∫ t in Ioc (1/32 : ℝ) (1/16), g t ≤ (1/16 - 1/32) * (32/31 - 1 / (5 * 0.6931471808)) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub (5 * 0.6931471808) (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 5 (r := 0) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p3 : ∫ t in Ioc (1/16 : ℝ) (1/8), g t ≤ (1/8 - 1/16) * (16/15 - 1 / (4 * 0.6931471808)) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub (4 * 0.6931471808) (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 4 (r := 0) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p4 : ∫ t in Ioc (1/8 : ℝ) (3/16), g t ≤ (3/16 - 1/8) * (8/7 - 1 / (3 * 0.6931471808)) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub (3 * 0.6931471808) (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 3 (r := 0) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p5 : ∫ t in Ioc (3/16 : ℝ) (1/4), g t ≤ (1/4 - 3/16) * (16/13 - 1 / 1.6765) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub 1.6765 (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 2 (r := 1/3) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p6 : ∫ t in Ioc (1/4 : ℝ) (3/8), g t ≤ (3/8 - 1/4) * (4/3 - 1 / (2 * 0.6931471808)) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub (2 * 0.6931471808) (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 2 (r := 0) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p7 : ∫ t in Ioc (3/8 : ℝ) (1/2), g t ≤ (1/2 - 3/8) * (8/5 - 1 / 0.9833) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub 0.9833 (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 1 (r := 1/3) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p8 : ∫ t in Ioc (1/2 : ℝ) (5/8), g t ≤ (5/8 - 1/2) * (2 - 1 / 0.6931471808) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub 0.6931471808 (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 1 (r := 0) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p9 : ∫ t in Ioc (5/8 : ℝ) (3/4), g t ≤ (3/4 - 5/8) * (8/3 - 1 / 0.4702) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub 0.4702 (by norm_num) (by norm_num)
        (log_le_of_dyadic_hi 0 (s := 1/4) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p10 : ∫ t in Ioc (3/4 : ℝ) (7/8), g t ≤ (7/8 - 3/4) * (4 - 1 / 0.2902) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2.trans (by norm_num)⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub 0.2902 (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 0 (r := 1/3) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have p11 : ∫ t in Ioc (7/8 : ℝ) 1, g t ≤ (1 - 7/8) * (8 - 1 / 0.13363) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioo ⟨by norm_num, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1.le).trans ?_
      refine g_le_of_lt_one_log_ub 0.13363 (by norm_num) (by norm_num)
        (log_le_of_dyadic_lo 0 (r := 1/7) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    rw [hsplit (b := 7/8) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 3/4) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 5/8) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 1/2) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 3/8) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 1/4) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 3/16) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 1/8) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 1/16) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 1/32) (by norm_num) (by norm_num) (by norm_num)]
    norm_num at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ⊢
    linarith
  have h_1_2 : ∫ t in Ioc (1 : ℝ) 2, g t ≤ 0.4805 := by
    have q1 : ∫ t in Ioc (1 : ℝ) (5/4), g t ≤ (5/4 - 1) * (1 / 2) :=
      integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => g_le_half_of_gt_one ht.1
    have q2 : ∫ t in Ioc (5/4 : ℝ) (3/2), g t ≤ (3/2 - 5/4) * (1 / 0.2229 - 4) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioi (by norm_num) (mem_Ioi.mpr (by linarith [ht.1])) ht.1.le).trans ?_
      refine g_le_of_gt_one_log_lb 0.2229 (by norm_num)
        (log_ge_of_dyadic_lo 0 (r := 1/4) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have q3 : ∫ t in Ioc (3/2 : ℝ) (7/4), g t ≤ (7/4 - 3/2) * (1 / 0.4030 - 2) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioi (by norm_num) (mem_Ioi.mpr (by linarith [ht.1])) ht.1.le).trans ?_
      refine g_le_of_gt_one_log_lb 0.4030 (by norm_num)
        (log_ge_of_dyadic_hi 0 (s := 1/3) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have q4 : ∫ t in Ioc (7/4 : ℝ) 2, g t ≤ (2 - 7/4) * (1 / 0.5595 - 4/3) := by
      refine integral_g_Ioc_le (by norm_num) (by norm_num) fun t ht => ?_
      refine (g_antitoneOn_Ioi (by norm_num) (mem_Ioi.mpr (by linarith [ht.1])) ht.1.le).trans ?_
      refine g_le_of_gt_one_log_lb 0.5595 (by norm_num)
        (log_ge_of_dyadic_hi 0 (s := 1/7) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    rw [hsplit (b := 7/4) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 3/2) (by norm_num) (by norm_num) (by norm_num),
        hsplit (b := 5/4) (by norm_num) (by norm_num) (by norm_num)]
    norm_num at q1 q2 q3 q4 ⊢
    linarith
  rw [hsplit (b := 1) (by norm_num) (by norm_num) (by norm_num)]
  linarith

/-! ### Convexity of `1 / log t` and trapezoid upper bound for `Li 1500` -/

theorem convexOn_inv_log : ConvexOn ℝ (Ioi (1 : ℝ)) (fun t => 1 / log t) := by
  refine convexOn_of_deriv2_nonneg (convex_Ioi 1) ?_ ?_ ?_ ?_
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    exact (continuousAt_const.div (continuousAt_log (by linarith)) (log_pos ht1).ne').continuousWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have hd : HasDerivAt (fun u : ℝ => 1 / log u) (-1 / (t * log t ^ 2)) t := by
      have := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos ht1).ne'
      refine this.congr_deriv ?_; field_simp; ring
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have heq : deriv (fun u : ℝ => 1 / log u) =ᶠ[𝓝 t] fun u => -1 / (u * log u ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      have hu1 : 1 < u := mem_Ioi.mp hu
      have hd : HasDerivAt (fun v : ℝ => 1 / log v) (-1 / (u * log u ^ 2)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos hu1).ne'
        refine this.congr_deriv ?_; field_simp; ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun u : ℝ => -1 / (u * log u ^ 2))
        ((log t + 2) / (t ^ 2 * log t ^ 3)) t := by
      have hden : HasDerivAt (fun u : ℝ => u * log u ^ 2) (log t ^ 2 + 2 * log t) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_log (by linarith)).pow 2)
        refine h.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        have ht0 : t ≠ 0 := by linarith
        field_simp; ring
      have hlp : 0 < log t := log_pos ht1
      have hden_ne : t * log t ^ 2 ≠ 0 := by positivity
      have hq := (hasDerivAt_const t (-1 : ℝ)).div hden hden_ne
      refine hq.congr_deriv ?_
      have ht0 : t ≠ 0 := by linarith
      have hl0 : log t ≠ 0 := hlp.ne'
      field_simp; ring
    exact (hd2.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht1 : 1 < t := mem_Ioi.mp (interior_subset ht)
    have heq : deriv (fun u : ℝ => 1 / log u) =ᶠ[𝓝 t] fun u => -1 / (u * log u ^ 2) := by
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      have hu1 : 1 < u := mem_Ioi.mp hu
      have hd : HasDerivAt (fun v : ℝ => 1 / log v) (-1 / (u * log u ^ 2)) u := by
        have := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_log (by linarith)) (log_pos hu1).ne'
        refine this.congr_deriv ?_; field_simp; ring
      exact hd.deriv
    have hd2 : HasDerivAt (fun u : ℝ => -1 / (u * log u ^ 2))
        ((log t + 2) / (t ^ 2 * log t ^ 3)) t := by
      have hden : HasDerivAt (fun u : ℝ => u * log u ^ 2) (log t ^ 2 + 2 * log t) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_log (by linarith)).pow 2)
        refine h.congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        have ht0 : t ≠ 0 := by linarith
        field_simp; ring
      have hlp : 0 < log t := log_pos ht1
      have hden_ne : t * log t ^ 2 ≠ 0 := by positivity
      have hq := (hasDerivAt_const t (-1 : ℝ)).div hden hden_ne
      refine hq.congr_deriv ?_
      have ht0 : t ≠ 0 := by linarith
      have hl0 : log t ≠ 0 := hlp.ne'
      field_simp; ring
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [(hd2.congr_of_eventuallyEq heq).deriv]
    have hlp : 0 < log t := log_pos ht1
    positivity

theorem trapezoid_inv_log {a b la lb : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hla0 : 0 < la) (hlb0 : 0 < lb) (hla : la ≤ log a) (hlb : lb ≤ log b) :
    ∫ t in a..b, 1 / log t ≤ (b - a) / 2 * (1 / la + 1 / lb) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun t => 1 / log t) (uIcc a b) := fun t ht => by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt
  have hchord : ∀ t ∈ Icc a b,
      1 / log t ≤ 1 / log a + (1 / log b - 1 / log a) / (b - a) * (t - a) := by
    intro t ht
    have hba : 0 < b - a := by linarith
    set w := (t - a) / (b - a)
    have hw0 : 0 ≤ w := div_nonneg (by linarith [ht.1]) hba.le
    have hw1 : 0 ≤ 1 - w := by
      have : w ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
      linarith
    have hsum : (1 - w) + w = 1 := by ring
    have hcomb : (1 - w) • a + w • b = t := by
      simp only [smul_eq_mul, w]; field_simp; ring
    have hconv := convexOn_inv_log.2 (show a ∈ Ioi 1 from ha) (show b ∈ Ioi 1 from ha.trans hlt)
      hw1 hw0 hsum
    rw [hcomb] at hconv
    refine hconv.trans_eq ?_
    simp only [smul_eq_mul, w]
    field_simp; ring
  have hlin : IntervalIntegrable (fun t => 1 / log a + (1 / log b - 1 / log a) / (b - a) * (t - a))
      volume a b := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_mono := intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hlin hchord
  have hint_lin : ∫ t in a..b, (1 / log a + (1 / log b - 1 / log a) / (b - a) * (t - a))
      = (b - a) / 2 * (1 / log a + 1 / log b) := by
    have h1 : ∫ t in a..b, (t - a) = (b - a) ^ 2 / 2 := by
      rw [intervalIntegral.integral_comp_sub_right (fun t => t), integral_id]; ring
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t => (1 / log b - 1 / log a) / (b - a) * (t - a)).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1, smul_eq_mul]
    have hne : b - a ≠ 0 := by linarith
    field_simp; ring
  have hmono_ab : 1 / log a + 1 / log b ≤ 1 / la + 1 / lb :=
    add_le_add (one_div_le_one_div_of_le hla0 hla) (one_div_le_one_div_of_le hlb0 hlb)
  calc ∫ t in a..b, 1 / log t
      ≤ (b - a) / 2 * (1 / log a + 1 / log b) := hint_mono.trans_eq hint_lin
    _ ≤ (b - a) / 2 * (1 / la + 1 / lb) :=
      mul_le_mul_of_nonneg_left hmono_ab (by linarith)

/-- Rational lower bound for `log (q : ℝ)` where `q = 2^m * (1 + r)` (`r ≤ 1/2`) or
`q = 2^(m+1) / (1 + s)` (`s < 1/3`), evaluated purely in `ℚ`. -/
def dyadicLogLbQ (m : ℕ) (num den : ℕ) : ℚ :=
  let q : ℚ := (num : ℚ) / (den : ℚ)
  let base : ℚ := (2 : ℚ) ^ m
  let r : ℚ := q / base - 1
  if r ≤ 1 / 2 then
    (m : ℚ) * (6931471803 / 10000000000) + (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4)
  else
    let s : ℚ := ((2 : ℚ) ^ (m + 1)) / q - 1
    ((m + 1 : ℕ) : ℚ) * (6931471803 / 10000000000) - (s - s ^ 2 / 2 + s ^ 3 / 3)

theorem dyadicLogLbQ_sound (m num den : ℕ)
    (hden : 0 < den) (hlo : 2 ^ m * den ≤ num) (hhi : num ≤ 2 ^ (m + 1) * den) :
    (dyadicLogLbQ m num den : ℝ) ≤ log ((num : ℝ) / (den : ℝ)) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hloR : (2 : ℝ) ^ m * (den : ℝ) ≤ (num : ℝ) := by exact_mod_cast hlo
  have hhiR : (num : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (den : ℝ) := by exact_mod_cast hhi
  have hnumPos : (0 : ℝ) < (num : ℝ) := lt_of_lt_of_le (by positivity) hloR
  set q : ℚ := (num : ℚ) / (den : ℚ)
  set base : ℚ := (2 : ℚ) ^ m
  set r : ℚ := q / base - 1
  have hqR : (q : ℝ) = (num : ℝ) / (den : ℝ) := by simp [q]
  have hbaseR : (base : ℝ) = (2 : ℝ) ^ m := by simp [base]
  have hrR : (r : ℝ) = ((num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ m - 1 := by simp [r, hqR, hbaseR]
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by
    rw [hrR, sub_nonneg, le_div_iff₀ (by positivity), one_mul, le_div_iff₀ hdenR]
    exact hloR
  by_cases h : r ≤ 1 / 2
  · have hval : dyadicLogLbQ m num den =
        (m : ℚ) * (6931471803 / 10000000000) + (r - r ^ 2 / 2 + r ^ 3 / 3 - r ^ 4 / 4) := by
      simp only [dyadicLogLbQ, h, ↓reduceIte, r, base, q]
    rw [hval]
    push_cast
    refine log_ge_of_dyadic_lo m hr_nn ?_ (by norm_num [hrR])
    rw [hrR]; field_simp; ring
  · set s : ℚ := ((2 : ℚ) ^ (m + 1)) / q - 1
    have hval : dyadicLogLbQ m num den =
        ((m + 1 : ℕ) : ℚ) * (6931471803 / 10000000000) - (s - s ^ 2 / 2 + s ^ 3 / 3) := by
      simp only [dyadicLogLbQ, h, ↓reduceIte, s, r, base, q]
    have hsR : (s : ℝ) = (2 : ℝ) ^ (m + 1) / ((num : ℝ) / (den : ℝ)) - 1 := by simp [s, hqR]
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by
      rw [hsR, sub_nonneg, le_div_iff₀ (div_pos hnumPos hdenR), one_mul, div_le_iff₀ hdenR]
      exact hhiR
    rw [hval]
    push_cast
    refine log_ge_of_dyadic_hi m hs_nn ?_ (by norm_num [hsR])
    rw [hsR]
    have hqpos : (0 : ℝ) < (num : ℝ) / (den : ℝ) := div_pos hnumPos hdenR
    field_simp; ring

/-- One trapezoid node `(m, num, den)` representing `num / den ∈ [2^m, 2^{m+1}]`. -/
def TrapNode := ℕ × ℕ × ℕ

def li1500Nodes : List TrapNode :=
  (List.range 9).flatMap (fun i =>
    let m := i + 1
    (List.range 8).map fun j => (m, 2 ^ m * (8 + j), 8)) ++
  [(10, 1024, 1), (10, 1088, 1), (10, 1152, 1), (10, 1216, 1),
   (10, 1280, 1), (10, 1344, 1), (10, 1408, 1), (10, 1472, 1), (10, 1500, 1)]

def nodeQ (p : TrapNode) : ℚ := (p.2.1 : ℚ) / (p.2.2 : ℚ)

def nodeLogLbQ (p : TrapNode) : ℚ := dyadicLogLbQ p.1 p.2.1 p.2.2

def checkTrapNode (p : TrapNode) : Bool :=
  (0 < p.2.2) && (p.2.2 < p.2.1) && (2 ^ p.1 * p.2.2 ≤ p.2.1) &&
    (p.2.1 ≤ 2 ^ (p.1 + 1) * p.2.2) && decide (0 < nodeLogLbQ p)

def trapSumQ : List TrapNode → ℚ
  | [] => 0
  | [_] => 0
  | p :: q :: rest =>
    (nodeQ q - nodeQ p) / 2 * (1 / nodeLogLbQ p + 1 / nodeLogLbQ q) + trapSumQ (q :: rest)

def checkTrapChain : List TrapNode → Bool
  | [] => true
  | [p] => checkTrapNode p
  | p :: q :: rest =>
    checkTrapNode p && decide (nodeQ p ≤ nodeQ q) && checkTrapChain (q :: rest)

private lemma checkTrapChain_head_le_last :
    ∀ (q : TrapNode) (rest : List TrapNode),
      checkTrapChain (q :: rest) = true →
      (nodeQ q : ℝ) ≤ (nodeQ ((q :: rest).getLast (List.cons_ne_nil q rest)) : ℝ) := by
  intro q rest
  induction rest generalizing q with
  | nil => intro _; simp
  | cons r rs ih =>
    intro hchk
    simp only [checkTrapChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hqr : (nodeQ q : ℝ) ≤ (nodeQ r : ℝ) := by exact_mod_cast hchk.1.2
    have hrest := ih r hchk.2
    simpa [List.getLast_cons (List.cons_ne_nil r rs)] using hqr.trans hrest

theorem checkTrapChain_sound :
    ∀ (L : List TrapNode) (h : L ≠ []),
      checkTrapChain L = true →
      ∫ t in (nodeQ (L.head h) : ℝ)..(nodeQ (L.getLast h) : ℝ), 1 / log t ≤ (trapSumQ L : ℝ) := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons p tl ih =>
    cases tl with
    | nil =>
      intro _ _
      simp [trapSumQ]
    | cons q rest =>
      intro _ hchk
      simp only [checkTrapChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hp_ok, hpq⟩, htl⟩
      have hq_ok : checkTrapNode q = true := by
        cases rest with
        | nil => simpa [checkTrapChain] using htl
        | cons r rs =>
          simp only [checkTrapChain, Bool.and_eq_true] at htl
          exact htl.1.1
      simp only [checkTrapNode, Bool.and_eq_true, decide_eq_true_eq] at hp_ok hq_ok
      rcases hp_ok with ⟨⟨⟨⟨hp_den, hp_gt1⟩, hp_lo⟩, hp_hi⟩, hp_logpos⟩
      rcases hq_ok with ⟨⟨⟨⟨hq_den, hq_gt1⟩, hq_lo⟩, hq_hi⟩, hq_logpos⟩
      have hp1 : (1 : ℝ) < (nodeQ p : ℝ) := by
        unfold nodeQ; push_cast
        exact (one_lt_div (by exact_mod_cast hp_den)).mpr (by exact_mod_cast hp_gt1)
      have hq1 : (1 : ℝ) < (nodeQ q : ℝ) := by
        unfold nodeQ; push_cast
        exact (one_lt_div (by exact_mod_cast hq_den)).mpr (by exact_mod_cast hq_gt1)
      have hpqR : (nodeQ p : ℝ) ≤ (nodeQ q : ℝ) := by exact_mod_cast hpq
      have hlast_ge : (nodeQ q : ℝ) ≤ (nodeQ ((q :: rest).getLast (List.cons_ne_nil q rest)) : ℝ) :=
        checkTrapChain_head_le_last q rest htl
      have hint1 : IntervalIntegrable (fun t => 1 / log t) volume (nodeQ p : ℝ) (nodeQ q : ℝ) := by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [uIcc_of_le hpqR] at ht
        exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
          (log_pos (by linarith [ht.1])).ne').continuousWithinAt
      have hint2 : IntervalIntegrable (fun t => 1 / log t) volume (nodeQ q : ℝ)
          (nodeQ ((q :: rest).getLast (List.cons_ne_nil q rest)) : ℝ) := by
        refine ContinuousOn.intervalIntegrable fun t ht => ?_
        rw [uIcc_of_le hlast_ge] at ht
        exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
          (log_pos (by linarith [ht.1])).ne').continuousWithinAt
      have hstep : ∫ t in (nodeQ p : ℝ)..(nodeQ q : ℝ), 1 / log t
          ≤ ((nodeQ q : ℝ) - (nodeQ p : ℝ)) / 2 *
              (1 / (nodeLogLbQ p : ℝ) + 1 / (nodeLogLbQ q : ℝ)) := by
        refine trapezoid_inv_log hp1 hpqR (by exact_mod_cast hp_logpos) (by exact_mod_cast hq_logpos) ?_ ?_
        · simpa [nodeQ, nodeLogLbQ] using dyadicLogLbQ_sound p.1 p.2.1 p.2.2 hp_den hp_lo hp_hi
        · simpa [nodeQ, nodeLogLbQ] using dyadicLogLbQ_sound q.1 q.2.1 q.2.2 hq_den hq_lo hq_hi
      have hrest := ih (List.cons_ne_nil q rest) htl
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil q rest), trapSumQ] at hrest ⊢
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      push_cast
      linarith

theorem li1500_chain_ok : checkTrapChain li1500Nodes = true := by
  decide +kernel

theorem li1500_sum_le : trapSumQ li1500Nodes ≤ 246845 / 1000 := by
  decide +kernel

theorem li1500_ne_nil : li1500Nodes ≠ [] := by decide

theorem li1500_head_eq : nodeQ (li1500Nodes.head li1500_ne_nil) = 2 := by decide +kernel

theorem li1500_last_eq : nodeQ (li1500Nodes.getLast li1500_ne_nil) = 1500 := by decide +kernel

theorem Li_1500_le : IEANTN.Li 1500 ≤ 246.845 := by
  have hhead : (nodeQ (li1500Nodes.head li1500_ne_nil) : ℝ) = 2 := by
    exact_mod_cast li1500_head_eq
  have hlast : (nodeQ (li1500Nodes.getLast li1500_ne_nil) : ℝ) = 1500 := by
    exact_mod_cast li1500_last_eq
  have h := checkTrapChain_sound li1500Nodes li1500_ne_nil li1500_chain_ok
  rw [hhead, hlast] at h
  have hsum : (trapSumQ li1500Nodes : ℝ) ≤ 246.845 := by
    have hq : (trapSumQ li1500Nodes : ℝ) ≤ ((246845 / 1000 : ℚ) : ℝ) := by
      exact_mod_cast li1500_sum_le
    norm_num at hq ⊢
    exact hq
  exact h.trans hsum

theorem neg_A_1500_le :
    li 1500 - primeCounting 1500 - (1500 - Chebyshev.theta 1500) / log 1500 ≤ 3.76 := by
  have hli : li 1500 ≤ 1.081 + 246.845 := by
    rw [li_eq_li2_add_Li (by norm_num)]
    linarith [li_2_le, Li_1500_le]
  have hpi : primeCounting 1500 = 239 := by
    rw [primeCounting, Nat.floor_ofNat]
    exact_mod_cast primeCounting_1500
  have hth : Chebyshev.theta 1500 ≤ 1462.195 := by
    have h1 := theta_1500_le
    have h2 := log_two_lt_d9
    linarith
  have hlog : log 1500 ≤ 7.315 := by
    have hs : (0 : ℝ) ≤ 548 / 1500 := by norm_num
    have h1500 : (1500 : ℝ) = (2 : ℝ) ^ (11 : ℕ) / (1 + 548 / 1500) := by norm_num
    rw [h1500, log_div (by positivity) (by norm_num), log_pow]
    have hlow := log_one_add_ge hs
    have hl2 := log_two_lt_d9
    push_cast
    linarith
  have hlog_pos : 0 < log 1500 := log_pos (by norm_num)
  have hfrac : (1500 - 1462.195) / 7.315 ≤ (1500 - Chebyshev.theta 1500) / log 1500 := by
    calc (1500 - 1462.195) / 7.315
        ≤ (1500 - 1462.195) / log 1500 :=
          div_le_div_of_nonneg_left (by norm_num) hlog_pos hlog
      _ ≤ (1500 - Chebyshev.theta 1500) / log 1500 :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  rw [hpi]
  norm_num at hfrac hli ⊢
  linarith

/-! ### The `G₃` antiderivative and 10-piece chord bound on `[1500, x]` -/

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

/-- Chord bound on `[e^p, e^q]` for `f(t) = 1 / (√t log² t)`. -/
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

private lemma exp_ge_taylor5 {r : ℝ} (hr : 0 ≤ r) :
    1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
  have h := Real.sum_le_exp_of_nonneg hr 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_le_taylor5_of_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + r ^ 5 * (6 / 5 / 120) := by
  have hbd := Real.exp_bound (x := r) (n := 5) (by rw [abs_of_nonneg hr0]; exact hr1) (by norm_num)
  have hle := (abs_sub_le_iff.mp hbd).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hle
  simp only [Nat.factorial] at hle
  rw [abs_of_nonneg hr0] at hle
  norm_num at hle
  linarith

private lemma exp_pow_nat (n : ℕ) : exp (n : ℝ) = exp 1 ^ n := by
  rw [← exp_nat_mul, mul_one]

private lemma exp_nat_le (n : ℕ) : exp (n : ℝ) ≤ (2.7182818286 : ℝ) ^ n := by
  rw [exp_pow_nat]; exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n

private lemma exp_nat_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ exp (n : ℝ) := by
  rw [exp_pow_nat]; exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n

theorem exp_7313_le_1500 : exp 7.313 ≤ 1500 := by
  rw [show (7.313 : ℝ) = (7 : ℕ) + 0.313 by norm_num, exp_add]
  have h1 := exp_nat_le 7
  have h2 := exp_le_taylor5_of_unit (r := 0.313) (by norm_num) (by norm_num)
  have h1nn : 0 ≤ exp (7 : ℕ) := (exp_pos _).le
  have h2nn : 0 ≤ (2.7182818286 : ℝ) ^ 7 := by positivity
  calc exp (7 : ℕ) * exp 0.313
      ≤ (2.7182818286 : ℝ) ^ 7 *
          (1 + 0.313 + 0.313 ^ 2 / 2 + 0.313 ^ 3 / 6 + 0.313 ^ 4 / 24 + 0.313 ^ 5 * (6 / 5 / 120)) :=
        mul_le_mul h1 h2 (exp_pos _).le h2nn
    _ ≤ 1500 := by norm_num

theorem base_1500_le : ∫ t in (1500 : ℝ)..exp 16, f t ≤ 31.51 := by
  have hi : ∀ {p q : ℝ}, 0 < p → p ≤ q → IntervalIntegrable f volume (exp p) (exp q) :=
    fun hp hpq ↦ intervalIntegrable_f (one_lt_exp_iff.mpr hp) (exp_le_exp.mpr hpq)
  have h1500_le_e16 : (1500 : ℝ) ≤ exp 16 :=
    (by norm_num : (1500 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16).trans (by simpa using exp_nat_ge 16)
  have hmono : ∫ t in (1500 : ℝ)..exp 16, f t ≤ ∫ t in exp 7.313..exp 16, f t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_f (one_lt_exp_iff.mpr (by norm_num)) exp_7313_le_1500)
      (intervalIntegrable_f (by norm_num) h1500_le_e16)
    have hnn : 0 ≤ ∫ t in exp 7.313..1500, f t :=
      intervalIntegral.integral_nonneg exp_7313_le_1500 fun t _ => f_nonneg t
    linarith
  have s : ∀ {q r : ℝ}, 7.313 ≤ q → q ≤ r → ∫ t in exp 7.313..exp r, f t
      = (∫ t in exp 7.313..exp q, f t) + ∫ t in exp q..exp r, f t := fun h1 h2 ↦
    (intervalIntegral.integral_add_adjacent_intervals (hi (by norm_num) h1)
      (hi (by linarith) h2)).symm
  have hchain : ∫ t in exp 7.313..exp 16, f t ≤ 31.51 := by
    rw [s (q := 15.5) (by norm_num) (by norm_num),
        s (q := 15) (by norm_num) (by norm_num),
        s (q := 14) (by norm_num) (by norm_num),
        s (q := 13) (by norm_num) (by norm_num),
        s (q := 12) (by norm_num) (by norm_num),
        s (q := 11) (by norm_num) (by norm_num),
        s (q := 10) (by norm_num) (by norm_num),
        s (q := 9) (by norm_num) (by norm_num),
        s (q := 8) (by norm_num) (by norm_num)]
    have p1 := piece (p := 7.313) (q := 8) (by norm_num) (by norm_num)
    have p2 := piece (p := 8) (q := 9) (by norm_num) (by norm_num)
    have p3 := piece (p := 9) (q := 10) (by norm_num) (by norm_num)
    have p4 := piece (p := 10) (q := 11) (by norm_num) (by norm_num)
    have p5 := piece (p := 11) (q := 12) (by norm_num) (by norm_num)
    have p6 := piece (p := 12) (q := 13) (by norm_num) (by norm_num)
    have p7 := piece (p := 13) (q := 14) (by norm_num) (by norm_num)
    have p8 := piece (p := 14) (q := 15) (by norm_num) (by norm_num)
    have p9 := piece (p := 15) (q := 15.5) (by norm_num) (by norm_num)
    have p10 := piece (p := 15.5) (q := 16) (by norm_num) (by norm_num)
    -- Bound each exp(q/2) using exp_nat_le/ge and Taylor-5 on the fractional part.
    have e36565_lo : (38.702 : ℝ) ≤ exp (7.313 / 2) := by
      rw [show (7.313 : ℝ) / 2 = (3 : ℕ) + 0.6565 by norm_num, exp_add]
      have h1 := exp_nat_ge 3
      have h2 := exp_ge_taylor5 (r := 0.6565) (by norm_num)
      calc (38.702 : ℝ) ≤ (2.7182818283 : ℝ) ^ 3 *
            (1 + 0.6565 + 0.6565 ^ 2 / 2 + 0.6565 ^ 3 / 6 + 0.6565 ^ 4 / 24) := by norm_num
        _ ≤ exp (3 : ℕ) * exp 0.6565 := mul_le_mul h1 h2 (by positivity) (exp_pos _).le
    have e4_hi := exp_nat_le 4
    have e5_hi := exp_nat_le 5
    have e6_hi := exp_nat_le 6
    have e7_hi := exp_nat_le 7
    have e8_hi := exp_nat_le 8
    have ehalf_hi : exp 0.5 ≤ 1.64875 := by
      have h := exp_le_taylor5_of_unit (r := 0.5) (by norm_num) (by norm_num)
      norm_num at h ⊢; linarith
    have e75_hi : exp (15 / 2 : ℝ) ≤ (2.7182818286 : ℝ) ^ 7 * 1.64875 := by
      rw [show (15 / 2 : ℝ) = (7 : ℕ) + 0.5 by norm_num, exp_add]
      exact mul_le_mul e7_hi ehalf_hi (exp_pos _).le (by positivity)
    have e65_hi : exp (13 / 2 : ℝ) ≤ (2.7182818286 : ℝ) ^ 6 * 1.64875 := by
      rw [show (13 / 2 : ℝ) = (6 : ℕ) + 0.5 by norm_num, exp_add]
      exact mul_le_mul e6_hi ehalf_hi (exp_pos _).le (by positivity)
    have e55_hi : exp (11 / 2 : ℝ) ≤ (2.7182818286 : ℝ) ^ 5 * 1.64875 := by
      rw [show (11 / 2 : ℝ) = (5 : ℕ) + 0.5 by norm_num, exp_add]
      exact mul_le_mul e5_hi ehalf_hi (exp_pos _).le (by positivity)
    have e45_hi : exp (9 / 2 : ℝ) ≤ (2.7182818286 : ℝ) ^ 4 * 1.64875 := by
      rw [show (9 / 2 : ℝ) = (4 : ℕ) + 0.5 by norm_num, exp_add]
      exact mul_le_mul e4_hi ehalf_hi (exp_pos _).le (by positivity)
    have e775_hi : exp (15.5 / 2 : ℝ) ≤ (2.7182818286 : ℝ) ^ 7 * 2.11712 := by
      rw [show (15.5 / 2 : ℝ) = (7 : ℕ) + 0.75 by norm_num, exp_add]
      have h2 := exp_le_taylor5_of_unit (r := 0.75) (by norm_num) (by norm_num)
      norm_num at h2
      exact mul_le_mul e7_hi (by linarith) (exp_pos _).le (by positivity)
    norm_num at p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 e36565_lo e4_hi e5_hi e6_hi e7_hi e8_hi e75_hi e65_hi e55_hi e45_hi e775_hi ⊢
    linarith
  exact hmono.trans hchain

/-- Master upper bound on `[10⁷, 10¹⁹]`: the constant term `1.94 * (31.51 - G₃(e¹⁶)) + (-A(1500))`
is strictly negative and drops out cleanly. -/
theorem li_sub_pi_le_G3
    (h_v4 : Buthe.v4.theorem_2_theta)
    {x : ℝ} (hx1 : (10 : ℝ) ^ (7 : ℕ) ≤ x) (hx2 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    (li x - primeCounting x) / (√x / log x) ≤
      (x - Chebyshev.theta x) / √x
        + 3.88 / log x + 15.52 / log x ^ 2 + 186.24 / log x ^ 3 := by
  have he16_le : exp 16 ≤ (10 : ℝ) ^ (7 : ℕ) := by
    have h := exp_nat_le 16
    have hnum : (2.7182818286 : ℝ) ^ 16 ≤ (10 : ℝ) ^ (7 : ℕ) := by norm_num
    exact (by simpa using h : exp 16 ≤ (2.7182818286 : ℝ) ^ 16).trans hnum
  have h1500_le_e16 : (1500 : ℝ) ≤ exp 16 :=
    (by norm_num : (1500 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16).trans (by simpa using exp_nat_ge 16)
  have h1500_le_x : (1500 : ℝ) ≤ x := h1500_le_e16.trans (he16_le.trans hx1)
  have hst := li_sub_pi_eq (a := 1500) (by norm_num) h1500_le_x
  -- Bound the Stieltjes integral using Buthe.v4 (`t - θ(t) ≤ 1.94 √t`) on `[1500, x]`.
  have hint_le : ∫ t in (1500 : ℝ)..x, (t - Chebyshev.theta t) / (t * log t ^ 2)
      ≤ 1.94 * ∫ t in (1500 : ℝ)..x, f t := by
    rw [← intervalIntegral.integral_const_mul]
    have hleft : IntervalIntegrable (fun t => (t - Chebyshev.theta t) / (t * log t ^ 2))
        volume 1500 x := by
      have h := (intervalIntegrable_sub_div (by norm_num : (1 : ℝ) < 1500) h1500_le_x).neg
      refine h.congr fun t _ => ?_
      simp only [Pi.neg_apply]
      ring
    have hright : IntervalIntegrable (fun t => 1.94 * f t) volume 1500 x :=
      (intervalIntegrable_f (by norm_num) h1500_le_x).const_mul 1.94
    refine intervalIntegral.integral_mono_on h1500_le_x hleft hright fun t ht => ?_
    have ht1427 : (1427 : ℝ) < t := by linarith [ht.1]
    have ht19 : t ≤ (10 : ℝ) ^ (19 : ℕ) := ht.2.trans hx2
    have hth := h_v4 t ht1427 ht19
    have ht0 : 0 < t := by linarith
    have hs : 0 < √t := sqrt_pos.mpr ht0
    have hl : 0 < log t := log_pos (by linarith)
    have hsq : √t * √t = t := mul_self_sqrt ht0.le
    unfold f
    calc (t - Chebyshev.theta t) / (t * log t ^ 2)
        ≤ (1.94 * √t) / (t * log t ^ 2) := div_le_div_of_nonneg_right hth (by positivity)
      _ = 1.94 * (1 / (√t * log t ^ 2)) := by
          rw [div_eq_iff (by positivity)]
          calc 1.94 * √t = 1.94 * (1 / (√t * log t ^ 2)) * ((√t * √t) * log t ^ 2) := by
                field_simp
            _ = 1.94 * (1 / (√t * log t ^ 2)) * (t * log t ^ 2) := by rw [hsq]
  -- Split `∫_{1500}^x f` at `e¹⁶` and apply `base_1500_le` + `tail_G3`.
  have hf_le : ∫ t in (1500 : ℝ)..x, f t ≤ 31.51 + G3 x - G3 (exp 16) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_f (by norm_num) h1500_le_e16)
      (intervalIntegrable_f (one_lt_exp_iff.mpr (by norm_num)) (he16_le.trans hx1))
    have h1 := base_1500_le
    have h2 := tail_G3 (a := exp 16) le_rfl (he16_le.trans hx1)
    linarith
  -- Show `1.94 * (31.51 - G3 (exp 16)) + 3.75 ≤ 0`!
  have hG16 : (33.477 : ℝ) ≤ G3 (exp 16) := by
    have hval : G3 (exp 16) = exp 8 * (23 / 2048) := by
      unfold G3
      rw [log_exp, ← exp_half, show (16 : ℝ) / 2 = 8 by norm_num]
      ring
    rw [hval]
    have h8 := exp_nat_ge 8
    norm_num at h8 ⊢
    linarith
  have hconst_nonpos :
      (li 1500 - primeCounting 1500 - (1500 - Chebyshev.theta 1500) / log 1500)
        + 1.94 * (31.51 - G3 (exp 16)) ≤ 0 := by
    linarith [neg_A_1500_le, hG16]
  have hcomb : li x - primeCounting x ≤ (x - Chebyshev.theta x) / log x + 1.94 * G3 x := by
    linarith [hst, hint_le, hf_le, hconst_nonpos]
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx1
  have hspos : 0 < √x := sqrt_pos.mpr hxpos
  have hlpos : 0 < log x := log_pos (lt_of_lt_of_le (by norm_num) hx1)
  have hqpos : 0 < √x / log x := div_pos hspos hlpos
  rw [div_le_iff₀ hqpos]
  refine hcomb.trans_eq ?_
  unfold G3
  field_simp
  ring

end ButheTheorem2PiSol
