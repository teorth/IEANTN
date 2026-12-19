/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Deriv
import LogBounds

/-!
# Logarithmic integral `li`: quadrature and certified bounds for `li 2`

Establishes:
* `li x = li 2 + Li x` and `li b - li a = ∫ t in a..b, 1 / log t` for `2 ≤ a ≤ b`;
* Midpoint lower bound and trapezoid upper bound for `∫ t in a..b, 1 / log t` via convexity of
  `1 / log t` on `(1, ∞)`;
* Antitonicity of `g t = 1 / log t - 1 / (t - 1)` on `(0, 1)` and `(1, ∞)` with `1/2` separating
  the two branches;
* Kernel-checked bounds `1.042 ≤ li 2 ≤ 1.051` via a 64-subinterval monotone Riemann sum on
  `(0, 1]` and `(1, 2]` with cancellation-free `logRat`.
-/

open Real MeasureTheory Set Filter Topology

namespace ButheNumericsRiemannPi.v1.Dev

/-- `1 / log t` with its pole at `t = 1` subtracted off. -/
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
      · refine (ContinuousOn.integrableOn_compact isCompact_Icc ?_)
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

theorem li_two_eq : IEANTN.li 2 = ∫ t in Ioc 0 2, g t := by
  have h := li_eq (le_refl (2 : ℝ))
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

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / log t) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  exact (continuousAt_const.div (continuousAt_log (by linarith)) (log_pos ht1).ne').continuousWithinAt

theorem li_sub_li {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IEANTN.li b - IEANTN.li a = ∫ t in a..b, 1 / log t := by
  rw [li_eq_li_two_add_Li (ha.trans hab), li_eq_li_two_add_Li ha]
  unfold IEANTN.Li
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log one_lt_two ha)
    (intervalIntegrable_inv_log (by linarith) hab)
  linarith

theorem li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IEANTN.li a ≤ IEANTN.li b := by
  have h := li_sub_li ha hab
  have hnn : 0 ≤ ∫ t in a..b, 1 / log t :=
    intervalIntegral.integral_nonneg hab fun t ht ↦
      div_nonneg zero_le_one (log_pos (by linarith [ht.1])).le
  linarith

/-- Tangent line below `1 / log t` (convexity). -/
theorem tangent_le_inv_log {m t : ℝ} (hm : 1 < m) (ht : 1 < t) :
    1 / log m - (t - m) / (m * log m ^ 2) ≤ 1 / log t := by
  have hL := log_pos hm
  have hu := log_pos ht
  have hm0 : 0 < m := by linarith
  have h := log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < t) hm0)
  rw [log_div (by linarith) hm0.ne'] at h
  have h' : log t - log m ≤ (t - m) / m := by rw [sub_div, div_self hm0.ne']; exact h
  calc 1 / log m - (t - m) / (m * log m ^ 2)
      = 1 / log m - (t - m) / m / log m ^ 2 := by rw [div_div]
    _ ≤ 1 / log m - (log t - log m) / log m ^ 2 := by gcongr
    _ ≤ 1 / log t := by
      rw [← sub_nonneg]
      have : 1 / log t - (1 / log m - (log t - log m) / log m ^ 2) =
          (log m - log t) ^ 2 / (log t * log m ^ 2) := by
        field_simp
        ring
      rw [this]
      positivity

/-- Midpoint lower bound for `∫ t in a..b, 1 / log t`. -/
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
            integral_id]
          simp only [m]
          ring
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ ↦ (t - m) / (m * log m ^ 2)).intervalIntegrable _ _),
          h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one_div]
    _ ≤ ∫ t in a..b, 1 / log t := by
        refine intervalIntegral.integral_mono_on hab (hlin.intervalIntegrable _ _)
          (intervalIntegrable_inv_log ha hab) fun t ht ↦ tangent_le_inv_log hm (by linarith [ht.1])

/-- `1 / log t` is convex on `(1, ∞)`. -/
theorem convexOn_inv_log : ConvexOn ℝ (Ioi (1 : ℝ)) (fun t : ℝ ↦ 1 / log t) := by
  have hd1 : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivAt (fun s : ℝ ↦ 1 / log s) (-1 / (t * log t ^ 2)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith [mem_Ioi.mp ht]
    have hlog : 0 < log t := log_pos ht
    have h := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht0.ne') hlog.ne'
    refine h.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (deriv fun s : ℝ ↦ 1 / log s) (interior (Ioi (1 : ℝ))) := by
    rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(hd1 x hx).deriv, (hd1 y hy).deriv]
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hy0 : 0 < y := by linarith [mem_Ioi.mp hy]
    have hlx : 0 < log x := log_pos hx
    have hly : 0 < log y := log_pos hy
    have hlog_le : log x ≤ log y := log_le_log hx0 hxy
    have hprod : x * log x ^ 2 ≤ y * log y ^ 2 := by
      gcongr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by positivity) hprod
  exact hmono.convexOn_of_deriv (convex_Ioi 1)
    (fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)

/-- Trapezoid upper bound for `∫ t in a..b, 1 / log t`. -/
theorem integral_le_trapezoid {a b ca cb : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hca0 : 0 < ca) (hca : ca ≤ log a) (hcb0 : 0 < cb) (hcb : cb ≤ log b) :
    ∫ t in a..b, 1 / log t ≤ (b - a) / 2 * (1 / ca + 1 / cb) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let chord : ℝ → ℝ := fun t ↦
    ((b - t) / (b - a)) * (1 / log a) + ((t - a) / (b - a)) * (1 / log b)
  have hchord_cont : Continuous chord := by dsimp [chord]; fun_prop
  have hle : ∀ t ∈ Icc a b, 1 / log t ≤ chord t := by
    intro t ht
    have h1 : 0 ≤ (b - t) / (b - a) := div_nonneg (by linarith [ht.2]) hba.le
    have h2 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) hba.le
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp; ring
    have hcomb : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by field_simp; ring
    have hconv := convexOn_inv_log.2 (mem_Ioi.mpr ha) (mem_Ioi.mpr (lt_trans ha hlt)) h1 h2 hsum
    simpa only [smul_eq_mul, hcomb, chord] using hconv
  have hint_chord : ∫ t in a..b, chord t = (b - a) / 2 * (1 / log a + 1 / log b) := by
    have hA : ∫ t in a..b, ((b - t) / (b - a)) * (1 / log a) =
        (b - a) / 2 * (1 / log a) := by
      have hsub : ∫ t in a..b, (b - t) = (b - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id, smul_eq_mul]
        ring
      calc ∫ t in a..b, ((b - t) / (b - a)) * (1 / log a)
          = (∫ t in a..b, (b - t)) * (1 / (b - a) * (1 / log a)) := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
        _ = (b - a) ^ 2 / 2 * (1 / (b - a) * (1 / log a)) := by rw [hsub]
        _ = (b - a) / 2 * (1 / log a) := by field_simp
    have hB : ∫ t in a..b, ((t - a) / (b - a)) * (1 / log b) =
        (b - a) / 2 * (1 / log b) := by
      have hsub : ∫ t in a..b, (t - a) = (b - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable _ _)
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
        ring
      calc ∫ t in a..b, ((t - a) / (b - a)) * (1 / log b)
          = (∫ t in a..b, (t - a)) * (1 / (b - a) * (1 / log b)) := by
            rw [← intervalIntegral.integral_mul_const]
            refine intervalIntegral.integral_congr fun t _ ↦ by ring
        _ = (b - a) ^ 2 / 2 * (1 / (b - a) * (1 / log b)) := by rw [hsub]
        _ = (b - a) / 2 * (1 / log b) := by field_simp
    dsimp [chord]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ (b - t) / (b - a) * (1 / log a)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ (t - a) / (b - a) * (1 / log b)).intervalIntegrable _ _),
      hA, hB]
    ring
  calc ∫ t in a..b, 1 / log t
      ≤ ∫ t in a..b, chord t :=
        intervalIntegral.integral_mono_on hab (intervalIntegrable_inv_log ha hab)
          (hchord_cont.intervalIntegrable _ _) hle
    _ = (b - a) / 2 * (1 / log a + 1 / log b) := hint_chord
    _ ≤ (b - a) / 2 * (1 / ca + 1 / cb) := by
        gcongr

/-! ### Antitonicity and half-bound for `g`, giving certified bounds on `li 2` -/

theorem two_mul_le_exp_sub_exp_neg {w : ℝ} (hw : 0 ≤ w) :
    2 * w ≤ exp w - exp (-w) := by
  let f : ℝ → ℝ := fun u ↦ exp u - exp (-u) - 2 * u
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ u : ℝ, HasDerivAt f (exp u + exp (-u) - 2) u := by
    intro u
    have h1 := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by ring)
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt)
    intro u
    rw [(hderiv u).deriv]
    have hsq : 0 ≤ (exp (u / 2) - exp (-(u / 2))) ^ 2 := sq_nonneg _
    have he1 : exp (u / 2) ^ 2 = exp u := by rw [sq, ← Real.exp_add]; ring_nf
    have he2 : exp (-(u / 2)) ^ 2 = exp (-u) := by rw [sq, ← Real.exp_add]; ring_nf
    have he3 : exp (u / 2) * exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have := hmono hw
  simp only [f, hf0] at this
  linarith

theorem exp_sub_exp_neg_le_mul_add {w : ℝ} (hw : 0 ≤ w) :
    exp w - exp (-w) ≤ w * (exp w + exp (-w)) := by
  let f : ℝ → ℝ := fun u ↦ u * (exp u + exp (-u)) - (exp u - exp (-u))
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ u : ℝ, HasDerivAt f (u * (exp u - exp (-u))) u := by
    intro u
    have h1 := Real.hasDerivAt_exp u
    have h2 : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
    have hadd : HasDerivAt (fun s : ℝ ↦ exp s + exp (-s)) (exp u - exp (-u)) u :=
      (h1.add h2).congr_deriv (by ring)
    have hsub : HasDerivAt (fun s : ℝ ↦ exp s - exp (-s)) (exp u + exp (-u)) u :=
      (h1.sub h2).congr_deriv (by ring)
    exact (((hasDerivAt_id u).mul hadd).sub hsub).congr_deriv (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt
    · exact fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u).deriv]
      rw [interior_Ici] at hu
      have hu0 : 0 ≤ u := le_of_lt hu
      have hge := two_mul_le_exp_sub_exp_neg hu0
      nlinarith
  have := hmono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hw) hw
  simp only [f, hf0] at this
  linarith

theorem t_mul_log_sq_le_sq_sub_one {t : ℝ} (ht : 0 < t) :
    t * log t ^ 2 ≤ (t - 1) ^ 2 := by
  set w : ℝ := |log t| / 2
  have hw0 : 0 ≤ w := by positivity
  have h2w := two_mul_le_exp_sub_exp_neg hw0
  have hsq : (2 * w) ^ 2 ≤ (exp w - exp (-w)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2w 2
  have h4w : (2 * w) ^ 2 = log t ^ 2 := by
    simp only [w]
    have : 2 * (|log t| / 2) = |log t| := by ring
    rw [this, sq_abs]
  have hexp_sq : t * (exp w - exp (-w)) ^ 2 = (t - 1) ^ 2 := by
    rcases le_or_gt 1 t with h1 | h1
    · have hl0 : 0 ≤ log t := log_nonneg h1
      have hw : w = log t / 2 := by simp [w, abs_of_nonneg hl0]
      rw [hw]
      have he1 : exp (log t / 2) ^ 2 = t := by
        rw [sq, ← Real.exp_add, show log t / 2 + log t / 2 = log t by ring, Real.exp_log ht]
      have he2 : exp (-(log t / 2)) ^ 2 = t⁻¹ := by
        rw [sq, ← Real.exp_add, show -(log t / 2) + -(log t / 2) = -log t by ring,
            Real.exp_neg, Real.exp_log ht]
      have he3 : exp (log t / 2) * exp (-(log t / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc t * (exp (log t / 2) - exp (-(log t / 2))) ^ 2
          = t * (exp (log t / 2) ^ 2 - 2 * (exp (log t / 2) * exp (-(log t / 2))) +
              exp (-(log t / 2)) ^ 2) := by ring
        _ = t * (t - 2 * 1 + t⁻¹) := by rw [he1, he2, he3]
        _ = (t - 1) ^ 2 := by field_simp [ht.ne']; ring
    · have hl0 : log t < 0 := log_neg ht h1
      have hw : w = -(log t) / 2 := by simp [w, abs_of_neg hl0]
      rw [hw]
      have he1 : exp (-(log t) / 2) ^ 2 = t⁻¹ := by
        rw [sq, ← Real.exp_add, show -(log t) / 2 + -(log t) / 2 = -log t by ring,
            Real.exp_neg, Real.exp_log ht]
      have he2 : exp (-(-(log t) / 2)) ^ 2 = t := by
        rw [sq, ← Real.exp_add, show -(-(log t) / 2) + -(-(log t) / 2) = log t by ring,
            Real.exp_log ht]
      have he3 : exp (-(log t) / 2) * exp (-(-(log t) / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc t * (exp (-(log t) / 2) - exp (-(-(log t) / 2))) ^ 2
          = t * (exp (-(log t) / 2) ^ 2 - 2 * (exp (-(log t) / 2) * exp (-(-(log t) / 2))) +
              exp (-(-(log t) / 2)) ^ 2) := by ring
        _ = t * (t⁻¹ - 2 * 1 + t) := by rw [he1, he2, he3]
        _ = (t - 1) ^ 2 := by field_simp [ht.ne']; ring
  rw [← hexp_sq, ← h4w]
  exact mul_le_mul_of_nonneg_left hsq ht.le

theorem g_hasDerivAt {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    HasDerivAt g (1 / (t - 1) ^ 2 - 1 / (t * log t ^ 2)) t := by
  have hlog : log t ≠ 0 := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact (log_neg ht h).ne
    · exact (log_pos h).ne'
  have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / log s) (-1 / (t * log t ^ 2)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div (Real.hasDerivAt_log ht.ne') hlog
    refine h.congr_deriv ?_
    field_simp
    ring
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 / (s - 1)) (-1 / (t - 1) ^ 2) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).sub_const 1) ht1
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  exact (hd1.sub hd2).congr_deriv (by ring)

theorem g_antitone_Ioo : AntitoneOn g (Ioo (0 : ℝ) 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · exact fun t ht ↦ (g_hasDerivAt ht.1 ht.2.ne).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    exact (g_hasDerivAt ht.1 ht.2.ne).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioo] at ht
    rw [(g_hasDerivAt ht.1 ht.2.ne).deriv]
    have hsq := t_mul_log_sq_le_sq_sub_one ht.1
    have hpos : 0 < t * log t ^ 2 :=
      mul_pos ht.1 (sq_pos_of_ne_zero (log_neg ht.1 ht.2).ne)
    have hle := one_div_le_one_div_of_le hpos hsq
    linarith

theorem g_antitone_Ioi : AntitoneOn g (Ioi (1 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 1)
  · exact fun t ht ↦ (g_hasDerivAt (by linarith [mem_Ioi.mp ht]) (ne_of_gt ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (g_hasDerivAt (by linarith [mem_Ioi.mp ht]) (ne_of_gt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [(g_hasDerivAt ht0 (ne_of_gt ht)).deriv]
    have hsq := t_mul_log_sq_le_sq_sub_one ht0
    have hpos : 0 < t * log t ^ 2 := by
      have : 0 < log t := log_pos ht
      positivity
    have hle := one_div_le_one_div_of_le hpos hsq
    linarith

theorem half_le_g_of_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : (1 : ℝ) / 2 ≤ g t := by
  have hlog : log t < 0 := log_neg ht0 ht1
  have hP : 0 < log t * (t - 1) := mul_pos_of_neg_of_neg hlog (by linarith)
  have hg : g t = (t - 1 - log t) / (log t * (t - 1)) := by
    simp only [g]; field_simp [hlog.ne, (by linarith : t - 1 ≠ 0)]
  rw [hg, div_le_div_iff₀ (by norm_num) hP]
  -- need log t * (t - 1) <= 2 * (t - 1 - log t), i.e. (t + 1) * log t <= 2 * (t - 1)
  set w : ℝ := -(log t) / 2
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hineq := exp_sub_exp_neg_le_mul_add hw0
  have he1 : exp w * exp w = t⁻¹ := by
    rw [← Real.exp_add, show w + w = -log t by dsimp [w]; ring, Real.exp_neg, Real.exp_log ht0]
  have he2 : exp (-w) * exp (-w) = t := by
    rw [← Real.exp_add, show -w + -w = log t by dsimp [w]; ring, Real.exp_log ht0]
  have he3 : exp w * exp (-w) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos (-w)).le
  have hL : exp (-w) * (exp w - exp (-w)) = 1 - t := by
    calc exp (-w) * (exp w - exp (-w)) = exp w * exp (-w) - exp (-w) * exp (-w) := by ring
      _ = 1 - t := by rw [he3, he2]
  have hR : exp (-w) * (w * (exp w + exp (-w))) = w * (1 + t) := by
    calc exp (-w) * (w * (exp w + exp (-w))) = w * (exp w * exp (-w) + exp (-w) * exp (-w)) := by ring
      _ = w * (1 + t) := by rw [he3, he2]
  rw [hL, hR] at hmul
  have hw2 : 2 * w = -log t := by dsimp [w]; ring
  nlinarith

theorem g_le_half_of_gt_one {t : ℝ} (ht1 : 1 < t) : g t ≤ (1 : ℝ) / 2 := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < log t := log_pos ht1
  have hP : 0 < log t * (t - 1) := mul_pos hlog (by linarith)
  have hg : g t = (t - 1 - log t) / (log t * (t - 1)) := by
    simp only [g]; field_simp [hlog.ne', (by linarith : t - 1 ≠ 0)]
  rw [hg, div_le_div_iff₀ hP (by norm_num)]
  set w : ℝ := log t / 2
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hineq := exp_sub_exp_neg_le_mul_add hw0
  have he1 : exp w * exp w = t := by
    rw [← Real.exp_add, show w + w = log t by dsimp [w]; ring, Real.exp_log ht0]
  have he3 : exp w * exp (-w) = 1 := by rw [← Real.exp_add]; simp
  have hmul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos w).le
  have hL : exp w * (exp w - exp (-w)) = t - 1 := by
    calc exp w * (exp w - exp (-w)) = exp w * exp w - exp w * exp (-w) := by ring
      _ = t - 1 := by rw [he1, he3]
  have hR : exp w * (w * (exp w + exp (-w))) = w * (t + 1) := by
    calc exp w * (w * (exp w + exp (-w))) = w * (exp w * exp w + exp w * exp (-w)) := by ring
      _ = w * (t + 1) := by rw [he1, he3]
  rw [hL, hR] at hmul
  have hw2 : 2 * w = log t := by dsimp [w]; ring
  nlinarith

/-- Number of Riemann subintervals on `(0, 1]` and on `(1, 2]` for bounding `li 2`. -/
def LI2_M : ℕ := 64

/-- Scaled lower sum for `∫ t in Ioc 0 1, g t`. -/
def li2Lo01 : ℕ :=
  (Finset.range LI2_M).sum fun k ↦
    let glo :=
      if k + 1 = LI2_M then SCALE / 2
      else
        let dlo := (logRat LI2_M (k + 1)).1
        (LI2_M * SCALE) / (LI2_M - (k + 1)) - ceilDiv (SCALE * SCALE) dlo
    glo / LI2_M

/-- Scaled upper sum for `∫ t in Ioc 0 1, g t`. -/
def li2Hi01 : ℕ :=
  (Finset.range LI2_M).sum fun k ↦
    let ghi :=
      if k = 0 then SCALE
      else
        let dhi := (logRat LI2_M k).2
        ceilDiv (LI2_M * SCALE) (LI2_M - k) - (SCALE * SCALE) / dhi
    ceilDiv ghi LI2_M

/-- Scaled lower sum for `∫ t in Ioc 1 2, g t`. -/
def li2Lo12 : ℕ :=
  (Finset.range LI2_M).sum fun k ↦
    let dhi := (logRat (LI2_M + k + 1) LI2_M).2
    let glo := (SCALE * SCALE) / dhi - ceilDiv (LI2_M * SCALE) (k + 1)
    glo / LI2_M

/-- Scaled upper sum for `∫ t in Ioc 1 2, g t`. -/
def li2Hi12 : ℕ :=
  (Finset.range LI2_M).sum fun k ↦
    let ghi :=
      if k = 0 then SCALE / 2
      else
        let dlo := (logRat (LI2_M + k) LI2_M).1
        ceilDiv (SCALE * SCALE) dlo - (LI2_M * SCALE) / k
    ceilDiv ghi LI2_M

/-- Kernel check that every denominator in `li2Lo01/Hi01/Lo12/Hi12` is strictly positive and
subtractions do not underflow, and that the total enclosure lies in `[1.042, 1.051]`. -/
def checkLi2 : Bool :=
  let ok01 := (List.range LI2_M).all fun k ↦
    (if k + 1 = LI2_M then true
     else
       let dlo := (logRat LI2_M (k + 1)).1
       0 < dlo && ceilDiv (SCALE * SCALE) dlo ≤ (LI2_M * SCALE) / (LI2_M - (k + 1))) &&
    (if k = 0 then true
     else
       let dhi := (logRat LI2_M k).2
       0 < dhi && (SCALE * SCALE) / dhi ≤ ceilDiv (LI2_M * SCALE) (LI2_M - k))
  let ok12 := (List.range LI2_M).all fun k ↦
    let dhi := (logRat (LI2_M + k + 1) LI2_M).2
    (0 < dhi && ceilDiv (LI2_M * SCALE) (k + 1) ≤ (SCALE * SCALE) / dhi) &&
    (if k = 0 then true
     else
       let dlo := (logRat (LI2_M + k) LI2_M).1
       0 < dlo && (LI2_M * SCALE) / k ≤ ceilDiv (SCALE * SCALE) dlo)
  ok01 && ok12 && (1042000000 ≤ li2Lo01 + li2Lo12) && (li2Hi01 + li2Hi12 ≤ 1051000000)

theorem checkLi2_eq_true : checkLi2 = true := by rfl

private theorem integral_Ioc_partition (a b : ℝ) (hab : a ≤ b) (M : ℕ) (hM : 0 < M)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc a b)) :
    ∫ t in Ioc a b, f t =
      ∑ k ∈ Finset.range M,
        ∫ t in Ioc (a + (k : ℝ) * (b - a) / M) (a + ((k + 1 : ℕ) : ℝ) * (b - a) / M), f t := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * (b - a) / M
  have hpt_mono : ∀ j k, j ≤ k → pt j ≤ pt k := by
    intro j k hjk
    dsimp [pt]
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    gcongr
  have hpt0 : pt 0 = a := by simp [pt]
  have hptM : pt M = b := by dsimp [pt]; field_simp [hM'.ne']; ring
  have hind : ∀ m ≤ M, ∫ t in Ioc a (pt m), f t =
      ∑ k ∈ Finset.range m, ∫ t in Ioc (pt k) (pt (k + 1)), f t := by
    intro m
    induction m with
    | zero => intro _; simp [hpt0]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h1 : a ≤ pt k := hpt0 ▸ hpt_mono 0 k (Nat.zero_le k)
      have h2 : pt k ≤ pt (k + 1) := hpt_mono k (k + 1) (Nat.le_succ k)
      have h3 : pt (k + 1) ≤ b := hptM ▸ hpt_mono (k + 1) M hk
      rw [← Ioc_union_Ioc_eq_Ioc h1 h2,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hf.mono_set (Ioc_subset_Ioc_right (h2.trans h3)))
          (hf.mono_set (Ioc_subset_Ioc h1 h3))]
  simpa [hptM, pt] using hind M le_rfl

private theorem integral_Ioc_bounds_of_const {a b c d : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc a b))
    (hlo : ∀ t ∈ Ioo a b, c ≤ f t) (hhi : ∀ t ∈ Ioo a b, f t ≤ d) :
    c * (b - a) ≤ ∫ t in Ioc a b, f t ∧ ∫ t in Ioc a b, f t ≤ d * (b - a) := by
  have hIoo_ae : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ b := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t htb ht
    exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  constructor
  · calc c * (b - a) = ∫ _ in Ioc a b, c := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
      _ ≤ ∫ t in Ioc a b, f t :=
          setIntegral_mono_ae_restrict (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            hf (hIoo_ae.mono fun t ht ↦ hlo t ht)
  · calc ∫ t in Ioc a b, f t ≤ ∫ _ in Ioc a b, d :=
          setIntegral_mono_ae_restrict hf
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            (hIoo_ae.mono fun t ht ↦ hhi t ht)
      _ = d * (b - a) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

theorem li_two_bounds :
    (1042000000 : ℝ) / SCALE ≤ IEANTN.li 2 ∧
    IEANTN.li 2 ≤ (1051000000 : ℝ) / SCALE := by
  have hchk := checkLi2_eq_true
  simp only [checkLi2, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hok01, hok12⟩, hlo_tot⟩, hhi_tot⟩
  have hS := SCALE_pos
  have hM : 0 < LI2_M := by norm_num [LI2_M]
  have hM' : (0 : ℝ) < LI2_M := by exact_mod_cast hM
  -- Split li 2 = ∫_{(0,1]} g + ∫_{(1,2]} g
  have hsplit : IEANTN.li 2 = (∫ t in Ioc 0 1, g t) + ∫ t in Ioc 1 2, g t := by
    rw [li_two_eq, ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_right (by norm_num)))
        ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_left (by norm_num)))]
  -- Bound ∫_{(0,1]} g using li2Lo01 and li2Hi01
  have h01 : (li2Lo01 : ℝ) / SCALE ≤ ∫ t in Ioc 0 1, g t ∧
      ∫ t in Ioc 0 1, g t ≤ (li2Hi01 : ℝ) / SCALE := by
    have hpart := integral_Ioc_partition 0 1 (by norm_num) LI2_M hM
      ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_right (by norm_num)))
    rw [hpart]
    simp only [li2Lo01, li2Hi01, Nat.cast_sum, Finset.sum_div]
    constructor
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkM : k < LI2_M := Finset.mem_range.mp hk
      have ha : (0 : ℝ) + (k : ℝ) * (1 - 0) / LI2_M = (k : ℝ) / LI2_M := by ring
      have hb : (0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 - 0) / LI2_M = ((k + 1 : ℕ) : ℝ) / LI2_M := by ring
      rw [ha, hb]
      have hab : (k : ℝ) / LI2_M ≤ ((k + 1 : ℕ) : ℝ) / LI2_M := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hlen : ((k + 1 : ℕ) : ℝ) / LI2_M - (k : ℝ) / LI2_M = 1 / (LI2_M : ℝ) := by
        push_cast; field_simp; ring
      have hint_sub : IntegrableOn g (Ioc ((k : ℝ) / LI2_M) (((k + 1 : ℕ) : ℝ) / LI2_M)) :=
        (integrableOn_g 2).mono_set (Ioc_subset_Ioc (by positivity) (by
          rw [div_le_iff₀ hM']; have : k + 1 ≤ LI2_M := hkM; exact_mod_cast (by omega : k + 1 ≤ 2 * LI2_M)))
      by_cases hlast : k + 1 = LI2_M
      · conv_lhs => simp only [hlast, ↓reduceIte]
        have hbd := (integral_Ioc_bounds_of_const hab hint_sub
          (fun t ht ↦ half_le_g_of_lt_one (lt_of_le_of_lt (by positivity) ht.1) (by
            have h1 : (((k + 1 : ℕ) : ℝ) / LI2_M) = 1 := by
              rw [hlast]; exact div_self hM'.ne'
            linarith [ht.2]))
          (fun t ht ↦ (g_mem_Icc (lt_of_le_of_lt (by positivity) ht.1)).2)).1
        rw [hlen] at hbd
        have h1 : (((SCALE / 2) / LI2_M : ℕ) : ℝ) / SCALE ≤ (1 / 2 : ℝ) * (1 / LI2_M) := by
          norm_num [SCALE, LI2_M]
        exact h1.trans hbd
      · conv_lhs => simp only [hlast, ↓reduceIte]
        have hok := (hok01 k hkM).1
        simp only [hlast, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hdlo_pos, hsub_le⟩ := hok
        have hlt1 : k + 1 < LI2_M := by omega
        have hr := logRat_spec (a := LI2_M) (b := k + 1) (by omega) (by omega) (by have : LI2_M = 64 := rfl; omega)
        set dlo := (logRat LI2_M (k + 1)).1
        have hlog_pos : 0 < log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
          log_pos (by rw [one_lt_div (by positivity)]; exact_mod_cast hlt1)
        have hdlo_r : (0 : ℝ) < dlo := by exact_mod_cast hdlo_pos
        have hlog_ge : (dlo : ℝ) / SCALE ≤ log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) := hr.1
        have hg_at_r :
            (((LI2_M * SCALE / (LI2_M - (k + 1)) - ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) / SCALE) ≤
              g (((k + 1 : ℕ) : ℝ) / LI2_M) := by
          have hsub_cast : (((LI2_M * SCALE / (LI2_M - (k + 1)) - ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ)) =
              ((LI2_M * SCALE / (LI2_M - (k + 1)) : ℕ) : ℝ) - ((ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) :=
            Nat.cast_sub hsub_le
          rw [hsub_cast, sub_div]
          have ht1 : ((k + 1 : ℕ) : ℝ) / LI2_M < 1 := by
            rw [div_lt_one hM']; exact_mod_cast hlt1
          have ht0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / LI2_M := by positivity
          have hg_rw : g (((k + 1 : ℕ) : ℝ) / LI2_M) =
              (LI2_M : ℝ) / ((LI2_M - (k + 1) : ℕ) : ℝ) -
                1 / log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
            simp only [g]
            have hinv : log (((k + 1 : ℕ) : ℝ) / LI2_M) = -log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
              rw [← log_inv, inv_div]
            have hsubM : ((LI2_M - (k + 1) : ℕ) : ℝ) = (LI2_M : ℝ) - ((k + 1 : ℕ) : ℝ) :=
              Nat.cast_sub (by omega)
            have hden : ((k + 1 : ℕ) : ℝ) / LI2_M - 1 = -((LI2_M : ℝ) - ((k + 1 : ℕ) : ℝ)) / LI2_M := by
              field_simp [hM'.ne']; ring
            have hne1 : (LI2_M : ℝ) - ((k + 1 : ℕ) : ℝ) ≠ 0 := by
              have : ((k + 1 : ℕ) : ℝ) < LI2_M := by exact_mod_cast hlt1
              linarith
            rw [hinv, hsubM, hden]
            field_simp [hM'.ne', hne1, hlog_pos.ne']
            ring
          rw [hg_rw]
          have h1 : ((LI2_M * SCALE / (LI2_M - (k + 1)) : ℕ) : ℝ) / SCALE ≤
              (LI2_M : ℝ) / ((LI2_M - (k + 1) : ℕ) : ℝ) := by
            have := floorDiv_le_real (LI2_M * SCALE) (LI2_M - (k + 1)) (by omega)
            push_cast at this
            rw [div_le_iff₀ hS]
            calc ((LI2_M * SCALE / (LI2_M - (k + 1)) : ℕ) : ℝ)
                ≤ (LI2_M : ℝ) * SCALE / ((LI2_M - (k + 1) : ℕ) : ℝ) := this
              _ = (LI2_M : ℝ) / ((LI2_M - (k + 1) : ℕ) : ℝ) * SCALE := by ring
          have h2 : 1 / log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
              ((ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) / SCALE := by
            have hinv_le : 1 / log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (SCALE : ℝ) / dlo := by
              calc 1 / log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ))
                  ≤ 1 / ((dlo : ℝ) / SCALE) := one_div_le_one_div_of_le (by positivity) hlog_ge
                _ = (SCALE : ℝ) / dlo := by field_simp
            have hc := real_le_ceilDiv (SCALE * SCALE) dlo hdlo_pos
            push_cast at hc
            rw [le_div_iff₀ hS]
            calc 1 / log ((LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ)) * SCALE
                ≤ ((SCALE : ℝ) / dlo) * SCALE := by gcongr
              _ = (SCALE : ℝ) * SCALE / dlo := by ring
              _ ≤ ((ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) := hc
          linarith
        have hbd := (integral_Ioc_bounds_of_const hab hint_sub
          (fun t ht ↦ hg_at_r.trans (g_antitone_Ioo
            ⟨lt_of_le_of_lt (by positivity) ht.1, lt_trans ht.2 (by rw [div_lt_one hM']; exact_mod_cast hlt1)⟩
            ⟨by positivity, by rw [div_lt_one hM']; exact_mod_cast hlt1⟩ ht.2.le))
          (fun t ht ↦ (g_mem_Icc (lt_of_le_of_lt (by positivity) ht.1)).2)).1
        rw [hlen] at hbd
        set glo := LI2_M * SCALE / (LI2_M - (k + 1)) - ceilDiv (SCALE * SCALE) dlo
        have hstep : ((glo / LI2_M : ℕ) : ℝ) / SCALE ≤ ((glo : ℝ) / SCALE) * (1 / LI2_M) := by
          have := floorDiv_le_real glo LI2_M hM
          rw [div_le_iff₀ hS]
          calc ((glo / LI2_M : ℕ) : ℝ) ≤ (glo : ℝ) / LI2_M := this
            _ = (glo : ℝ) / SCALE * (1 / LI2_M) * SCALE := by field_simp [hS.ne']
        exact hstep.trans hbd
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkM : k < LI2_M := Finset.mem_range.mp hk
      have ha : (0 : ℝ) + (k : ℝ) * (1 - 0) / LI2_M = (k : ℝ) / LI2_M := by ring
      have hb : (0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (1 - 0) / LI2_M = ((k + 1 : ℕ) : ℝ) / LI2_M := by ring
      rw [ha, hb]
      have hab : (k : ℝ) / LI2_M ≤ ((k + 1 : ℕ) : ℝ) / LI2_M := by
        gcongr; exact_mod_cast Nat.le_succ k
      have hlen : ((k + 1 : ℕ) : ℝ) / LI2_M - (k : ℝ) / LI2_M = 1 / (LI2_M : ℝ) := by
        push_cast; field_simp; ring
      have hint_sub : IntegrableOn g (Ioc ((k : ℝ) / LI2_M) (((k + 1 : ℕ) : ℝ) / LI2_M)) :=
        (integrableOn_g 2).mono_set (Ioc_subset_Ioc (by positivity) (by
          rw [div_le_iff₀ hM']; have : k + 1 ≤ LI2_M := hkM; exact_mod_cast (by omega : k + 1 ≤ 2 * LI2_M)))
      by_cases hk0 : k = 0
      · conv_rhs => simp only [hk0, ↓reduceIte]
        have hbd := (integral_Ioc_bounds_of_const hab hint_sub
          (fun t ht ↦ (g_mem_Icc (lt_of_le_of_lt (by positivity) ht.1)).1)
          (fun t ht ↦ (g_mem_Icc (lt_of_le_of_lt (by positivity) ht.1)).2)).2
        rw [hlen] at hbd
        have h1 : (1 : ℝ) * (1 / LI2_M) ≤ ((ceilDiv SCALE LI2_M : ℕ) : ℝ) / SCALE := by
          norm_num [SCALE, LI2_M, ceilDiv]
        exact hbd.trans h1
      · conv_rhs => simp only [hk0, ↓reduceIte]
        have hok := (hok01 k hkM).2
        simp only [hk0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hdhi_pos, hsub_le⟩ := hok
        have hr := logRat_spec (a := LI2_M) (b := k) (by omega) (by omega) (by have : LI2_M = 64 := rfl; omega)
        set dhi := (logRat LI2_M k).2
        have hlog_pos : 0 < log ((LI2_M : ℝ) / (k : ℝ)) :=
          log_pos (by rw [one_lt_div (by positivity)]; exact_mod_cast hkM)
        have hdhi_r : (0 : ℝ) < dhi := by exact_mod_cast hdhi_pos
        have hlog_le : log ((LI2_M : ℝ) / (k : ℝ)) ≤ (dhi : ℝ) / SCALE := hr.2
        have hg_at_l :
            g ((k : ℝ) / LI2_M) ≤
              (((ceilDiv (LI2_M * SCALE) (LI2_M - k) - (SCALE * SCALE) / dhi : ℕ) : ℝ) / SCALE) := by
          have hsub_cast : (((ceilDiv (LI2_M * SCALE) (LI2_M - k) - (SCALE * SCALE) / dhi : ℕ) : ℝ)) =
              ((ceilDiv (LI2_M * SCALE) (LI2_M - k) : ℕ) : ℝ) - (((SCALE * SCALE) / dhi : ℕ) : ℝ) :=
            Nat.cast_sub hsub_le
          rw [hsub_cast, sub_div]
          have hg_rw : g ((k : ℝ) / LI2_M) =
              (LI2_M : ℝ) / ((LI2_M - k : ℕ) : ℝ) - 1 / log ((LI2_M : ℝ) / (k : ℝ)) := by
            simp only [g]
            have hinv : log ((k : ℝ) / LI2_M) = -log ((LI2_M : ℝ) / (k : ℝ)) := by
              rw [← log_inv, inv_div]
            have hsubM : ((LI2_M - k : ℕ) : ℝ) = (LI2_M : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
            have hden : (k : ℝ) / LI2_M - 1 = -((LI2_M : ℝ) - (k : ℝ)) / LI2_M := by
              field_simp [hM'.ne']; ring
            have hne1 : (LI2_M : ℝ) - (k : ℝ) ≠ 0 := by
              have : (k : ℝ) < LI2_M := by exact_mod_cast hkM
              linarith
            rw [hinv, hsubM, hden]
            field_simp [hM'.ne', hne1, hlog_pos.ne']
            ring
          rw [hg_rw]
          have h1 : (LI2_M : ℝ) / ((LI2_M - k : ℕ) : ℝ) ≤
              ((ceilDiv (LI2_M * SCALE) (LI2_M - k) : ℕ) : ℝ) / SCALE := by
            have hc := real_le_ceilDiv (LI2_M * SCALE) (LI2_M - k) (by omega)
            push_cast at hc
            rw [le_div_iff₀ hS]
            calc (LI2_M : ℝ) / ((LI2_M - k : ℕ) : ℝ) * SCALE
                = (LI2_M : ℝ) * SCALE / ((LI2_M - k : ℕ) : ℝ) := by ring
              _ ≤ ((ceilDiv (LI2_M * SCALE) (LI2_M - k) : ℕ) : ℝ) := hc
          have h2 : (((SCALE * SCALE) / dhi : ℕ) : ℝ) / SCALE ≤
              1 / log ((LI2_M : ℝ) / (k : ℝ)) := by
            have hinv_ge : (SCALE : ℝ) / dhi ≤ 1 / log ((LI2_M : ℝ) / (k : ℝ)) := by
              calc (SCALE : ℝ) / dhi = 1 / ((dhi : ℝ) / SCALE) := by field_simp
                _ ≤ 1 / log ((LI2_M : ℝ) / (k : ℝ)) := one_div_le_one_div_of_le hlog_pos hlog_le
            have hd := floorDiv_le_real (SCALE * SCALE) dhi hdhi_pos
            push_cast at hd
            rw [div_le_iff₀ hS]
            calc (((SCALE * SCALE) / dhi : ℕ) : ℝ)
                ≤ (SCALE : ℝ) * SCALE / dhi := hd
              _ = ((SCALE : ℝ) / dhi) * SCALE := by ring
              _ ≤ 1 / log ((LI2_M : ℝ) / (k : ℝ)) * SCALE := by gcongr
          linarith
        have hbd := (integral_Ioc_bounds_of_const hab hint_sub
          (fun t ht ↦ (g_mem_Icc (lt_of_le_of_lt (by positivity) ht.1)).1)
          (fun t ht ↦ (g_antitone_Ioo
            ⟨by positivity, by rw [div_lt_one hM']; exact_mod_cast hkM⟩
            ⟨lt_of_le_of_lt (by positivity) ht.1, lt_of_lt_of_le ht.2 (by rw [div_le_one hM']; exact_mod_cast hkM)⟩
            ht.1.le).trans hg_at_l)).2
        rw [hlen] at hbd
        set ghi := ceilDiv (LI2_M * SCALE) (LI2_M - k) - (SCALE * SCALE) / dhi
        have hstep : ((ghi : ℝ) / SCALE) * (1 / LI2_M) ≤ ((ceilDiv ghi LI2_M : ℕ) : ℝ) / SCALE := by
          have := real_le_ceilDiv ghi LI2_M hM
          rw [le_div_iff₀ hS]
          calc ((ghi : ℝ) / SCALE) * (1 / LI2_M) * SCALE = (ghi : ℝ) / LI2_M := by field_simp [hS.ne']
            _ ≤ ((ceilDiv ghi LI2_M : ℕ) : ℝ) := this
        exact hbd.trans hstep
  -- Bound ∫_{(1,2]} g using li2Lo12 and li2Hi12
  have h12 : (li2Lo12 : ℝ) / SCALE ≤ ∫ t in Ioc 1 2, g t ∧
      ∫ t in Ioc 1 2, g t ≤ (li2Hi12 : ℝ) / SCALE := by
    have hpart := integral_Ioc_partition 1 2 (by norm_num) LI2_M hM
      ((integrableOn_g 2).mono_set (Ioc_subset_Ioc_left (by norm_num)))
    rw [hpart]
    simp only [li2Lo12, li2Hi12, Nat.cast_sum, Finset.sum_div]
    constructor
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkM : k < LI2_M := Finset.mem_range.mp hk
      have ha : (1 : ℝ) + (k : ℝ) * (2 - 1) / LI2_M = ((LI2_M + k : ℕ) : ℝ) / LI2_M := by
        push_cast; field_simp; ring
      have hb : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 - 1) / LI2_M =
          ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M := by
        push_cast; field_simp; ring
      rw [ha, hb]
      have hab : ((LI2_M + k : ℕ) : ℝ) / LI2_M ≤ ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : LI2_M + k ≤ LI2_M + k + 1)) hM'.le
      have hlen : ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M - ((LI2_M + k : ℕ) : ℝ) / LI2_M =
          1 / (LI2_M : ℝ) := by
        push_cast; field_simp; ring
      have hint_sub : IntegrableOn g
          (Ioc (((LI2_M + k : ℕ) : ℝ) / LI2_M) (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M)) :=
        (integrableOn_g 2).mono_set (Ioc_subset_Ioc (by positivity) (by
          rw [div_le_iff₀ hM']; exact_mod_cast (by omega : LI2_M + k + 1 ≤ 2 * LI2_M)))
      obtain ⟨hdhi_pos, hsub_le⟩ := (hok12 k hkM).1
      have hr := logRat_spec (a := LI2_M + k + 1) (b := LI2_M) hM (by omega)
        (by have : LI2_M = 64 := rfl; omega)
      set dhi := (logRat (LI2_M + k + 1) LI2_M).2
      have hlog_pos : 0 < log (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) :=
        log_pos (by rw [one_lt_div hM']; exact_mod_cast (by omega : LI2_M < LI2_M + k + 1))
      have hdhi_r : (0 : ℝ) < dhi := by exact_mod_cast hdhi_pos
      have hg_at_r :
          ((((SCALE * SCALE) / dhi - ceilDiv (LI2_M * SCALE) (k + 1) : ℕ) : ℝ) / SCALE) ≤
            g (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) := by
        have hsub_cast : ((((SCALE * SCALE) / dhi - ceilDiv (LI2_M * SCALE) (k + 1) : ℕ) : ℝ)) =
            (((SCALE * SCALE) / dhi : ℕ) : ℝ) - ((ceilDiv (LI2_M * SCALE) (k + 1) : ℕ) : ℝ) :=
          Nat.cast_sub hsub_le
        rw [hsub_cast, sub_div]
        have hg_rw : g (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) =
            1 / log (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) - (LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          simp only [g]
          have hsub : ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M - 1 = ((k + 1 : ℕ) : ℝ) / LI2_M := by
            push_cast; field_simp; ring
          rw [hsub, one_div_div]
        rw [hg_rw]
        have h1 : (((SCALE * SCALE) / dhi : ℕ) : ℝ) / SCALE ≤
            1 / log (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) := by
          have hinv_ge : (SCALE : ℝ) / dhi ≤ 1 / log (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) := by
            calc (SCALE : ℝ) / dhi = 1 / ((dhi : ℝ) / SCALE) := by field_simp
              _ ≤ 1 / log (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) :=
                one_div_le_one_div_of_le hlog_pos hr.2
          have hd := floorDiv_le_real (SCALE * SCALE) dhi hdhi_pos
          push_cast at hd
          rw [div_le_iff₀ hS]
          calc (((SCALE * SCALE) / dhi : ℕ) : ℝ) ≤ (SCALE : ℝ) * SCALE / dhi := hd
            _ = ((SCALE : ℝ) / dhi) * SCALE := by ring
            _ ≤ 1 / log (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M) * SCALE := by gcongr
        have h2 : (LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
            ((ceilDiv (LI2_M * SCALE) (k + 1) : ℕ) : ℝ) / SCALE := by
          have hc := real_le_ceilDiv (LI2_M * SCALE) (k + 1) (by omega)
          rw [Nat.cast_mul] at hc
          rw [le_div_iff₀ hS]
          calc (LI2_M : ℝ) / ((k + 1 : ℕ) : ℝ) * SCALE = (LI2_M : ℝ) * SCALE / ((k + 1 : ℕ) : ℝ) := by ring
            _ ≤ ((ceilDiv (LI2_M * SCALE) (k + 1) : ℕ) : ℝ) := hc
        linarith
      have h1lt : ∀ t ∈ Ioo (((LI2_M + k : ℕ) : ℝ) / LI2_M) (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M),
          (1 : ℝ) < t := by
        intro t ht
        have : (1 : ℝ) ≤ ((LI2_M + k : ℕ) : ℝ) / LI2_M := by
          rw [one_le_div hM']; exact_mod_cast (by omega : LI2_M ≤ LI2_M + k)
        linarith [ht.1]
      have hbd := (integral_Ioc_bounds_of_const hab hint_sub
        (fun t ht ↦ hg_at_r.trans (g_antitone_Ioi (h1lt t ht)
          (by rw [mem_Ioi, one_lt_div hM']; exact_mod_cast (by omega : LI2_M < LI2_M + k + 1)) ht.2.le))
        (fun t ht ↦ (g_mem_Icc (by linarith [h1lt t ht])).2)).1
      rw [hlen] at hbd
      set glo := (SCALE * SCALE) / dhi - ceilDiv (LI2_M * SCALE) (k + 1)
      have hstep : ((glo / LI2_M : ℕ) : ℝ) / SCALE ≤ ((glo : ℝ) / SCALE) * (1 / LI2_M) := by
        have := floorDiv_le_real glo LI2_M hM
        rw [div_le_iff₀ hS]
        calc ((glo / LI2_M : ℕ) : ℝ) ≤ (glo : ℝ) / LI2_M := this
          _ = (glo : ℝ) / SCALE * (1 / LI2_M) * SCALE := by field_simp [hS.ne']
      exact hstep.trans hbd
    · refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkM : k < LI2_M := Finset.mem_range.mp hk
      have ha : (1 : ℝ) + (k : ℝ) * (2 - 1) / LI2_M = ((LI2_M + k : ℕ) : ℝ) / LI2_M := by
        push_cast; field_simp; ring
      have hb : (1 : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 - 1) / LI2_M =
          ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M := by
        push_cast; field_simp; ring
      rw [ha, hb]
      have hab : ((LI2_M + k : ℕ) : ℝ) / LI2_M ≤ ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : LI2_M + k ≤ LI2_M + k + 1)) hM'.le
      have hlen : ((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M - ((LI2_M + k : ℕ) : ℝ) / LI2_M =
          1 / (LI2_M : ℝ) := by
        push_cast; field_simp; ring
      have hint_sub : IntegrableOn g
          (Ioc (((LI2_M + k : ℕ) : ℝ) / LI2_M) (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M)) :=
        (integrableOn_g 2).mono_set (Ioc_subset_Ioc (by positivity) (by
          rw [div_le_iff₀ hM']; exact_mod_cast (by omega : LI2_M + k + 1 ≤ 2 * LI2_M)))
      have h1lt : ∀ t ∈ Ioo (((LI2_M + k : ℕ) : ℝ) / LI2_M) (((LI2_M + k + 1 : ℕ) : ℝ) / LI2_M),
          (1 : ℝ) < t := by
        intro t ht
        have : (1 : ℝ) ≤ ((LI2_M + k : ℕ) : ℝ) / LI2_M := by
          rw [one_le_div hM']; exact_mod_cast (by omega : LI2_M ≤ LI2_M + k)
        linarith [ht.1]
      by_cases hk0 : k = 0
      · conv_rhs => simp only [hk0, ↓reduceIte]
        have hbd := (integral_Ioc_bounds_of_const hab hint_sub
          (fun t ht ↦ (g_mem_Icc (by linarith [h1lt t ht])).1)
          (fun t ht ↦ g_le_half_of_gt_one (h1lt t ht))).2
        rw [hlen] at hbd
        have h1 : ((1 : ℝ) / 2) * (1 / LI2_M) ≤ ((ceilDiv (SCALE / 2) LI2_M : ℕ) : ℝ) / SCALE := by
          norm_num [SCALE, LI2_M, ceilDiv]
        exact hbd.trans h1
      · conv_rhs => simp only [hk0, ↓reduceIte]
        have hok := (hok12 k hkM).2
        simp only [hk0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hdlo_pos, hsub_le⟩ := hok
        have hr := logRat_spec (a := LI2_M + k) (b := LI2_M) hM (by omega)
          (by have : LI2_M = 64 := rfl; omega)
        set dlo := (logRat (LI2_M + k) LI2_M).1
        have hlog_pos : 0 < log (((LI2_M + k : ℕ) : ℝ) / LI2_M) :=
          log_pos (by rw [one_lt_div hM']; exact_mod_cast (by omega : LI2_M < LI2_M + k))
        have hdlo_r : (0 : ℝ) < dlo := by exact_mod_cast hdlo_pos
        have hg_at_l :
            g (((LI2_M + k : ℕ) : ℝ) / LI2_M) ≤
              (((ceilDiv (SCALE * SCALE) dlo - (LI2_M * SCALE) / k : ℕ) : ℝ) / SCALE) := by
          have hsub_cast : (((ceilDiv (SCALE * SCALE) dlo - (LI2_M * SCALE) / k : ℕ) : ℝ)) =
              ((ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) - (((LI2_M * SCALE) / k : ℕ) : ℝ) :=
            Nat.cast_sub hsub_le
          rw [hsub_cast, sub_div]
          have hg_rw : g (((LI2_M + k : ℕ) : ℝ) / LI2_M) =
              1 / log (((LI2_M + k : ℕ) : ℝ) / LI2_M) - (LI2_M : ℝ) / (k : ℝ) := by
            simp only [g]
            have hsub : ((LI2_M + k : ℕ) : ℝ) / LI2_M - 1 = (k : ℝ) / LI2_M := by
              push_cast; field_simp; ring
            rw [hsub, one_div_div]
          rw [hg_rw]
          have h1 : 1 / log (((LI2_M + k : ℕ) : ℝ) / LI2_M) ≤
              ((ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) / SCALE := by
            have hinv_le : 1 / log (((LI2_M + k : ℕ) : ℝ) / LI2_M) ≤ (SCALE : ℝ) / dlo := by
              calc 1 / log (((LI2_M + k : ℕ) : ℝ) / LI2_M)
                  ≤ 1 / ((dlo : ℝ) / SCALE) := one_div_le_one_div_of_le (by positivity) hr.1
                _ = (SCALE : ℝ) / dlo := by field_simp
            have hc := real_le_ceilDiv (SCALE * SCALE) dlo hdlo_pos
            push_cast at hc
            rw [le_div_iff₀ hS]
            calc 1 / log (((LI2_M + k : ℕ) : ℝ) / LI2_M) * SCALE
                ≤ ((SCALE : ℝ) / dlo) * SCALE := by gcongr
              _ = (SCALE : ℝ) * SCALE / dlo := by ring
              _ ≤ ((ceilDiv (SCALE * SCALE) dlo : ℕ) : ℝ) := hc
          have h2 : (((LI2_M * SCALE) / k : ℕ) : ℝ) / SCALE ≤ (LI2_M : ℝ) / (k : ℝ) := by
            have hd := floorDiv_le_real (LI2_M * SCALE) k (by omega)
            push_cast at hd
            rw [div_le_iff₀ hS]
            calc (((LI2_M * SCALE) / k : ℕ) : ℝ) ≤ (LI2_M : ℝ) * SCALE / (k : ℝ) := hd
              _ = (LI2_M : ℝ) / (k : ℝ) * SCALE := by ring
          linarith
        have hbd := (integral_Ioc_bounds_of_const hab hint_sub
          (fun t ht ↦ (g_mem_Icc (by linarith [h1lt t ht])).1)
          (fun t ht ↦ (g_antitone_Ioi
            (by rw [mem_Ioi, one_lt_div hM']; exact_mod_cast (by omega : LI2_M < LI2_M + k))
            (h1lt t ht) ht.1.le).trans hg_at_l)).2
        rw [hlen] at hbd
        set ghi := ceilDiv (SCALE * SCALE) dlo - (LI2_M * SCALE) / k
        have hstep : ((ghi : ℝ) / SCALE) * (1 / LI2_M) ≤ ((ceilDiv ghi LI2_M : ℕ) : ℝ) / SCALE := by
          have := real_le_ceilDiv ghi LI2_M hM
          rw [le_div_iff₀ hS]
          calc ((ghi : ℝ) / SCALE) * (1 / LI2_M) * SCALE = (ghi : ℝ) / LI2_M := by field_simp [hS.ne']
            _ ≤ ((ceilDiv ghi LI2_M : ℕ) : ℝ) := this
        exact hbd.trans hstep
  have hlo_cast : (1042000000 : ℝ) ≤ (li2Lo01 : ℝ) + (li2Lo12 : ℝ) := by exact_mod_cast hlo_tot
  have hhi_cast : (li2Hi01 : ℝ) + (li2Hi12 : ℝ) ≤ (1051000000 : ℝ) := by exact_mod_cast hhi_tot
  rw [hsplit]
  constructor
  · calc (1042000000 : ℝ) / SCALE
        ≤ ((li2Lo01 : ℝ) + (li2Lo12 : ℝ)) / SCALE := by gcongr
      _ = (li2Lo01 : ℝ) / SCALE + (li2Lo12 : ℝ) / SCALE := add_div _ _ _
      _ ≤ _ := add_le_add h01.1 h12.1
  · calc (∫ t in Ioc 0 1, g t) + ∫ t in Ioc 1 2, g t
        ≤ (li2Hi01 : ℝ) / SCALE + (li2Hi12 : ℝ) / SCALE := add_le_add h01.2 h12.2
      _ = ((li2Hi01 : ℝ) + (li2Hi12 : ℝ)) / SCALE := (add_div _ _ _).symm
      _ ≤ (1051000000 : ℝ) / SCALE := by gcongr

end ButheNumericsRiemannPi.v1.Dev
