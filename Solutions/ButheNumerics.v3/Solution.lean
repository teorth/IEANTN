/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant, XBTDMT
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import IEANTN.Nodes.ButheNumerics.v3.Conclusions

/-!
# Solution: `ButheNumerics.v3`

`−A(10) = li(10) − π(10) − (10 − θ(10)) / log 10 > 0.1`. The true value is `0.14487`, so the bounds
below have `0.0449` to share, and dropping `li 2 ≈ 1.045` (as `Li ≤ li` would) is not affordable.

* `li 10 = ∫₀² g + Li 10` exactly, where `g t = 1 / log t − 1 / (t − 1)` is `1 / log` with its pole
  removed (`li_eq`, from `ButheNumerics.v2`, whose helpers are reused here verbatim).
* `∫₀² g ≥ 1 + 1/36 + 1/250 = 1.03178` (true `1.04516`). On `(0, 2]`, apart from `t = 1`, `g t` is at
  least the quartic `1/2 − u/12 + u²/24 − 19u³/720 + u⁴/100` in `u = t − 1`. That follows from the
  [3/2] Padé bound `log (1 + u) ≤ u (30 + 21u + u²) / (30 + 36u + 9u²)` for `u > −1`, whose
  difference has derivative `9u⁵ / ((30 + 36u + 9u²)² (1 + u))`, of the sign of `u`.
* `Li 10 ≥ 5.09797` (true `5.12044`): the midpoint rule on `[2, 5/2, 3, 4, 5, 6, 8, 10]`, a lower bound
  because `1 / log` is convex (`midpoint_le_integral`, from `ButheNumerics.v2`). Each midpoint's log
  is bounded above through a nearby `2ᵃ3ᵇ` and `log x ≤ x − 1`.
* `π(10) = 4`, `θ(10) = log 210 ≥ 5.346762` and `log 10 ≥ 2.302477`, so
  `(10 − θ(10)) / log 10 ≤ 2.020971`.

Total: `1.031777 + 5.097977 − 4 − 2.020971 = 0.108784 > 0.1`.
-/

open Real MeasureTheory Set Filter Topology

namespace ButheNumerics.v3.Dev

/-! ### From `Solutions/ButheNumerics.v2/LogIntegral.lean` (Teddy Tennant), unchanged -/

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

/-- `li x ≥ Li x`, that is `li 2 ≥ 0`. -/
theorem Li_le_li {x : ℝ} (hx : 2 ≤ x) : IEANTN.Li x ≤ IEANTN.li x := by
  have hlog : IntervalIntegrable (fun t ↦ 1 / log t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    have : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1])) this).continuousWithinAt
  have hpole : IntervalIntegrable (fun t : ℝ ↦ 1 / (t - 1)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact (continuousAt_const.div (by fun_prop) (by linarith [ht.1])).continuousWithinAt
  have h2x : ∫ t in Ioc 2 x, g t = IEANTN.Li x - log (x - 1) := by
    rw [← intervalIntegral.integral_of_le hx, IEANTN.Li]
    simp only [g]
    rw [intervalIntegral.integral_sub hlog hpole,
      intervalIntegral.integral_comp_sub_right (fun t ↦ 1 / t), integral_one_div]
    · norm_num
    · rw [mem_uIcc]; rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) <;> linarith
  have hmono : ∫ t in Ioc 2 x, g t ≤ ∫ t in Ioc 0 x, g t :=
    setIntegral_mono_set (integrableOn_g x)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ (g_mem_Icc ht.1).1)
      (Ioc_subset_Ioc_left (by norm_num)).eventuallyLE
  rw [li_eq hx]
  linarith

/-- The tangent line to `1 / log` at `m` lies below it. This is the convexity of `1 / log t`,
proved from `log (t / m) ≤ t / m - 1` and `(log m - log t) ^ 2 ≥ 0`. -/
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

/-- The midpoint rule is a lower bound for the convex `1 / log t`. -/
theorem midpoint_le_integral {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hc : log ((a + b) / 2) ≤ c) :
    (b - a) / c ≤ ∫ t in a..b, 1 / log t := by
  set m := (a + b) / 2
  have hm : 1 < m := by simp only [m]; linarith
  have hL := log_pos hm
  have hcont : ContinuousOn (fun t ↦ 1 / log t) (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt
  have hlin : Continuous fun t : ℝ ↦ 1 / log m - (t - m) / (m * log m ^ 2) := by fun_prop
  calc (b - a) / c ≤ (b - a) / log m := by
        gcongr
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
          hcont.intervalIntegrable fun t ht ↦ tangent_le_inv_log hm (by linarith [ht.1])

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

/-- `li 10 = ∫ (0, 2] g + Li 10`. -/
theorem li_ten_eq : IEANTN.li 10 = (∫ t in Ioc 0 2, g t) + IEANTN.Li 10 := by
  rw [li_eq (by norm_num), ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 10),
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      ((integrableOn_g 10).mono_set (Ioc_subset_Ioc_right (by norm_num)))
      ((integrableOn_g 10).mono_set (Ioc_subset_Ioc_left (by norm_num))),
    integral_g_Ioc_two (by norm_num)]
  ring

/-! ### `li 2`: a Padé bound for `log`, then a quartic below `g` -/

theorem pade_den_pos {v : ℝ} (hv : -1 < v) : 0 < 30 + 36 * v + 9 * v ^ 2 := by
  nlinarith [sq_nonneg (v + 1)]

theorem pade_hasDerivAt {v : ℝ} (hv : -1 < v) :
    HasDerivAt (fun w : ℝ ↦ w * (30 + 21 * w + w ^ 2) / (30 + 36 * w + 9 * w ^ 2) - log (1 + w))
      (9 * v ^ 5 / ((30 + 36 * v + 9 * v ^ 2) ^ 2 * (1 + v))) v := by
  have hD := pade_den_pos hv
  have hN : HasDerivAt (fun w : ℝ ↦ w * (30 + 21 * w + w ^ 2)) (30 + 42 * v + 3 * v ^ 2) v :=
    ((hasDerivAt_id' v).mul ((((hasDerivAt_id' v).const_mul 21).const_add 30).add
      (hasDerivAt_pow 2 v))).congr_deriv (by norm_num; ring)
  have hDd : HasDerivAt (fun w : ℝ ↦ 30 + 36 * w + 9 * w ^ 2) (36 + 18 * v) v :=
    ((((hasDerivAt_id' v).const_mul 36).const_add 30).add ((hasDerivAt_pow 2 v).const_mul 9)).congr_deriv
      (by norm_num; ring)
  have hL : HasDerivAt (fun w : ℝ ↦ log (1 + w)) (1 / (1 + v)) v := by
    have := ((hasDerivAt_id v).const_add 1).log (by simp; linarith)
    simpa using this
  have h1 : (1 + v) ≠ 0 := by linarith
  have hD0 := hD.ne'
  have key : ((30 + 42 * v + 3 * v ^ 2) * (30 + 36 * v + 9 * v ^ 2) - v * (30 + 21 * v + v ^ 2) * (36 + 18 * v))
      / (30 + 36 * v + 9 * v ^ 2) ^ 2 - 1 / (1 + v) = 9 * v ^ 5 / ((30 + 36 * v + 9 * v ^ 2) ^ 2 * (1 + v)) := by
    rw [div_sub_div _ _ (pow_ne_zero 2 hD0) h1,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hD0) h1) (mul_ne_zero (pow_ne_zero 2 hD0) h1)]
    ring
  have := (hN.div hDd hD0).sub hL
  rw [key] at this
  exact this

/-- The [3/2] Padé approximant of `log (1 + u)` lies above it for every `u > −1`. -/
theorem log_one_add_le_pade {u : ℝ} (hu : -1 < u) :
    log (1 + u) ≤ u * (30 + 21 * u + u ^ 2) / (30 + 36 * u + 9 * u ^ 2) := by
  set F : ℝ → ℝ := fun w ↦ w * (30 + 21 * w + w ^ 2) / (30 + 36 * w + 9 * w ^ 2) - log (1 + w) with hF
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousOn F (Ioi (-1)) := fun w hw ↦
    (pade_hasDerivAt (mem_Ioi.mp hw)).continuousAt.continuousWithinAt
  suffices 0 ≤ F u by simp only [F] at this; linarith
  rcases le_or_gt 0 u with h0 | h0
  · have hmono : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun w ↦ 9 * w ^ 5 / ((30 + 36 * w + 9 * w ^ 2) ^ 2 * (1 + w)))
        (convex_Ici 0)
        (hcont.mono fun w hw ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hw]))
        (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · rw [interior_Ici] at hw
        exact (pade_hasDerivAt (by linarith [mem_Ioi.mp hw])).hasDerivWithinAt
      · rw [interior_Ici] at hw
        have := mem_Ioi.mp hw
        have := pade_den_pos (show -1 < w by linarith)
        positivity
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h0) h0
    linarith
  · have hanti : AntitoneOn F (Ioc (-1) 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun w ↦ 9 * w ^ 5 / ((30 + 36 * w + 9 * w ^ 2) ^ 2 * (1 + w)))
        (convex_Ioc (-1) 0)
        (hcont.mono fun w hw ↦ mem_Ioi.mpr hw.1)
        (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      · rw [interior_Ioc] at hw
        exact (pade_hasDerivAt hw.1).hasDerivWithinAt
      · rw [interior_Ioc] at hw
        have hD := pade_den_pos hw.1
        have h5 : w ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hw.2.le
        have hpos : 0 < (30 + 36 * w + 9 * w ^ 2) ^ 2 * (1 + w) := by
          have : 0 < 1 + w := by linarith [hw.1]
          positivity
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have := hanti ⟨hu, h0.le⟩ ⟨by norm_num, le_rfl⟩ h0.le
    linarith

/-- On `(0, 2]`, away from `t = 1`, `g` lies above a quartic in `u = t − 1`. -/
theorem quartic_le_g {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (ht1 : t ≠ 1) :
    1 / 2 - (t - 1) / 12 + (t - 1) ^ 2 / 24 - 19 * (t - 1) ^ 3 / 720 + (t - 1) ^ 4 / 100 ≤ g t := by
  have hu1 : -1 < t - 1 := by linarith
  have hu2 : t - 1 ≤ 1 := by linarith
  have hu0 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hN : 0 < 30 + 21 * (t - 1) + (t - 1) ^ 2 := by nlinarith
  have hD := pade_den_pos hu1
  have hpade := log_one_add_le_pade hu1
  rw [show 1 + (t - 1) = t by ring] at hpade
  have hinv : (30 + 36 * (t - 1) + 9 * (t - 1) ^ 2) / ((t - 1) * (30 + 21 * (t - 1) + (t - 1) ^ 2))
      ≤ 1 / log t := by
    rcases lt_or_gt_of_ne hu0 with hneg | hpos
    · have hP : (t - 1) * (30 + 21 * (t - 1) + (t - 1) ^ 2) / (30 + 36 * (t - 1) + 9 * (t - 1) ^ 2) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hN) hD
      have := one_div_le_one_div_of_neg_of_le hP hpade
      rwa [one_div_div] at this
    · have hL : 0 < log t := log_pos (by linarith)
      have := one_div_le_one_div_of_le hL hpade
      rwa [one_div_div] at this
  have hsplit : (30 + 36 * (t - 1) + 9 * (t - 1) ^ 2) / ((t - 1) * (30 + 21 * (t - 1) + (t - 1) ^ 2))
      - 1 / (t - 1) = (15 + 8 * (t - 1)) / (30 + 21 * (t - 1) + (t - 1) ^ 2) := by
    have hN' := hN.ne'
    rw [div_sub_div _ _ (mul_ne_zero hu0 hN') hu0, div_eq_div_iff (mul_ne_zero (mul_ne_zero hu0 hN') hu0) hN']
    ring
  have hpoly : 1 / 2 - (t - 1) / 12 + (t - 1) ^ 2 / 24 - 19 * (t - 1) ^ 3 / 720 + (t - 1) ^ 4 / 100
      ≤ (15 + 8 * (t - 1)) / (30 + 21 * (t - 1) + (t - 1) ^ 2) := by
    rw [le_div_iff₀ hN]
    have hB : 0 ≤ 17 / 80 - 661 / 3600 * (t - 1) - (t - 1) ^ 2 / 100 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu2) (show 0 ≤ (t - 1) + 1 by linarith)]
    have hq : (15 + 8 * (t - 1)) - (1 / 2 - (t - 1) / 12 + (t - 1) ^ 2 / 24 - 19 * (t - 1) ^ 3 / 720
        + (t - 1) ^ 4 / 100) * (30 + 21 * (t - 1) + (t - 1) ^ 2)
        = (t - 1) ^ 4 * (17 / 80 - 661 / 3600 * (t - 1) - (t - 1) ^ 2 / 100) := by ring
    have := mul_nonneg (pow_nonneg (sq_nonneg (t - 1)) 2 |>.trans_eq (by ring) : 0 ≤ (t - 1) ^ 4) hB
    linarith
  simp only [g]
  linarith

/-- `li 2 = ∫ (0, 2] g ≥ 1 + 1/36 + 1/250`; the true value is `1.04516`. -/
theorem integral_g_two_ge : 1 + 1 / 36 + 1 / 250 ≤ ∫ t in Ioc 0 2, g t := by
  have hp : Continuous fun t : ℝ ↦
      1 / 2 - (t - 1) / 12 + (t - 1) ^ 2 / 24 - 19 * (t - 1) ^ 3 / 720 + (t - 1) ^ 4 / 100 := by
    fun_prop
  have hval : ∫ t in Ioc (0 : ℝ) 2,
      (1 / 2 - (t - 1) / 12 + (t - 1) ^ 2 / 24 - 19 * (t - 1) ^ 3 / 720 + (t - 1) ^ 4 / 100)
      = 1 + 1 / 36 + 1 / 250 := by
    rw [← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_comp_sub_right
        (fun x : ℝ ↦ 1 / 2 - x / 12 + x ^ 2 / 24 - 19 * x ^ 3 / 720 + x ^ 4 / 100)]
    have hQ : ∀ x ∈ uIcc (0 - 1 : ℝ) (2 - 1), HasDerivAt
        (fun x : ℝ ↦ x / 2 - x ^ 2 / 24 + x ^ 3 / 72 - 19 * x ^ 4 / 2880 + x ^ 5 / 500)
        (1 / 2 - x / 12 + x ^ 2 / 24 - 19 * x ^ 3 / 720 + x ^ 4 / 100) x := by
      intro x _
      exact ((((((hasDerivAt_id' x).div_const 2).sub ((hasDerivAt_pow 2 x).div_const 24)).add
        ((hasDerivAt_pow 3 x).div_const 72)).sub (((hasDerivAt_pow 4 x).const_mul 19).div_const 2880)).add
        ((hasDerivAt_pow 5 x).div_const 500)).congr_deriv (by norm_num; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ ((by fun_prop : Continuous fun x : ℝ ↦
      1 / 2 - x / 12 + x ^ 2 / 24 - 19 * x ^ 3 / 720 + x ^ 4 / 100).intervalIntegrable _ _)]
    norm_num
  rw [← hval]
  refine setIntegral_mono_ae_restrict hp.integrableOn_Ioc (integrableOn_g 2) ?_
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 1 := compl_mem_ae_iff.mpr (measure_singleton 1)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht h1
  exact quartic_le_g ht.1 ht.2 h1

/-! ### Logs of small numbers, through `2ᵃ3ᵇ` -/

theorem log_le_via {m : ℝ} (hm : 0 < m) (a b : ℤ) :
    log m ≤ a * log 2 + b * log 3 + (m / ((2 : ℝ) ^ a * (3 : ℝ) ^ b) - 1) := by
  have hr : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have h := log_le_sub_one_of_pos (div_pos hm hr)
  rw [log_div hm.ne' hr.ne', log_mul (by positivity) (by positivity), log_zpow, log_zpow] at h
  linarith

theorem via_le_log {m : ℝ} (hm : 0 < m) (a b : ℤ) :
    a * log 2 + b * log 3 + (1 - (2 : ℝ) ^ a * (3 : ℝ) ^ b / m) ≤ log m := by
  have hr : 0 < (2 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  have h := one_sub_inv_le_log_of_pos (div_pos hm hr)
  rw [inv_div, log_div hm.ne' hr.ne', log_mul (by positivity) (by positivity), log_zpow, log_zpow] at h
  linarith

/-- `12 log 3 − 19 log 2 = log (3¹² / 2¹⁹)`, and `3¹² / 2¹⁹ = 531441 / 524288` is close to `1`. -/
theorem log_three_eq : log ((531441 : ℝ) / 524288) = 12 * log 3 - 19 * log 2 := by
  rw [log_div (by norm_num) (by norm_num), show (531441 : ℝ) = 3 ^ 12 by norm_num,
    show (524288 : ℝ) = 2 ^ 19 by norm_num, log_pow, log_pow]
  push_cast
  ring

theorem log_three_le' : log 3 ≤ (19 * 0.6931471808 + 7153 / 524288) / 12 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 531441 / 524288 by norm_num)
  rw [log_three_eq] at h
  linarith [log_two_lt_d9]

theorem le_log_three' : (19 * 0.6931471803 + 7153 / 531441) / 12 ≤ log 3 := by
  have h := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 531441 / 524288 by norm_num)
  rw [log_three_eq] at h
  norm_num at h
  linarith [log_two_gt_d9]

/-! ### `Li 10` by the midpoint rule -/

theorem intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / log t) volume a b :=
  ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [uIcc_of_le hab] at ht
    exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
      (log_pos (by linarith [ht.1])).ne').continuousWithinAt

/-- `Li 10 > 5.09797`; the true value is `5.12044`. -/
theorem Li_10_gt : (5.09797 : ℝ) < IEANTN.Li 10 := by
  have l2 := log_two_lt_d9
  have l2' := log_two_gt_d9
  have l3 := log_three_le'
  have l3' := le_log_three'
  have hc1 : log ((2 + 5 / 2) / 2) ≤ 405473 / 500000 := by
    have := log_le_via (m := (2 + 5 / 2) / 2) (by norm_num) (-2) 2
    norm_num at this ⊢; linarith
  have hc2 : log ((5 / 2 + 3) / 2) ≤ 1012087 / 1000000 := by
    have := log_le_via (m := (5 / 2 + 3) / 2) (by norm_num) 3 (-1)
    norm_num at this ⊢; linarith
  have hc3 : log ((3 + 4) / 2) ≤ 626451 / 500000 := by
    have := log_le_via (m := (3 + 4) / 2) (by norm_num) 5 (-2)
    norm_num at this ⊢; linarith
  have hc4 : log ((4 + 5) / 2) ≤ 1504093 / 1000000 := by
    have := log_le_via (m := (4 + 5) / 2) (by norm_num) (-1) 2
    norm_num at this ⊢; linarith
  have hc5 : log ((5 + 6) / 2) ≤ 341047 / 200000 := by
    have := log_le_via (m := (5 + 6) / 2) (by norm_num) 4 (-1)
    norm_num at this ⊢; linarith
  have hc6 : log ((6 + 8) / 2) ≤ 1946049 / 1000000 := by
    have := log_le_via (m := (6 + 8) / 2) (by norm_num) 6 (-2)
    norm_num at this ⊢; linarith
  have hc7 : log ((8 + 10) / 2) ≤ 54931 / 25000 := by
    have := log_le_via (m := (8 + 10) / 2) (by norm_num) 0 2
    norm_num at this ⊢; linarith
  have p1 := midpoint_le_integral (by norm_num) (by norm_num) hc1
  have p2 := midpoint_le_integral (by norm_num) (by norm_num) hc2
  have p3 := midpoint_le_integral (by norm_num) (by norm_num) hc3
  have p4 := midpoint_le_integral (by norm_num) (by norm_num) hc4
  have p5 := midpoint_le_integral (by norm_num) (by norm_num) hc5
  have p6 := midpoint_le_integral (by norm_num) (by norm_num) hc6
  have p7 := midpoint_le_integral (by norm_num) (by norm_num) hc7
  have I := fun (a b : ℝ) (ha : 1 < a) (hab : a ≤ b) ↦ intervalIntegrable_inv_log ha hab
  rw [IEANTN.Li,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 8) (I 2 8 (by norm_num) (by norm_num)) (I 8 10 (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 6) (I 2 6 (by norm_num) (by norm_num)) (I 6 8 (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 5) (I 2 5 (by norm_num) (by norm_num)) (I 5 6 (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 4) (I 2 4 (by norm_num) (by norm_num)) (I 4 5 (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 3) (I 2 3 (by norm_num) (by norm_num)) (I 3 4 (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 5 / 2) (I 2 (5 / 2) (by norm_num) (by norm_num)) (I (5 / 2) 3 (by norm_num) (by norm_num))]
  norm_num at p1 p2 p3 p4 p5 p6 p7 ⊢
  linarith

/-! ### The prime terms -/

theorem primorial_ten : primorial 10 = 210 := by decide

theorem theta_ten : Chebyshev.theta 10 = log 210 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat, primorial_ten]
  norm_num

end ButheNumerics.v3.Dev

open ButheNumerics.v3.Dev in
theorem ButheNumerics.v3.challenge_neg_lemma_3_constant_gt_at_10 :
    ButheNumerics.v3.neg_lemma_3_constant_gt_at_10 := by
  have hpi : IEANTN.primeCounting 10 = 4 := by
    rw [IEANTN.primeCounting, Nat.floor_ofNat]
    exact_mod_cast (by decide : Nat.primeCounting 10 = 4)
  have l2 := log_two_lt_d9
  have l2' := log_two_gt_d9
  have l3 := log_three_le'
  have l3' := le_log_three'
  have h210 : 2673381 / 500000 ≤ log 210 := by
    have := via_le_log (m := 210) (by norm_num) (-5) 8
    norm_num at this; linarith
  have h10 : 2302477 / 1000000 ≤ log 10 := by
    have := via_le_log (m := 10) (by norm_num) (-3) 4
    norm_num at this; linarith
  have hfrac : (10 - Chebyshev.theta 10) / log 10 ≤ 2020971 / 1000000 := by
    rw [div_le_iff₀ (by linarith), theta_ten]
    linarith
  have hli : 1 + 1 / 36 + 1 / 250 + 5.09797 < IEANTN.li 10 := by
    rw [li_ten_eq]; linarith [integral_g_two_ge, Li_10_gt]
  rw [ButheNumerics.v3.neg_lemma_3_constant_gt_at_10, hpi]
  linarith
