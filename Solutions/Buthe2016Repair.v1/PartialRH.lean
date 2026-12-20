/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# From the first block of located zeroes to finite RH

`located_0_1000` excludes ordinate zero, whereas `RiemannHypothesisUpTo` includes it.
We handle this endpoint by Abel summation with constant coefficients and analytic continuation.
The Mellin argument is adapted from Terence Tao's `Solutions/CH2.v1/ZetaReal01.lean`.
-/

namespace Buthe2016Repair.v1

open Complex MeasureTheory Filter Topology Set

private noncomputable def remainder (s : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) * Int.fract t

private theorem remainder_diff {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ remainder s := by
  let g := (Ioi (1 : ℝ)).indicator fun t ↦ ((Int.fract t : ℝ) : ℂ)
  have hg (t : ℝ) : ‖g t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [show g t = _ from indicator_of_mem ht _, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
    · simp [g, ht]
  have hloc : LocallyIntegrableOn g (Ioi 0) := by
    intro x _
    refine ⟨Ioo (x - 1) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    have hm : Measurable g :=
      (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi
    exact IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable 1 (Eventually.of_forall hg)
  have htop : g =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simpa using hg t
  have hbot : g =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(-s.re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    simp [g, ht.2.not_gt]
  have heq : remainder = fun z ↦ mellin g (-z) := by
    ext1 z
    simp only [remainder, mellin, g, ← indicator_smul, setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_right zero_le_one]
    simp only [smul_eq_mul]
  rw [heq]
  exact (mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
    (by simp; linarith) hbot (by simp)).comp s differentiableAt_id.neg

private theorem zeta_regular_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta₀ s = 1 - s * remainder s := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    simpa [Nat.card_Icc] using (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop)
  have hz := LSeries_eq_mul_integral' 1 zero_le_one hs hO
  rw [LSeries_one_eq_riemannZeta hs] at hz
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
    mul_one] at hz
  have ha : (-s).re < -1 := by simpa using hs
  have hb : (-s - 1).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * Int.fract t) (Ioi 1) := by
    refine (integrableOn_Ioi_cpow_of_lt hb one_pos).mul_bdd (c := 1)
      (Complex.measurable_ofReal.comp measurable_fract).aestronglyMeasurable ?_
    exact Eventually.of_forall fun t ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
      exact (Int.fract_lt_one t).le
  have heq : riemannZeta s = s * ((s - 1)⁻¹ - remainder s) := by
    rw [hz, remainder, show (s - 1)⁻¹ = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) by
      rw [integral_Ioi_cpow_of_lt ha one_pos, ofReal_one, one_cpow, neg_add_eq_sub,
        ← neg_sub s 1, neg_div_neg_eq, one_div],
      ← integral_sub (integrableOn_Ioi_cpow_of_lt ha one_pos) hi]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := one_pos.trans ht
    have hpow := cpow_add (-s - 1) 1 (ofReal_ne_zero.mpr ht0.ne')
    rw [sub_add_cancel, cpow_one] at hpow
    rw [hpow, Int.fract, ← Int.natCast_floor_eq_floor ht0.le]
    push_cast
    rw [show -(s + 1) = -s - 1 by ring]
    ring
  have h1 : s ≠ 1 := fun h ↦ hs.ne (by rw [h, one_re])
  rw [riemannZeta_eq_inv_sub_add h1] at heq
  rw [eq_sub_of_add_eq' heq]
  field_simp [sub_ne_zero.mpr h1]
  ring

private theorem zeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    riemannZeta x ≠ 0 := by
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₀ U :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd ho
  have hg : AnalyticOnNhd ℂ (fun z ↦ 1 - z * remainder z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) ho
    exact (DifferentiableAt.sub (differentiableAt_const _) (differentiableAt_id.mul
      (remainder_diff hz))).differentiableWithinAt
  have he := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz using zeta_regular_eq_of_one_lt hz)
  let J := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * Int.fract t
  have hJ : 0 ≤ J := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg (one_pos.trans ht).le _) (Int.fract_nonneg t)
  have hr : remainder x = (J : ℂ) := by
    unfold remainder
    trans ∫ t in Ioi (1 : ℝ), ((t ^ (-x - 1) * Int.fract t : ℝ) : ℂ)
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [ofReal_mul, ofReal_cpow (one_pos.trans ht).le, ofReal_sub, ofReal_neg, ofReal_one]
    · exact integral_ofReal
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  rw [riemannZeta_eq_inv_sub_add hxne, he (show (x : ℂ) ∈ U from hx)]
  dsimp only
  rw [hr]
  have hn : (x - 1)⁻¹ < -1 := by
    rw [inv_eq_one_div, div_lt_iff_of_neg (by linarith)]; linarith
  exact_mod_cast (show (x - 1)⁻¹ + (1 - x * J) ≠ 0 by linarith [mul_nonneg hx.le hJ])

/-- The first block of located zeroes suffices, including the upper endpoint. -/
theorem partialRH (h : ZetaZeroLocations.v1.located_0_1000) :
    IEANTN.RiemannHypothesisUpTo 1000 := by
  constructor
  rintro ⟨s, ⟨hleft, hright⟩, ⟨hlo, hhi⟩, hz⟩
  rcases hlo.eq_or_lt with him | him
  · have he : (s.re : ℂ) = s := Complex.ext rfl him
    apply zeta_real_ne_zero (by linarith : 0 < s.re) hright
    rwa [he]
  · exact hleft.ne' (h s ⟨trivial, ⟨him, hhi⟩, hz⟩).1

end Buthe2016Repair.v1
