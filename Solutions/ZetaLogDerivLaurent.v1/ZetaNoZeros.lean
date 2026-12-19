/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard, Terence Tao
-/
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Convex
import IEANTN.Nodes.LowZeroes.v1.Conclusions

/-!
# Zero-free disc `0 < ‖s - 1‖ < 3` and lower bound on nontrivial zero ordinates

Proves:
1. `riemannZeta_ne_zero_Ico`: `ζ(x) ≠ 0` for real `x ∈ [0, 1)` (adapted from `CH2.v1`'s
   `ZetaReal01.lean` via the Mellin transform of `{t}·1_{t>1}`).
2. `riemannZeta_ne_zero_Ioo_neg_two_zero`: `ζ(x) ≠ 0` for real `x ∈ (-2, 0)` via the
   functional equation `riemannZeta_one_sub`.
3. `riemannZeta_ne_zero_of_norm_sub_one_lt_three`: assuming
   `LowZeroes.v1.no_zeroes_below_first_ordinate`, `ζ(s) ≠ 0` for all `s ≠ 1` with `‖s - 1‖ < 3`.
4. `fourteen_le_abs_im_of_nontrivial_zero` and `fourteen_le_norm_one_sub_of_nontrivial_zero`:
   every nontrivial zero `ρ ∈ zetaZeroesIn (Ioo 0 1) univ` has `|Im ρ| ≥ 14` and `‖1 - ρ‖ ≥ 14`.
-/

open Complex Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace ZetaLogDerivLaurentSol

private noncomputable def gfr (t : ℝ) : ℂ :=
  (Ioi (1 : ℝ)).indicator (fun t ↦ ((Int.fract t : ℝ) : ℂ)) t

private noncomputable def Jz (s : ℂ) : ℂ := mellin gfr (-s)

private theorem norm_gfr_le (t : ℝ) : ‖gfr t‖ ≤ 1 := by
  unfold gfr
  by_cases h : t ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
    exact (Int.fract_lt_one t).le
  · rw [indicator_of_notMem h, norm_zero]; norm_num

private theorem measurable_gfr : Measurable gfr :=
  (Complex.measurable_ofReal.comp measurable_fract).indicator measurableSet_Ioi

private theorem locallyIntegrableOn_gfr : LocallyIntegrableOn gfr (Ioi 0) := by
  intro x _
  refine ⟨Ioo (x - 1) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  exact IntegrableOn.of_bound (by simp) measurable_gfr.aestronglyMeasurable 1
    (Eventually.of_forall norm_gfr_le)

private theorem differentiableAt_Jz {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Jz s := by
  have htop : gfr =O[atTop] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_gfr_le t
  have hbot : gfr =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(-s.re - 1))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [gfr, indicator_of_notMem (by simp only [mem_Ioi, not_lt]; exact ht.2.le), norm_zero]
    positivity
  have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) locallyIntegrableOn_gfr htop
    (by simp; linarith) hbot (by simp)
  exact h.comp s differentiableAt_id.neg

private theorem Jz_ofReal (s : ℝ) :
    Jz (s : ℂ) = ((∫ t in Ioi (1 : ℝ), t ^ (-s - 1) * Int.fract t : ℝ) : ℂ) := by
  rw [Jz, mellin]
  have h1 : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-(s : ℂ) - 1) • gfr t)
      = ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator
          (fun t ↦ (((t ^ (-s - 1) * Int.fract t : ℝ)) : ℂ)) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := ht
    by_cases h : t ∈ Ioi (1 : ℝ)
    · rw [gfr, indicator_of_mem h, indicator_of_mem h, smul_eq_mul]
      push_cast
      rw [Complex.ofReal_cpow ht0.le]
      push_cast; ring
    · rw [gfr, indicator_of_notMem h, indicator_of_notMem h, smul_zero]
  rw [h1, setIntegral_indicator measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 by
      ext t; simp only [mem_inter_iff, mem_Ioi]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩]
  exact integral_ofReal

private theorem integral_fract_eq_termTSum {s : ℝ} (hs : 1 < s) :
    (∫ t in Ioi (1 : ℝ), t ^ (-s - 1) * Int.fract t) = ZetaAsymptotics.termTSum s := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-s - 1) * Int.fract t) (Ioi 1) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -s - 1 < -1) one_pos)
      ?_ ?_
    · exact ((measurable_id.pow_const _).mul measurable_fract).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _),
        abs_of_nonneg (Int.fract_nonneg t)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hint
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpart : ∀ N : ℕ, (∫ t in (1 : ℝ)..((N : ℝ) + 1), t ^ (-s - 1) * Int.fract t)
      = ZetaAsymptotics.termSum s N := by
    intro N
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ ↦ t ^ (-s - 1) * Int.fract t) (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) + 1)
      (n := N) (fun k _ ↦ ?_)
    · simp only [Nat.cast_zero, zero_add] at hadj
      rw [← hadj, ZetaAsymptotics.termSum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ZetaAsymptotics.term]
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (k : ℝ) + 1 + 1 := by rw [ae_iff]; simp
      push_cast
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with t htne ht
      rw [uIoc_of_le (by linarith)] at ht
      have hfl : Int.floor t = (k : ℤ) + 1 := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨ht.1.le, lt_of_le_of_ne ht.2 htne⟩
      have ht0 : (0 : ℝ) < t := by
        have := ht.1; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      rw [Int.fract, hfl]
      push_cast
      rw [show -s - 1 = -(s + 1) by ring, Real.rpow_neg ht0.le]
      ring
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
        (hint.mono_set fun t ht ↦ ?_)
      have := ht.1
      simp only [mem_Ioi]
      linarith
  have ht : Tendsto (fun N : ℕ ↦ ZetaAsymptotics.termSum s N) atTop
      (𝓝 (∫ t in Ioi (1 : ℝ), t ^ (-s - 1) * Int.fract t)) :=
    hlim.congr fun N ↦ hpart N
  have hsum : HasSum (fun n : ℕ ↦ ZetaAsymptotics.term (n + 1) s)
      (∫ t in Ioi (1 : ℝ), t ^ (-s - 1) * Int.fract t) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ZetaAsymptotics.term_nonneg (n + 1) s) _).mpr ht
  rw [ZetaAsymptotics.termTSum, hsum.tsum_eq]

private theorem riemannZeta_ofReal_gt_one {r : ℝ} (hr : 1 < r) :
    riemannZeta (r : ℂ) = ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ r : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hr), Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow hpos]
  push_cast
  rfl

private theorem riemannZeta₀_eq {s : ℂ} (hs : 0 < s.re) : riemannZeta₀ s = 1 - s * Jz s := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ riemannZeta₀ U :=
    differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun z ↦ 1 - z * Jz z) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hUo
    exact (DifferentiableAt.sub (differentiableAt_const _) (differentiableAt_id.mul
      (differentiableAt_Jz hz))).differentiableWithinAt
  have hreal : ∀ r : ℝ, 1 < r → riemannZeta₀ (r : ℂ) = 1 - (r : ℂ) * Jz r := by
    intro r hr
    have hr1 : (r : ℂ) ≠ 1 := by exact_mod_cast hr.ne'
    have hz := riemannZeta_eq_inv_sub_add hr1
    rw [riemannZeta_ofReal_gt_one hr] at hz
    have haux := ZetaAsymptotics.zeta_limit_aux1 hr
    rw [Jz_ofReal, integral_fract_eq_termTSum hr]
    have e : riemannZeta₀ (r : ℂ) =
        (((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ r) - 1 / (r - 1) : ℝ) : ℂ) := by
      rw [eq_sub_of_add_eq' hz.symm]
      push_cast; ring
    rw [e, haux]
    push_cast; ring
  have hfreq : ∃ᶠ z in 𝓝[≠] ((3 / 2 : ℝ) : ℂ), riemannZeta₀ z = 1 - z * Jz z := by
    have hu : Tendsto (fun n : ℕ ↦ (((3 / 2 + 1 / ((n : ℝ) + 2)) : ℝ) : ℂ)) atTop
        (𝓝[≠] ((3 / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (3 / 2 + 1 / ((n : ℝ) + 2) : ℝ)) atTop (𝓝 (3 / 2 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
        rw [add_zero] at h1
        exact (Complex.continuous_ofReal.tendsto _).comp h1
      · simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have h' := Complex.ofReal_injective h
        have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        linarith
    refine hu.frequently (Frequently.of_forall fun n ↦ ?_)
    exact hreal _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show ((3 / 2 : ℝ) : ℂ) ∈ U by simp [hU]) hfreq hs

/-- `ζ(x) ≠ 0` for real `x ∈ [0, 1)`. -/
theorem riemannZeta_ne_zero_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : riemannZeta (x : ℂ) ≠ 0 := by
  rcases h0.eq_or_lt with rfl | hpos
  · rw [Complex.ofReal_zero, riemannZeta_zero]; norm_num
  have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  rw [riemannZeta_eq_inv_sub_add hx1, riemannZeta₀_eq (by simpa using hpos), Jz_ofReal]
  set Jr := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * Int.fract t with hJr
  have hJ0 : 0 ≤ Jr := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Int.fract_nonneg t)
  have e : ((x : ℂ) - 1)⁻¹ + (1 - (x : ℂ) * (Jr : ℂ)) =
      (((x - 1)⁻¹ + 1 - x * Jr : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.ofReal_ne_zero]
  have hneg : (x - 1)⁻¹ + 1 < 0 := by
    have : (x - 1)⁻¹ < -1 := by
      rw [inv_eq_one_div, div_lt_iff_of_neg (by linarith)]; linarith
    linarith
  have : 0 ≤ x * Jr := mul_nonneg hpos.le hJ0
  linarith

/-- `ζ(x) ≠ 0` for real `x ∈ (-2, 0)`. -/
theorem riemannZeta_ne_zero_Ioo_neg_two_zero {x : ℝ} (hm2 : -2 < x) (h0 : x < 0) :
    riemannZeta (x : ℂ) ≠ 0 := by
  set u : ℝ := 1 - x with hu
  have hu1 : 1 < u := by linarith
  have hu3 : u < 3 := by linarith
  have hxeq : (x : ℂ) = 1 - (u : ℂ) := by rw [hu]; push_cast; ring
  rw [hxeq]
  have hne_neg : ∀ n : ℕ, (u : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre : u = -(n : ℝ) := by exact_mod_cast congrArg Complex.re h
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hu1c : (u : ℂ) ≠ 1 := by exact_mod_cast hu1.ne'
  rw [riemannZeta_one_sub hne_neg hu1c]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-(u : ℂ)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    intro h
    have : (2 * Real.pi : ℝ) = 0 := by
      exact_mod_cast congrArg Complex.re h.1
    linarith [Real.pi_pos]
  have hgam : Complex.Gamma (u : ℂ) ≠ 0 := Complex.Gamma_ne_zero hne_neg
  have hcos : Complex.cos ((Real.pi : ℂ) * (u : ℂ) / 2) ≠ 0 := by
    have hcast : (Real.pi : ℂ) * (u : ℂ) / 2 = ((Real.pi * u / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, ← Complex.ofReal_cos, Complex.ofReal_ne_zero]
    have h1 : Real.pi / 2 < Real.pi * u / 2 := by nlinarith [Real.pi_pos]
    have h2' : Real.pi * u / 2 < 3 * Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hneg : Real.cos (Real.pi * u / 2) < 0 := by
      have hshift : Real.cos (Real.pi * u / 2) = -Real.cos (Real.pi * u / 2 - Real.pi) := by
        rw [Real.cos_sub_pi]; ring
      rw [hshift]
      have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi * u / 2 - Real.pi)
        ⟨by linarith, by linarith⟩
      linarith
    exact hneg.ne
  have hzeta : riemannZeta (u : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using hu1)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2pi) hgam) hcos) hzeta

/-- From `LowZeroes.v1.no_zeroes_below_first_ordinate`, `ζ` has no zeros with `0 < |Im s| < 14.134725`. -/
theorem riemannZeta_ne_zero_of_abs_im_pos_lt
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    {s : ℂ} (hpos : 0 < |s.im|) (hlt : |s.im| < 14.134725) : riemannZeta s ≠ 0 := by
  have hm0 : IEANTN.margin 0 = 1 := by simp [IEANTN.margin]
  rw [LowZeroes.v1.no_zeroes_below_first_ordinate, hm0, div_one] at hlow
  intro hz
  rcases lt_trichotomy s.im 0 with hneg | hzero | hpos'
  · have hmem : conj s ∈ IEANTN.zetaZeroesIn Set.univ (Set.Ioo (0 : ℝ) 14.134725) := by
      refine ⟨trivial, ⟨?_, ?_⟩, ?_⟩
      · simp only [Complex.conj_im]; linarith
      · simp only [Complex.conj_im]
        rw [abs_of_neg hneg] at hlt; exact hlt
      · change riemannZeta (conj s) = 0
        rw [riemannZeta_conj, hz, map_zero]
    rw [hlow] at hmem
    exact hmem
  · rw [hzero, abs_zero] at hpos; exact lt_irrefl _ hpos
  · have hmem : s ∈ IEANTN.zetaZeroesIn Set.univ (Set.Ioo (0 : ℝ) 14.134725) := by
      refine ⟨trivial, ⟨hpos', ?_⟩, hz⟩
      rw [abs_of_pos hpos'] at hlt; exact hlt
    rw [hlow] at hmem
    exact hmem

/-- `ζ(s) ≠ 0` on the punctured open disc `0 < ‖s - 1‖ < 3`. -/
theorem riemannZeta_ne_zero_of_norm_sub_one_lt_three
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    {s : ℂ} (hs1 : s ≠ 1) (hnorm : ‖s - 1‖ < 3) : riemannZeta s ≠ 0 := by
  by_cases him : s.im = 0
  · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hs_eq]
    have hre_sub : |s.re - 1| < 3 := by
      calc |s.re - 1| = |(s - 1).re| := by simp
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
        _ < 3 := hnorm
    have hre_gt : -2 < s.re := by linarith [(abs_lt.mp hre_sub).1]
    have hre_ne1 : s.re ≠ 1 := by
      intro h; apply hs1; rw [hs_eq, h]; simp
    rcases lt_trichotomy s.re 0 with hneg | hzero | hpos
    · exact riemannZeta_ne_zero_Ioo_neg_two_zero hre_gt hneg
    · rw [hzero, Complex.ofReal_zero, riemannZeta_zero]; norm_num
    · rcases lt_or_gt_of_ne hre_ne1 with hlt1 | hgt1
      · exact riemannZeta_ne_zero_Ico hpos.le hlt1
      · exact riemannZeta_ne_zero_of_one_lt_re (by simpa using hgt1)
  · have habs_pos : 0 < |s.im| := abs_pos.mpr him
    have habs_lt : |s.im| < 14.134725 := by
      calc |s.im| = |(s - 1).im| := by simp
        _ ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
        _ < 3 := hnorm
        _ < 14.134725 := by norm_num
    exact riemannZeta_ne_zero_of_abs_im_pos_lt hlow habs_pos habs_lt

/-- Every nontrivial zero `ρ ∈ zetaZeroesIn (Ioo 0 1) univ` satisfies `14 ≤ |Im ρ|`. -/
theorem fourteen_le_abs_im_of_nontrivial_zero
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    {ρ : ℂ} (hρ : ρ ∈ IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) :
    (14 : ℝ) ≤ |ρ.im| := by
  obtain ⟨⟨hre0, hre1⟩, _, hz⟩ := hρ
  have him : ρ.im ≠ 0 := by
    intro h0
    have hEq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [h0])
    have hne := riemannZeta_ne_zero_Ico hre0.le hre1
    rw [← hEq] at hne
    exact hne hz
  have hge : 14.134725 ≤ |ρ.im| := by
    by_contra hlt
    push Not at hlt
    exact riemannZeta_ne_zero_of_abs_im_pos_lt hlow (abs_pos.mpr him) hlt hz
  linarith

/-- Every nontrivial zero `ρ ∈ zetaZeroesIn (Ioo 0 1) univ` satisfies `14 ≤ ‖1 - ρ‖`. -/
theorem fourteen_le_norm_one_sub_of_nontrivial_zero
    (hlow : LowZeroes.v1.no_zeroes_below_first_ordinate)
    {ρ : ℂ} (hρ : ρ ∈ IEANTN.zetaZeroesIn (Set.Ioo (0 : ℝ) 1) Set.univ) :
    (14 : ℝ) ≤ ‖1 - ρ‖ := by
  calc (14 : ℝ) ≤ |ρ.im| := fourteen_le_abs_im_of_nontrivial_zero hlow hρ
    _ = |(1 - ρ).im| := by simp
    _ ≤ ‖1 - ρ‖ := Complex.abs_im_le_norm (1 - ρ)

end ZetaLogDerivLaurentSol
