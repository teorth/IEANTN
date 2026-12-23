/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.MT.v1.Conclusions
import IEANTN.Nodes.LowZeroes.v1.Conclusions
import IEANTN.Nodes.ZetaZeroes.v1.Conclusions
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.Linarith

/-!
# Finite zero sets and their multiplicities

The truncation and density hypotheses use open intervals in height.
We count with multiplicity and make no assumption on coincidences of ordinates.
-/

noncomputable section
namespace FKSTransfer.v1
open Real IEANTN

abbrev zeros (I : Set ℝ) (T : ℝ) := zetaZeroesIn I (Set.Ioo 0 T)

variable (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip)

include hs in
theorem finite (I : Set ℝ) (T : ℝ) : (zeros I T).Finite := by
  have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).image
    (show Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * Complex.I) by fun_prop)
  apply h.inter_riemannZetaZeros_finite.subset
  intro z hz
  exact ⟨⟨(z.re, z.im), ⟨hs z hz.2.2 hz.2.1.1.ne', hz.2.1.1.le, hz.2.1.2.le⟩,
    Complex.re_add_im z⟩, hz.2.2⟩

theorem sum_eq {I : Set ℝ} {T : ℝ} (hf : (zeros I T).Finite) (f : ℂ → ℝ) :
    zetaZeroesSum I (Set.Ioo 0 T) f = ∑ z ∈ hf.toFinset, f z * (zetaOrder z : ℝ) := by
  unfold zetaZeroesSum
  rw [tsum_subtype _ (fun z ↦ f z * (zetaOrder z : ℝ)), tsum_eq_sum (s := hf.toFinset)]
  · exact Finset.sum_congr rfl fun _ hz ↦ Set.indicator_of_mem (hf.mem_toFinset.mp hz) _
  · intro _ hz
    exact Set.indicator_of_notMem (fun h ↦ hz (hf.mem_toFinset.mpr h)) _

theorem order_nonneg {z : ℂ} (hz : 0 < z.im) : 0 ≤ (zetaOrder z : ℝ) := by
  have h : z ≠ 1 := by rintro rfl; simp at hz
  have ha : AnalyticAt ℂ riemannZeta z := by
    apply (DifferentiableOn.analyticAt (s := ({1} : Set ℂ)ᶜ) _ (isOpen_compl_singleton.mem_nhds h))
    exact fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
  suffices 0 ≤ zetaOrder z by exact_mod_cast this
  rw [zetaOrder, ha.meromorphicOrderAt_eq]
  rcases analyticOrderAt riemannZeta z with _ | n
  · exact le_refl 0
  · exact Int.natCast_nonneg n

include hs in
theorem count {S : Finset ℂ} {I : Set ℝ} {T : ℝ}
    (hS : ∀ z ∈ S, z ∈ zeros I T) :
    (∑ z ∈ S, (zetaOrder z : ℝ)) ≤ zetaZeroesSum I (Set.Ioo 0 T) (fun _ ↦ 1) := by
  have hf := finite hs I T
  rw [sum_eq hf]
  simp only [one_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ hf.mem_toFinset.mpr (hS z hz))
    fun z hz _ ↦ order_nonneg (hf.mem_toFinset.mp hz).2.1.1

theorem zfr (h0 : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (hm : MT.v1.zero_free_region_sharpened) {T : ℝ} {z : ℂ} (hz : z ∈ zeros Set.univ T) :
    1 < z.im ∧ z.re < 1 ∧ z.re ≤ 1 - 1 / (5.5666305 * log z.im) := by
  have h : 2 ≤ z.im := by
    by_contra! h
    have hh : z ∈ zetaZeroesIn Set.univ (Set.Ioo 0 (14.134725 / margin 0)) :=
      ⟨trivial, ⟨hz.2.1.1, h.trans (by norm_num [margin])⟩, hz.2.2⟩
    rw [show zetaZeroesIn _ _ = ∅ from h0] at hh
    exact hh
  refine ⟨by linarith, lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz.2.2, ?_⟩
  apply le_of_not_gt
  intro hh
  have h' := hm z.re z.im h hh.le
  rw [Complex.re_add_im] at h'
  exact h' hz.2.2

end FKSTransfer.v1
