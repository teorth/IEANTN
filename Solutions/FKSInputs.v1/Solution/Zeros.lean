/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant, Terence Tao
-/
import IEANTN.Nodes.FKSInputs.v1.Conclusions
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Bounded sums over nonreal zeta zeros

Adapted from `Solutions/ZetaZeroes.v1/Zeros.lean` (strip),
`Solutions/FKSTransfer.v1/Solution/Zeros.lean` (finiteness, sums and order), and
`Solutions/RosserSchoenfeld.v2/Proof/Zeta23/ZetaReflect.lean` (conjugating a local
factorization). Mathlib already gives `riemannZeta_conj` at this pin.
-/

namespace FKSInputs.v1
open IEANTN Complex
open scoped ComplexConjugate

/-- Off the real axis the cosine in the functional equation cannot vanish. -/
private lemma strip {s : ℂ} (hz : riemannZeta s = 0) (him : s.im ≠ 0) :
    s.re ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, le_of_not_gt fun h ↦ riemannZeta_ne_zero_of_one_le_re h.le hz⟩
  by_contra! hs
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, s = 1 - w := ⟨1 - s, by ring⟩
  have hw : 1 < w.re := by simp only [sub_re, one_re] at hs; linarith
  have hwn : ∀ n : ℕ, w ≠ -n := by
    rintro n rfl
    simp at hw
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw1 : w ≠ 1 := by rintro rfl; simp at hw
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcos : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
    rw [Ne, cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    have he : w = 2 * (k : ℂ) + 1 := by
      apply mul_left_cancel₀ hpi
      linear_combination 2 * hk
    exact him (by rw [he]; simp)
  rw [riemannZeta_one_sub hwn hw1] at hz
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) hcos)
    (riemannZeta_ne_zero_of_one_lt_re hw) hz
  · simp [cpow_eq_zero_iff, mul_ne_zero two_ne_zero hpi]
  · exact Gamma_ne_zero hwn

lemma finite_zeros {J : Set ℝ} {T : ℝ} (hJ : ∀ t ∈ J, t ≠ 0 ∧ |t| ≤ T) :
    (zetaZeroesIn Set.univ J).Finite := by
  have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -T) (b := T))).image
    (show Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) by fun_prop)
  apply h.inter_riemannZetaZeros_finite.subset
  intro z hz
  obtain ⟨hne, hb⟩ := hJ _ hz.2.1
  exact ⟨⟨(z.re, z.im), ⟨strip hz.2.2 hne, abs_le.mp hb⟩, re_add_im z⟩, hz.2.2⟩

lemma sum_eq {α : Type*} [RCLike α] {J : Set ℝ}
    (hf : (zetaZeroesIn Set.univ J).Finite) (f : ℂ → α) :
    zetaZeroesSum Set.univ J f = ∑ z ∈ hf.toFinset, f z * (zetaOrder z : α) := by
  unfold zetaZeroesSum
  rw [tsum_subtype _ (fun z ↦ f z * (zetaOrder z : α)), tsum_eq_sum (s := hf.toFinset)]
  · exact Finset.sum_congr rfl fun _ hz ↦ Set.indicator_of_mem (hf.mem_toFinset.mp hz) _
  · intro _ hz
    exact Set.indicator_of_notMem (fun h ↦ hz (hf.mem_toFinset.mpr h)) _

private lemma analytic_zeta {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ riemannZeta z := by
  have h : z ≠ 1 := by rintro rfl; simp at hz
  apply DifferentiableOn.analyticAt (s := ({1} : Set ℂ)ᶜ) _ (isOpen_compl_singleton.mem_nhds h)
  exact fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt

lemma order_nonneg {z : ℂ} (hz : 0 < z.im) : 0 ≤ (zetaOrder z : ℝ) := by
  suffices 0 ≤ zetaOrder z by exact_mod_cast this
  rw [zetaOrder, (analytic_zeta hz.ne').meromorphicOrderAt_eq]
  rcases analyticOrderAt riemannZeta z with _ | n
  · exact le_refl 0
  · exact Int.natCast_nonneg n

private lemma tendsto_conj_nhds (w : ℂ) :
    Filter.Tendsto (fun z ↦ conj z) (nhds (conj w)) (nhds w) := by
  have h := continuous_conj.tendsto (conj w)
  rwa [conj_conj] at h

private lemma analyticAt_conj_conj {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f w) :
    AnalyticAt ℂ (fun z ↦ conj (f (conj z))) (conj w) := by
  rw [analyticAt_iff_eventually_differentiableAt] at hf ⊢
  filter_upwards [(tendsto_conj_nhds w).eventually hf] with z hz
  have h := hz.conj_conj
  rw [conj_conj] at h
  exact h

lemma order_conj {w : ℂ} (hw : w.im ≠ 0) : zetaOrder (conj w) = zetaOrder w := by
  have ha := analytic_zeta hw
  have hb := analytic_zeta (z := conj w) (by simpa using hw)
  suffices analyticOrderAt riemannZeta (conj w) = analyticOrderAt riemannZeta w by
    rw [zetaOrder, zetaOrder, ha.meromorphicOrderAt_eq, hb.meromorphicOrderAt_eq, this]
  by_cases htop : analyticOrderAt riemannZeta w = ⊤
  · rw [htop, analyticOrderAt_eq_top]
    filter_upwards [(tendsto_conj_nhds w).eventually (analyticOrderAt_eq_top.mp htop)] with z hz
    simpa using hz
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn, hb.analyticOrderAt_eq_natCast]
  rw [Eq.comm, ha.analyticOrderAt_eq_natCast] at hn
  obtain ⟨g, hg, hgne, hfg⟩ := hn
  refine ⟨fun z ↦ conj (g (conj z)), analyticAt_conj_conj hg, by simpa using hgne, ?_⟩
  filter_upwards [(tendsto_conj_nhds w).eventually hfg] with z hz
  simpa using congrArg (starRingEnd ℂ) hz

end FKSInputs.v1
