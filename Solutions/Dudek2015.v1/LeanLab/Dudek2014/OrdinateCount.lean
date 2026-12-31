/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.Rosser1941.v1.Conclusions
import LeanLab.Dudek2014.SigmaRosser
import LeanLab.PNTPort.ExplicitPsi1.Ordinates
import LeanLab.PNTPort.StrongPNT.ZetaBounds
import LeanLab.PNTPort.ZetaZeros.Sym

/-!
# Rosser's count for the ordinates `gZ`

`Rosser1941.v1.theorem_19` counts the zeros of `ζ` with `0 < Im ρ ≤ T`, with multiplicity.
`gZ` lists the ordinates of all nontrivial zeros, of both signs. The two are matched by complex
conjugation, which keeps the multiplicity, and by the absence of zeros on the real segment
`(0, 1)`. The result is `RosserN70 gZ`, the form that `SigmaRosser.lean` uses. No Riemann
hypothesis is needed here.
-/

namespace LeanLab.Dudek2014.OrdinateCount

open Complex Filter Topology
open scoped ComplexConjugate

/-! ### Conjugation keeps the order of a zero -/

lemma analyticAt_conj_conj {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w) :
    AnalyticAt ℂ (fun z ↦ conj (g (conj z))) (conj w) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  have hc : Tendsto (fun z : ℂ ↦ conj z) (𝓝 (conj w)) (𝓝 w) := by
    have := (Complex.continuous_conj.tendsto (conj w))
    simpa using this
  filter_upwards [hc.eventually hg] with z hz
  exact differentiableAt_conj_conj_iff.mpr hz

lemma order_le_conj {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w) {n : ℕ}
    (hn : (n : ℕ∞) ≤ analyticOrderAt g w) :
    (n : ℕ∞) ≤ analyticOrderAt (fun z ↦ conj (g (conj z))) (conj w) := by
  rw [natCast_le_analyticOrderAt hg] at hn
  rw [natCast_le_analyticOrderAt (analyticAt_conj_conj hg)]
  obtain ⟨h, hh, he⟩ := hn
  refine ⟨_, analyticAt_conj_conj hh, ?_⟩
  have hc : Tendsto (fun z : ℂ ↦ conj z) (𝓝 (conj w)) (𝓝 w) := by
    have := (Complex.continuous_conj.tendsto (conj w))
    simpa using this
  filter_upwards [hc.eventually he] with z hz
  rw [hz]
  simp [map_mul, map_pow, map_sub]

/-- Conjugating an analytic function preserves its analytic order. -/
theorem order_conj {g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w) :
    analyticOrderAt (fun z ↦ conj (g (conj z))) (conj w) = analyticOrderAt g w := by
  apply le_antisymm
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    have := order_le_conj (analyticAt_conj_conj hg) hn
    simpa using this
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    exact order_le_conj hg hn

/-- A zero of `ζ` and its conjugate have the same order. -/
theorem orderNat_conj {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (conj ρ) = analyticOrderNatAt riemannZeta ρ := by
  have han : AnalyticAt ℂ riemannZeta ρ := by
    apply DifferentiableOn.analyticAt (s := ({1}ᶜ : Set ℂ))
    · intro s hs
      exact (differentiableAt_riemannZeta hs).differentiableWithinAt
    · exact isOpen_compl_singleton.mem_nhds hρ
  have h := order_conj han
  have e : (fun z : ℂ => conj (riemannZeta (conj z))) = riemannZeta := by
    funext z; rw [riemannZeta_conj, Complex.conj_conj]
  rw [e] at h
  simp only [analyticOrderNatAt, h]

/-! ### No zero on the real segment -/

/-- `ζ` has no zero on the real segment `(0, 1)`. -/
theorem riemannZeta_ne_zero_of_real {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  have hf (r : ℝ) (hrhalf : 1 / 2 ≤ r) (hr1 : r < 1) : riemannZeta (r : ℂ) ≠ 0 := by
    have hrpos : 0 < r := by linarith
    have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hrone : (r : ℂ) ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.one_re] at hh
      linarith
    intro hz
    let I : ℂ := ∫ x in Set.Ioi (1 : ℝ),
      (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((r : ℂ) + 1)
    have he := Zeta0EqZeta (N := 1) (by norm_num) (s := (r : ℂ))
      (by simpa using hrpos) hrone
    rw [hz] at he
    norm_num [riemannZeta0, Finset.sum_range_succ, Complex.zero_cpow hrne] at he
    change (1 : ℂ) + -1 / (1 - (r : ℂ)) + -(1 / 2) + (r : ℂ) * I = 0 at he
    have hid : 1 / (1 - (r : ℂ)) = (1 / 2 : ℂ) + (r : ℂ) * I := by
      linear_combination -he
    have hb := ZetaBnd_aux1b 1 (by norm_num) (σ := r) (t := 0) hrpos
    simp only [Nat.cast_one, Complex.ofReal_zero, zero_mul, add_zero, Real.one_rpow] at hb
    change ‖I‖ ≤ 1 / r at hb
    have hm : r * ‖I‖ ≤ 1 := by
      have hh := (le_div_iff₀ hrpos).mp hb
      nlinarith
    have hn : ‖(1 : ℂ) / (1 - (r : ℂ))‖ ≤ 1 / 2 + r * ‖I‖ := by
      rw [hid]
      calc
        ‖(1 / 2 : ℂ) + (r : ℂ) * I‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(r : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 2 + r * ‖I‖ := by
          rw [norm_mul]
          norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    have hn' : (1 : ℝ) / (1 - r) ≤ 1 / 2 + r * ‖I‖ := by
      simpa only [norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr1)] using hn
    have htwo : (2 : ℝ) ≤ 1 / (1 - r) := by
      rw [le_div_iff₀ (sub_pos.mpr hr1)]
      linarith
    linarith
  by_cases hs : 1 / 2 ≤ s
  · exact hf s hs h1
  · intro hz
    have hh := LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero
      (ρ := (s : ℂ)) (by simpa using h0) (by simpa using h1) hz
    exact hf (1 - s) (by linarith) (by linarith) (by simpa using hh)

/-! ### The counts -/

open LeanLab.PNTPort.ExplicitPsi1 LeanLab.PNTPort.ExplicitPsi1.Trivial
open LeanLab.Dudek2014.SigmaRosser

lemma strip_of_mem {ρ : ℂ} (h : ρ ∈ Zall) : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  rw [Zall_eq] at h; exact h

lemma ne_one_of_mem {ρ : ℂ} (h : ρ ∈ Zall) : ρ ≠ 1 := by
  rintro rfl
  have := (strip_of_mem h).2.2
  simp at this

lemma im_ne_zero_of_mem {ρ : ℂ} (h : ρ ∈ Zall) : ρ.im ≠ 0 := by
  obtain ⟨hz, h0, h1⟩ := strip_of_mem h
  intro him
  apply riemannZeta_ne_zero_of_real h0 h1
  rwa [show ((ρ.re : ℝ) : ℂ) = ρ from Complex.ext (by simp) (by simp [him])]

/-- Conjugation on the nontrivial zeros. -/
noncomputable def conjZ : Zall ≃ Zall where
  toFun ρ := ⟨conj (ρ : ℂ), by rw [riemannZeta_conj, ρ.2.1, map_zero], by simpa using ρ.2.2⟩
  invFun ρ := ⟨conj (ρ : ℂ), by rw [riemannZeta_conj, ρ.2.1, map_zero], by simpa using ρ.2.2⟩
  left_inv ρ := by ext; simp
  right_inv ρ := by ext; simp

/-- The order of a zero, as a real number. -/
noncomputable def m (ρ : Zall) : ℝ := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)

lemma m_nonneg (ρ : Zall) : 0 ≤ m ρ := Nat.cast_nonneg _

/-- The orders of the zeros with `|Im ρ| ≤ T`. -/
noncomputable def wA (T : ℝ) (ρ : Zall) : ℝ := if |(ρ : ℂ).im| ≤ T then m ρ else 0

/-- The orders of the zeros with `0 < Im ρ ≤ T`. -/
noncomputable def wP (T : ℝ) (ρ : Zall) : ℝ :=
  if 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T then m ρ else 0

lemma summable_wA (T : ℝ) : Summable (wA T) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
    (summable_hw.mul_left ((1 + |T|) * (2 + |T|)))
  · unfold wA; split_ifs
    · exact m_nonneg ρ
    · exact le_rfl
  · obtain ⟨-, h0, h1⟩ := strip_of_mem ρ.2
    unfold wA; split_ifs with h
    · have hT : |(ρ : ℂ).im| ≤ |T| := h.trans (le_abs_self T)
      have n1 : ‖(ρ : ℂ)‖ ≤ 1 + |T| := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [abs_of_pos h0]; linarith
      have n2 : ‖(ρ : ℂ) + 1‖ ≤ 2 + |T| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one]; linarith
      have hρ0 : (ρ : ℂ) ≠ 0 := fun e => by rw [e] at h0; simp at h0
      have hρ1 : (ρ : ℂ) + 1 ≠ 0 := fun e => by
        have := congrArg Complex.re e; simp at this; linarith
      have hpos : 0 < ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ := norm_pos_iff.mpr (mul_ne_zero hρ0 hρ1)
      have hle : ‖(ρ : ℂ) * ((ρ : ℂ) + 1)‖ ≤ (1 + |T|) * (2 + |T|) := by
        rw [norm_mul]; exact mul_le_mul n1 n2 (norm_nonneg _) (by positivity)
      unfold hw
      rw [mul_div_assoc', le_div_iff₀ hpos, mul_comm]
      exact mul_le_mul_of_nonneg_right hle (m_nonneg ρ)
    · exact mul_nonneg (by positivity) (hw_nonneg _)

lemma summable_wP (T : ℝ) : Summable (wP T) := by
  refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_wA T)
  · unfold wP; split_ifs
    · exact m_nonneg ρ
    · exact le_rfl
  · unfold wP wA
    by_cases h : 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T
    · rw [if_pos h, if_pos (by rw [abs_of_pos h.1]; exact h.2)]
    · rw [if_neg h]; split_ifs
      · exact m_nonneg ρ
      · exact le_rfl

lemma wA_eq (T : ℝ) (ρ : Zall) : wA T ρ = wP T ρ + wP T (conjZ ρ) := by
  have hm : m (conjZ ρ) = m ρ := by
    unfold m; exact_mod_cast orderNat_conj (ne_one_of_mem ρ.2)
  have him : ((conjZ ρ : Zall) : ℂ).im = -(ρ : ℂ).im := by simp [conjZ]
  unfold wA wP
  rw [hm, him]
  rcases lt_or_gt_of_ne (im_ne_zero_of_mem ρ.2) with h | h
  · rw [abs_of_neg h, if_neg (c := 0 < (ρ : ℂ).im ∧ _) (fun c => absurd c.1 (by linarith)),
      zero_add]
    by_cases h2 : -(ρ : ℂ).im ≤ T
    · rw [if_pos h2, if_pos ⟨by linarith, h2⟩]
    · rw [if_neg h2, if_neg (fun c => h2 c.2)]
  · rw [abs_of_pos h, if_neg (c := 0 < -(ρ : ℂ).im ∧ _) (fun c => absurd c.1 (by linarith)),
      add_zero]
    by_cases h2 : (ρ : ℂ).im ≤ T
    · rw [if_pos h2, if_pos ⟨h, h2⟩]
    · rw [if_neg h2, if_neg (fun c => h2 c.2)]

/-- The two-sided count is twice the one-sided count. -/
lemma tsum_wA (T : ℝ) : ∑' ρ, wA T ρ = 2 * ∑' ρ, wP T ρ := by
  have h2 : Summable (fun ρ => wP T (conjZ ρ)) := conjZ.summable_iff.mpr (summable_wP T)
  rw [tsum_congr (wA_eq T), (summable_wP T).tsum_add h2, conjZ.tsum_eq (wP T)]
  ring

/-- The network's order agrees with the lab's away from the pole. -/
lemma zetaOrder_eq {z : ℂ} (hz : z ≠ 1) :
    ((IEANTN.zetaOrder z : ℤ) : ℝ) = (analyticOrderNatAt riemannZeta z : ℝ) := by
  have han : AnalyticAt ℂ riemannZeta z := by
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
    exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hz)
  unfold IEANTN.zetaOrder analyticOrderNatAt
  rw [han.meromorphicOrderAt_eq]
  cases h : analyticOrderAt riemannZeta z with
  | top => simp
  | coe n =>
    simp only [ENat.map_natCast, ENat.toNat_natCast]
    rw [show WithTop.untopD (0 : ℤ) ((n : ℤ) : WithTop ℤ) = (n : ℤ) from rfl]
    push_cast
    rfl

/-- The network's `N(T)` is the one-sided count. -/
lemma zetaZeroesSum_eq (T : ℝ) :
    IEANTN.zetaZeroesSum Set.univ (Set.Ioc 0 T) (fun _ ↦ (1 : ℝ)) = ∑' ρ, wP T ρ := by
  have e1 : (∑' ρ, wP T ρ) = ∑' z : ℂ, Zall.indicator (fun z =>
      if 0 < z.im ∧ z.im ≤ T then (analyticOrderNatAt riemannZeta z : ℝ) else 0) z := by
    rw [← tsum_subtype]; rfl
  unfold IEANTN.zetaZeroesSum
  rw [e1, tsum_subtype (IEANTN.zetaZeroesIn Set.univ (Set.Ioc 0 T))
    (fun ρ : ℂ ↦ (1 : ℝ) * ((IEANTN.zetaOrder ρ : ℤ) : ℝ))]
  congr 1
  funext z
  by_cases hm : z ∈ IEANTN.zetaZeroesIn Set.univ (Set.Ioc 0 T)
  · obtain ⟨-, ⟨a, b⟩, hz⟩ := id hm
    have hz0 : riemannZeta z = 0 := hz
    have hz1 : z ≠ 1 := by intro e; rw [e] at a; simp at a
    have hre : 0 < z.re := by
      by_contra hc
      exact LeanLab.PNTPort.ZetaZeros.zeta_ne_zero_of_re_nonpos (not_lt.mp hc) a.ne' hz0
    have hZ : z ∈ Zall := ⟨hz0, by linarith⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hZ, if_pos ⟨a, b⟩, one_mul,
      zetaOrder_eq hz1]
  · rw [Set.indicator_of_notMem hm]
    by_cases hZ : z ∈ Zall
    · rw [Set.indicator_of_mem hZ, if_neg]
      exact fun hc => hm ⟨trivial, hc, hZ.1⟩
    · rw [Set.indicator_of_notMem hZ]

/-- A sum over the index type of zeros with multiplicity. -/
lemma sigma_sum {F : Zall → ℝ} (h0 : ∀ ρ, 0 ≤ F ρ) (hs : Summable (fun ρ => m ρ * F ρ)) :
    Summable (fun i : ZIdx => F i.1) ∧ ∑' i : ZIdx, F i.1 = ∑' ρ, m ρ * F ρ := by
  have hfib : ∀ ρ : Zall, ∑' _c : Fin (analyticOrderNatAt riemannZeta (ρ : ℂ)), F ρ = m ρ * F ρ := by
    intro ρ
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have h : Summable (fun i : ZIdx => F i.1) := by
    rw [summable_sigma_of_nonneg (fun i => h0 i.1)]
    exact ⟨fun ρ => Summable.of_finite, by simp_rw [hfib]; exact hs⟩
  refine ⟨h, ?_⟩
  rw [h.tsum_sigma' (fun ρ => Summable.of_finite)]
  exact tsum_congr hfib

/-- The number of listed ordinates with a property is at most the sum of the orders. -/
lemma card_le {P : ℝ → Prop} [DecidablePred P] (hs : Summable (fun ρ : Zall =>
      m ρ * (if P (ρ : ℂ).im then 1 else 0))) (s : Finset ZIdx) :
    ((s.filter (fun i => P (gZ i))).card : ℝ) ≤
      ∑' ρ : Zall, m ρ * (if P (ρ : ℂ).im then 1 else 0) := by
  have h0 : ∀ ρ : Zall, (0 : ℝ) ≤ if P (ρ : ℂ).im then 1 else 0 := by
    intro ρ; split_ifs <;> norm_num
  obtain ⟨h1, h2⟩ := sigma_sum h0 hs
  rw [← h2, Finset.card_filter, Nat.cast_sum]
  refine le_trans (le_of_eq ?_) (h1.sum_le_tsum s (fun i _ => h0 i.1))
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold gZ
  split_ifs <;> simp

/-- **Rosser's Theorem 19 gives `RosserN70` for the ordinates of the zeros of `ζ`.** -/
theorem rosserN70_gZ (hR : Rosser1941.v1.theorem_19) : RosserN70 gZ := by
  have hN : ∀ T : ℝ, 70 ≤ T → |∑' ρ, wP T ρ - Mt T| ≤ Rt T := by
    intro T hT
    have h := (hR T (by linarith)).le
    rw [zetaZeroesSum_eq] at h
    have e : Mt T = T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8 := by
      have hT0 : 0 < T := by linarith
      have hp := Real.pi_pos
      unfold Mt
      rw [show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 from
        (div_div _ _ _).symm, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [e]; exact h
  have eA : ∀ T : ℝ, (fun ρ : Zall => m ρ * (if |(ρ : ℂ).im| ≤ T then 1 else 0)) = wA T := by
    intro T; funext ρ; unfold wA; split_ifs <;> simp
  constructor
  · intro T hT s
    have h := card_le (P := fun g => |g| ≤ T) (by rw [eA]; exact summable_wA T) s
    rw [eA, tsum_wA] at h
    have := (abs_le.mp (hN T hT)).2
    linarith
  · intro T t hT hTt s
    have eD : (fun ρ : Zall => m ρ * (if T < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ t then 1 else 0)) =
        fun ρ => wA t ρ - wA T ρ := by
      funext ρ; unfold wA
      by_cases h1 : |(ρ : ℂ).im| ≤ T
      · rw [if_neg (fun c => absurd c.1 (not_lt.mpr h1)), if_pos (h1.trans hTt), if_pos h1]; ring
      · by_cases h2 : |(ρ : ℂ).im| ≤ t
        · rw [if_pos ⟨not_le.mp h1, h2⟩, if_pos h2, if_neg h1]; ring
        · rw [if_neg (fun c => h2 c.2), if_neg h2, if_neg h1]; ring
    have h := card_le (P := fun g => T < |g| ∧ |g| ≤ t)
      (by rw [eD]; exact (summable_wA t).sub (summable_wA T)) s
    rw [eD, (summable_wA t).tsum_sub (summable_wA T), tsum_wA, tsum_wA] at h
    have h1 := (abs_le.mp (hN T hT)).1
    have h2 := (abs_le.mp (hN t (hT.trans hTt))).2
    linarith

end LeanLab.Dudek2014.OrdinateCount
