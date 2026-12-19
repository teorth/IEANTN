/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Chebyshev

/-!
# Stieltjes partial summation for `riemannPrimeCounting` and `G₃` antiderivative

Establishes:
* The principal-value representation `li x = (∫ t in Ioc 0 2, g t) + Li x` for `x ≥ 2`, with
  `g t = 1 / log t - 1 / (t - 1)`.
* Integration by parts for `Li x` and for `riemannPrimeCounting x`:
  `π*(x) = ψ(x) / log x + ∫ t in 2..x, ψ(t) / (t * (log t)^2)` for `x ≥ 2`.
* The exact Stieltjes identity relative to any basepoint `2 ≤ a ≤ x`:
  `li x - π*(x) = (li a - π*(a) - (a - ψ(a)) / log a) + (x - ψ(x)) / log x
                   + ∫ t in a..x, (t - ψ(t)) / (t * (log t)^2)`.
* The elementary antiderivative `G₃(t) = (2√t / (log t)^2) * (1 + 4 / log t + 48 / (log t)^2)`
  satisfying `G₃'(t) ≥ 1 / (√t * (log t)^2)` for all `t ≥ exp 16`.
-/

namespace ButheTheorem2RiemannPiSol

open Real MeasureTheory Set Filter Topology IEANTN

/-! ### Principal value `li` and integration by parts for `Li` -/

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
      ext t; simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, mem_union, mem_Icc]; constructor
      · rintro ⟨⟨h1, h2⟩, hn⟩
        by_cases hle : t ≤ 1 - ε
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨by push Not at hle; by_contra hc; exact hn ⟨hle, by linarith⟩, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, by linarith [hε.1]⟩, fun ⟨hl, _⟩ ↦ by linarith⟩
        · exact ⟨⟨by linarith [hε.1], h2⟩, fun ⟨_, hr⟩ ↦ by linarith⟩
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

/-! ### Stieltjes identity for `riemannPrimeCounting` and `Chebyshev.psi` -/

theorem contOn_inv_t_log_sq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    ContinuousOn (fun t : ℝ => (t * (log t) ^ 2)⁻¹) (Set.uIcc x₀ x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hx₀ ht.1
  have hlog : 0 < log t := log_pos ht1
  have hne : t * (log t) ^ 2 ≠ 0 := by positivity
  exact ((continuousAt_id.mul
    ((continuousAt_log (by linarith)).pow 2)).inv₀ hne).continuousWithinAt

theorem intervalIntegrable_psi_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => Chebyshev.psi t / (t * (log t) ^ 2)) volume x₀ x := by
  simpa [div_eq_mul_inv] using
    Chebyshev.psi_mono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq hx₀ hx)

theorem intervalIntegrable_psi_sub_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => (Chebyshev.psi t - t) / (t * (log t) ^ 2)) volume x₀ x := by
  have h := (Chebyshev.psi_mono.intervalIntegrable.sub
    (continuous_id.intervalIntegrable (μ := volume) x₀ x)).mul_continuousOn
      (contOn_inv_t_log_sq hx₀ hx)
  simpa [div_eq_mul_inv] using h

theorem intervalIntegrable_sub_psi_div {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (fun t : ℝ => (t - Chebyshev.psi t) / (t * (log t) ^ 2)) volume x₀ x := by
  have h := ((continuous_id.intervalIntegrable (μ := volume) x₀ x).sub
    Chebyshev.psi_mono.intervalIntegrable).mul_continuousOn (contOn_inv_t_log_sq hx₀ hx)
  simpa [div_eq_mul_inv] using h

theorem integral_inv_t_log_sq {c x : ℝ} (hc : 1 < c) (hcx : c ≤ x) :
    ∫ t in c..x, (t * (log t) ^ 2)⁻¹ = 1 / log c - 1 / log x := by
  have hint : IntervalIntegrable (fun t : ℝ => (t * (log t) ^ 2)⁻¹) volume c x :=
    (contOn_inv_t_log_sq hc hcx).intervalIntegrable
  have hderiv : ∀ t ∈ Set.uIcc c x,
      HasDerivAt (fun s : ℝ => -(log s)⁻¹) ((t * (log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hcx] at ht
    have ht1 : 1 < t := lt_of_lt_of_le hc ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog : log t ≠ 0 := (log_pos ht1).ne'
    have h := (Real.hasDerivAt_log ht0).inv hlog
    refine h.neg.congr_deriv ?_
    field_simp
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  ring

private lemma primeCounting_rpow_eq_zero_of_lt {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (hgt : ⌊Real.log x / Real.log 2⌋₊ < m) :
    primeCounting (x ^ (1 / (m : ℝ))) = 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log x / Real.log 2 < (m : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
  have hlog : Real.log x < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hl2).mp hlt
  have hrpow : x ^ (1 / (m : ℝ)) < 2 := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < x)]
    have h1 : Real.log x * (1 / (m : ℝ)) < Real.log 2 := by
      rw [mul_one_div, div_lt_iff₀ hm_pos]
      linarith
    calc Real.exp (Real.log x * (1 / (m : ℝ))) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr h1
      _ = 2 := Real.exp_log (by norm_num)
  have hfl : ⌊x ^ (1 / (m : ℝ))⌋₊ < 2 := (Nat.floor_lt (by positivity)).mpr hrpow
  unfold primeCounting
  interval_cases h : ⌊x ^ (1 / (m : ℝ))⌋₊
  · exact_mod_cast (by decide : Nat.primeCounting 0 = 0)
  · exact_mod_cast (by decide : Nat.primeCounting 1 = 0)

theorem riemannPrimeCounting_eq_sum_Icc {x : ℝ} (hx : 1 ≤ x) :
    riemannPrimeCounting x =
      ∑ m ∈ Finset.Icc 1 ⌊Real.log x / Real.log 2⌋₊,
        primeCounting (x ^ (1 / (m : ℝ))) / (m : ℝ) := by
  set N := ⌊Real.log x / Real.log 2⌋₊ with hN_def
  unfold riemannPrimeCounting
  rw [tsum_eq_sum (s := Finset.range N)]
  · refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ h; dsimp only at h; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro k _
      push_cast
      rfl
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have h0 := primeCounting_rpow_eq_zero_of_lt hx (m := k + 1) (by omega) (by omega)
    push_cast at h0 ⊢
    rw [h0, zero_div]

private lemma primeCounting_eq_card_filter (N : ℕ) :
    (Nat.primeCounting N : ℝ) = ((Finset.Icc 0 N).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, zero_le, true_and, Nat.lt_succ_iff]

private lemma intervalIntegrable_theta_rpow_div {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    IntervalIntegrable
      (fun t : ℝ => Chebyshev.theta (t ^ (1 / (m : ℝ))) / (t * (Real.log t) ^ 2)) volume 2 x := by
  have hmono : MonotoneOn (fun t : ℝ => Chebyshev.theta (t ^ (1 / (m : ℝ)))) (uIcc 2 x) := by
    intro a ha b hb hab
    rw [uIcc_of_le hx] at ha hb
    exact Chebyshev.theta_mono (Real.rpow_le_rpow (by linarith [ha.1]) hab (by positivity))
  simpa [div_eq_mul_inv] using
    hmono.intervalIntegrable.mul_continuousOn (contOn_inv_t_log_sq one_lt_two hx)

private lemma rpow_term_stieltjes {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    primeCounting (x ^ (1 / (m : ℝ))) / (m : ℝ) =
      Chebyshev.theta (x ^ (1 / (m : ℝ))) / Real.log x +
        ∫ t in (2 : ℝ)..x, Chebyshev.theta (t ^ (1 / (m : ℝ))) / (t * (Real.log t) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  set M := ⌊x ^ (1 / (m : ℝ))⌋₊ with hM_def
  set P := (Finset.Icc 0 M).filter Nat.Prime with hP_def
  have htheta_eq : ∀ t ∈ Icc (2 : ℝ) x,
      Chebyshev.theta (t ^ (1 / (m : ℝ))) =
        ∑ p ∈ P, Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht_le : t ^ (1 / (m : ℝ)) ≤ x ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow ht0 ht.2 (by positivity)
    rw [Chebyshev.theta_eq_sum_Icc]
    have hsub : (Finset.Icc 0 ⌊t ^ (1 / (m : ℝ))⌋₊).filter Nat.Prime ⊆ P := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc, hP_def, hM_def] at hp ⊢
      exact ⟨⟨Nat.zero_le _, hp.1.2.trans (Nat.floor_mono ht_le)⟩, hp.2⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_le : (p : ℝ) ≤ t ^ (1 / (m : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hp.1.2
      have hpm : (p : ℝ) ^ m ≤ t := by
        calc (p : ℝ) ^ m ≤ (t ^ (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le m
          _ = t := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht0, one_div_mul_cancel hm_ne, Real.rpow_one]
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hpm)]
    · intro p hp hnot
      simp only [Finset.mem_filter, Finset.mem_Icc, hP_def] at hp hnot
      have hp_gt : t ^ (1 / (m : ℝ)) < (p : ℝ) := by
        by_contra hle
        push Not at hle
        exact hnot ⟨⟨Nat.zero_le _, (Nat.le_floor_iff (by positivity)).mpr hle⟩, hp.2⟩
      have hpm : t < (p : ℝ) ^ m := by
        calc t = (t ^ (1 / (m : ℝ))) ^ m := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht0, one_div_mul_cancel hm_ne, Real.rpow_one]
          _ < (p : ℝ) ^ m := pow_lt_pow_left₀ hp_gt (by positivity) (by omega)
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici, not_le]; exact hpm)]
  have hterm_int : ∀ p ∈ P,
      IntervalIntegrable
        (fun t : ℝ => Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
          (t * (Real.log t) ^ 2)) volume 2 x := by
    intro p _
    have heq : (fun t : ℝ => Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
          (t * (Real.log t) ^ 2)) =
        Set.indicator (Set.Ici ((p : ℝ) ^ m))
          (fun t : ℝ => Real.log (p : ℝ) * (t * (Real.log t) ^ 2)⁻¹) := by
      ext t; by_cases h : t ∈ Set.Ici ((p : ℝ) ^ m) <;> simp [h, div_eq_mul_inv]
    rw [heq]
    have hcont : ContinuousOn (fun t : ℝ => Real.log (p : ℝ) * (t * (Real.log t) ^ 2)⁻¹)
        (Set.uIcc 2 x) :=
      continuousOn_const.mul (contOn_inv_t_log_sq one_lt_two hx)
    have hint_full : IntegrableOn (fun t : ℝ => Real.log (p : ℝ) * (t * (Real.log t) ^ 2)⁻¹)
        (Ioc 2 x) :=
      (hcont.integrableOn_compact isCompact_uIcc).mono_set
        (by rw [uIcc_of_le hx]; exact Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact hint_full.indicator measurableSet_Ici
  have hint_eq : (∫ t in (2 : ℝ)..x, Chebyshev.theta (t ^ (1 / (m : ℝ))) / (t * (Real.log t) ^ 2)) =
      ∑ p ∈ P, ∫ t in (2 : ℝ)..x,
        Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_finsetSum hterm_int]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    rw [htheta_eq t ht, Finset.sum_div]
  have hsingle : ∀ p ∈ P,
      (∫ t in (2 : ℝ)..x,
        Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
          (t * (Real.log t) ^ 2)) =
      1 / (m : ℝ) - Real.log (p : ℝ) / Real.log x := by
    intro p hp
    have hp_mem := hp
    simp only [hP_def, hM_def, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.two_le
    have hpm_ge : (2 : ℝ) ≤ (p : ℝ) ^ m := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
        _ ≤ (p : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hp2 m
    have hpm_le : (p : ℝ) ^ m ≤ x := by
      have hp_le : (p : ℝ) ≤ x ^ (1 / (m : ℝ)) := (Nat.le_floor_iff (by positivity)).mp hp.1.2
      calc (p : ℝ) ^ m ≤ (x ^ (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) hp_le m
        _ = x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hm_ne,
              Real.rpow_one]
    have hi := hterm_int p hp_mem
    have hsplit : (∫ t in (2 : ℝ)..x,
          Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
            (t * (Real.log t) ^ 2)) =
        (∫ t in (2 : ℝ)..((p : ℝ) ^ m),
          Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
            (t * (Real.log t) ^ 2)) +
        (∫ t in ((p : ℝ) ^ m)..x,
          Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
            (t * (Real.log t) ^ 2)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hpm_ge, hpm_le⟩))))
        (hi.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hpm_ge, hpm_le⟩))))).symm
    have hzero : (∫ t in (2 : ℝ)..((p : ℝ) ^ m),
          Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
            (t * (Real.log t) ^ 2)) = 0 := by
      rw [intervalIntegral.integral_of_le hpm_ge, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici, not_le]; exact ht.2), zero_div]
    have htail : (∫ t in ((p : ℝ) ^ m)..x,
          Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
            (t * (Real.log t) ^ 2)) =
        Real.log (p : ℝ) * (1 / Real.log ((p : ℝ) ^ m) - 1 / Real.log x) := by
      have hcongr : (∫ t in ((p : ℝ) ^ m)..x,
            Set.indicator (Set.Ici ((p : ℝ) ^ m)) (fun _ ↦ Real.log (p : ℝ)) t /
              (t * (Real.log t) ^ 2)) =
          ∫ t in ((p : ℝ) ^ m)..x, Real.log (p : ℝ) * (t * (Real.log t) ^ 2)⁻¹ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hpm_le] at ht
        rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht.1), div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul,
        integral_inv_t_log_sq (by linarith : (1 : ℝ) < (p : ℝ) ^ m) hpm_le]
    rw [hsplit, hzero, zero_add, htail, Real.log_pow]
    have hlp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp
  rw [hint_eq, Finset.sum_congr rfl hsingle, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_div]
  have hcard : (P.card : ℝ) * (1 / (m : ℝ)) = primeCounting (x ^ (1 / (m : ℝ))) / (m : ℝ) := by
    unfold primeCounting
    rw [primeCounting_eq_card_filter, hP_def, hM_def]
    ring
  have hsum_theta : ∑ p ∈ P, Real.log (p : ℝ) = Chebyshev.theta (x ^ (1 / (m : ℝ))) := by
    rw [Chebyshev.theta_eq_sum_Icc, hP_def, hM_def]
  rw [hcard, hsum_theta]
  ring

theorem riemannPrimeCounting_stieltjes {x : ℝ} (hx : 2 ≤ x) :
    riemannPrimeCounting x =
      Chebyshev.psi x / Real.log x + ∫ t in (2 : ℝ)..x, Chebyshev.psi t / (t * (Real.log t) ^ 2) := by
  set N := ⌊Real.log x / Real.log 2⌋₊ with hN_def
  rw [riemannPrimeCounting_eq_sum_Icc (by linarith)]
  have hsum_terms : ∑ m ∈ Finset.Icc 1 N, primeCounting (x ^ (1 / (m : ℝ))) / (m : ℝ) =
      (∑ m ∈ Finset.Icc 1 N, Chebyshev.theta (x ^ (1 / (m : ℝ))) / Real.log x) +
      ∑ m ∈ Finset.Icc 1 N,
        ∫ t in (2 : ℝ)..x, Chebyshev.theta (t ^ (1 / (m : ℝ))) / (t * (Real.log t) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact rpow_term_stieltjes hx (Finset.mem_Icc.mp hm).1
  rw [hsum_terms, ← Finset.sum_div, ← Chebyshev.psi_eq_sum_theta (by linarith : (0 : ℝ) ≤ x)]
  congr 1
  rw [← intervalIntegral.integral_finsetSum fun m hm ↦
    intervalIntegrable_theta_rpow_div hx (Finset.mem_Icc.mp hm).1]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx] at ht
  rw [← Finset.sum_div]
  congr 1
  rw [Chebyshev.psi_eq_sum_theta (by linarith [ht.1] : (0 : ℝ) ≤ t)]
  have hle_N : ⌊Real.log t / Real.log 2⌋₊ ≤ N := by
    refine Nat.floor_mono ?_
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [ht.1]) ht.2)
      (Real.log_pos (by norm_num)).le
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hle_N) fun m hm hnot ↦ ?_).symm
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hgt : ⌊Real.log t / Real.log 2⌋₊ < m := by
    by_contra hle; push Not at hle
    exact hnot (Finset.mem_Icc.mpr ⟨hm1, hle⟩)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : Real.log t / Real.log 2 < (m : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
  have hlog : Real.log t < (m : ℝ) * Real.log 2 := (div_lt_iff₀ hl2).mp hlt
  have hrpow : t ^ (1 / (m : ℝ)) < 2 := by
    rw [Real.rpow_def_of_pos (by linarith [ht.1] : (0 : ℝ) < t)]
    have h1 : Real.log t * (1 / (m : ℝ)) < Real.log 2 := by
      rw [mul_one_div, div_lt_iff₀ hm_pos]; linarith
    calc Real.exp (Real.log t * (1 / (m : ℝ))) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr h1
      _ = 2 := Real.exp_log (by norm_num)
  exact Chebyshev.theta_eq_zero_of_lt_two hrpow

theorem riemannPiMinusLi_eq {x : ℝ} (hx : 2 ≤ x) :
    riemannPrimeCounting x - Li x =
      (Chebyshev.psi x - x) / log x + 2 / log 2 +
        ∫ t in (2 : ℝ)..x, (Chebyshev.psi t - t) / (t * (log t) ^ 2) := by
  have hpi := riemannPrimeCounting_stieltjes hx
  have hli := Li_eq hx
  have hint2 : IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ 2) volume 2 x :=
    (continuousOn_inv_log hx 2).intervalIntegrable
  have hcongr : (∫ t in (2 : ℝ)..x, (Chebyshev.psi t - t) / (t * (log t) ^ 2))
      = (∫ t in (2 : ℝ)..x, Chebyshev.psi t / (t * (log t) ^ 2))
        - ∫ t in (2 : ℝ)..x, 1 / (log t) ^ 2 := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_psi_div one_lt_two hx) hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have htne : t ≠ 0 := by linarith [ht.1]
    have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
    field_simp
  rw [hcongr, sub_div, hpi, hli]
  ring

/-- Exact Stieltjes identity for `li x - π*(x)` relative to any basepoint `2 ≤ a ≤ x`. -/
theorem li_sub_riemannPi_eq {a x : ℝ} (ha : 2 ≤ a) (hax : a ≤ x) :
    li x - riemannPrimeCounting x =
      (li a - riemannPrimeCounting a - (a - Chebyshev.psi a) / log a)
        + (x - Chebyshev.psi x) / log x
        + ∫ t in a..x, (t - Chebyshev.psi t) / (t * (log t) ^ 2) := by
  have hx : 2 ≤ x := ha.trans hax
  have h1 := riemannPiMinusLi_eq hx
  have h2 := riemannPiMinusLi_eq ha
  have hsplit := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_psi_sub_div one_lt_two hx) (intervalIntegrable_psi_sub_div one_lt_two ha)
  have hneg : (∫ t in a..x, (t - Chebyshev.psi t) / (t * (log t) ^ 2))
      = -(∫ t in a..x, (Chebyshev.psi t - t) / (t * (log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  have hx_neg : (x - Chebyshev.psi x) / log x = -((Chebyshev.psi x - x) / log x) := by ring
  have ha_neg : (a - Chebyshev.psi a) / log a = -((Chebyshev.psi a - a) / log a) := by ring
  rw [li_eq_li2_add_Li hx, li_eq_li2_add_Li ha, hneg, hx_neg, ha_neg]
  linarith

/-! ### Elementary antiderivative `G₃` on `[e¹⁶, ∞)` -/

noncomputable def G3 (t : ℝ) : ℝ :=
  2 * Real.sqrt t / (Real.log t) ^ 2 * (1 + 4 / Real.log t + 48 / (Real.log t) ^ 2)

theorem contOn_inv_sqrt_log_sq {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / (Real.sqrt t * (Real.log t) ^ 2)) (uIcc a b) := by
  rw [uIcc_of_le hab]
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hne : Real.sqrt t * (Real.log t) ^ 2 ≠ 0 := by positivity
  exact (continuousAt_const.div ((Real.continuous_sqrt.continuousAt).mul
    ((continuousAt_log (by linarith)).pow 2)) hne).continuousWithinAt

theorem hasDerivAt_G3 {t : ℝ} (ht : 1 < t) :
    HasDerivAt G3
      (1 / (Real.sqrt t * (Real.log t) ^ 2) *
        (1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3)) t := by
  have ht0 : 0 < t := by linarith
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsq_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hG_eq : G3 = fun s : ℝ =>
      2 * Real.sqrt s * (Real.log s)⁻¹ ^ 2
        + 8 * Real.sqrt s * (Real.log s)⁻¹ ^ 3
        + 96 * Real.sqrt s * (Real.log s)⁻¹ ^ 4 := by
    ext s; unfold G3; ring
  rw [hG_eq]
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
    simpa [one_div] using Real.hasDerivAt_sqrt ht0.ne'
  have hd_invlog : HasDerivAt (fun s : ℝ => (Real.log s)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
    have h := (Real.hasDerivAt_log ht0.ne').inv hlog
    refine h.congr_deriv ?_
    field_simp
  have hterm : ∀ (c : ℝ) (k : ℕ),
      HasDerivAt (fun s : ℝ => c * Real.sqrt s * (Real.log s)⁻¹ ^ k)
        (c * (1 / (2 * Real.sqrt t)) * (Real.log t)⁻¹ ^ k +
          c * Real.sqrt t * ((k : ℝ) * (Real.log t)⁻¹ ^ (k - 1) * (-(t * Real.log t ^ 2)⁻¹))) t := by
    intro c k
    exact (hd_sqrt.const_mul c).mul (hd_invlog.pow k)
  have h2 := hterm 2 2
  have h8 := hterm 8 3
  have h96 := hterm 96 4
  refine ((h2.add h8).add h96).congr_deriv ?_
  norm_num
  have htne : t ≠ 0 := ht0.ne'
  generalize hL_eq : Real.log t = L at hlog ⊢
  have hkey : t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht0.le).symm
  generalize hs_eq : Real.sqrt t = s at hsq hkey ⊢
  field_simp [hsq, hlog, htne]
  rw [hkey]
  ring

theorem integral_inv_sqrt_log_sq_le_G3 {x : ℝ} (hx : Real.exp 16 ≤ x) :
    ∫ t in (Real.exp 16)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2) ≤ G3 x - G3 (Real.exp 16) := by
  have he16_gt1 : (1 : ℝ) < Real.exp 16 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  have hFTC : ∫ t in (Real.exp 16)..x,
      1 / (Real.sqrt t * (Real.log t) ^ 2) *
        (1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3) = G3 x - G3 (Real.exp 16) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · rw [uIcc_of_le hx] at ht
      exact hasDerivAt_G3 (lt_of_lt_of_le he16_gt1 ht.1)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx]
      refine (contOn_inv_sqrt_log_sq he16_gt1 hx).mono (by rw [uIcc_of_le hx]) |>.mul ?_
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le he16_gt1 ht.1
      have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hc1 : ContinuousAt (fun s : ℝ => 1 + 24 / (Real.log s) ^ 2) t :=
        continuousAt_const.add (continuousAt_const.div ((continuousAt_log (by linarith)).pow 2)
          (pow_ne_zero 2 hlog))
      have hc2 : ContinuousAt (fun s : ℝ => 384 / (Real.log s) ^ 3) t :=
        continuousAt_const.div ((continuousAt_log (by linarith)).pow 3) (pow_ne_zero 3 hlog)
      exact (hc1.sub hc2).continuousWithinAt
  rw [← hFTC]
  refine intervalIntegral.integral_mono_on hx (contOn_inv_sqrt_log_sq he16_gt1 hx).intervalIntegrable ?_
    fun t ht ↦ ?_
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx]
    refine (contOn_inv_sqrt_log_sq he16_gt1 hx).mono (by rw [uIcc_of_le hx]) |>.mul ?_
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le he16_gt1 ht.1
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hc1 : ContinuousAt (fun s : ℝ => 1 + 24 / (Real.log s) ^ 2) t :=
      continuousAt_const.add (continuousAt_const.div ((continuousAt_log (by linarith)).pow 2)
        (pow_ne_zero 2 hlog))
    have hc2 : ContinuousAt (fun s : ℝ => 384 / (Real.log s) ^ 3) t :=
      continuousAt_const.div ((continuousAt_log (by linarith)).pow 3) (pow_ne_zero 3 hlog)
    exact (hc1.sub hc2).continuousWithinAt
  · have hlog16 : (16 : ℝ) ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos 16) ht.1
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log t := by linarith
    have hfac : (1 : ℝ) ≤ 1 + 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3 := by
      have hdiff : 24 / (Real.log t) ^ 2 - 384 / (Real.log t) ^ 3 =
          24 * (Real.log t - 16) / (Real.log t) ^ 3 := by
        field_simp; ring
      have hnn : 0 ≤ 24 * (Real.log t - 16) / (Real.log t) ^ 3 :=
        div_nonneg (by linarith) (pow_nonneg hlog_pos.le 3)
      linarith
    have hbase : 0 ≤ 1 / (Real.sqrt t * (Real.log t) ^ 2) := by positivity
    nlinarith

end ButheTheorem2RiemannPiSol
