/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenzhuo Zhao
-/
import Hiary.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weyl's A-process and weighted shift-sum bounds

Provides Weyl's A-process (`weyl_A_process`) and the two weighted `h`-sum bounds
(`sum_one_sub_div_mul_rpow_le` and `sum_one_sub_div_mul_neg_rpow_le`) used in
the dyadic Weyl–van der Corput block estimate (`Hiary/WeylBlock.lean`).
-/

namespace Hiary

open Complex Real
open scoped BigOperators

lemma norm_sum_cexp_le_card {α : Type*} (s : Finset α) (g : α → ℝ) :
    ‖∑ n ∈ s, Complex.exp (2 * π * I * g n)‖ ≤ (s.card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ n ∈ s, ‖Complex.exp (2 * π * I * g n)‖ = ∑ _ ∈ s, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show (2 : ℂ) * π * I * (g n : ℂ) = ((2 * π * g n : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma complex_norm_sq_eq_mul_conj_re (w : ℂ) :
    ‖w‖ ^ 2 = (w * starRingEnd ℂ w).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma real_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have h2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma sum_offdiag_eq {H : ℕ} (c : ℕ → ℕ → ℝ) :
    ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H with h₁ < h₂, c h₁ h₂ =
      ∑ h ∈ Finset.Icc 1 (H - 1), ∑ h₁ ∈ Finset.Icc 1 (H - h), c h₁ (h₁ + h) := by
  let H_range : Finset ℕ := Finset.Icc 1 H
  have hL1 : ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range with h₁ < h₂, c h₁ h₂ =
      ∑ p ∈ (H_range ×ˢ H_range).filter (fun p => p.1 < p.2), c p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_filter]
  have hR1 : ∑ h ∈ Finset.Icc 1 (H - 1), ∑ h₁ ∈ Finset.Icc 1 (H - h), c h₁ (h₁ + h) =
      ∑ q ∈ (Finset.Icc 1 (H - 1)).sigma (fun h => Finset.Icc 1 (H - h)),
        c q.2 (q.2 + q.1) :=
    (Finset.sum_sigma (Finset.Icc 1 (H - 1)) (fun h => Finset.Icc 1 (H - h))
      (fun q => c q.2 (q.2 + q.1))).symm
  rw [hL1, hR1]
  symm
  refine Finset.sum_bij (fun q _ => (q.2, q.2 + q.1)) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hq.2.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have ha : a₁ = a₂ := by omega
    have hb : b₁ = b₂ := by omega
    subst ha; subst hb; rfl
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    refine ⟨⟨p.2 - p.1, p.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨hp.1.1.1, by omega⟩⟩
    · dsimp only
      exact Prod.ext rfl (by omega)
  · intro _ _; rfl

/-! ### Weyl A-process -/

/-- Weyl's A-process / van der Corput differencing lemma for exponential sums. -/
theorem weyl_A_process (f : ℝ → ℝ) (N L H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)‖ ^ 2 ≤
      ((L + H : ℝ) / H) *
        ((L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
          (1 - (h : ℝ) / H) *
            ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
              Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hcoeff_nonneg : ∀ h ∈ Finset.Icc 1 (H - 1), 0 ≤ 1 - (h : ℝ) / H := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
    linarith [div_le_one_of_le₀ hh_le hH_pos.le]
  have hsum_nonneg : 0 ≤ ∑ h ∈ Finset.Icc 1 (H - 1),
      (1 - (h : ℝ) / H) *
        ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
          Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ :=
    Finset.sum_nonneg fun h hh => mul_nonneg (hcoeff_nonneg h hh) (norm_nonneg _)
  by_cases hL : L = 0
  · subst hL
    have hempty : Finset.Icc (N + 1) (N + 0) = ∅ := by
      ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty, norm_zero, zero_pow (by norm_num)]
    positivity
  · have hL_pos : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr hL
    let K_range : Finset ℤ := Finset.Icc ((N + 1 : ℕ) : ℤ) ((N + L : ℕ) : ℤ)
    let H_range : Finset ℕ := Finset.Icc 1 H
    let M_range : Finset ℤ := Finset.Icc ((N + 2 : ℕ) : ℤ) ((N + L + H : ℕ) : ℤ)
    let z : ℤ → ℂ := fun k =>
      if k ∈ K_range then Complex.exp (2 * π * I * f (k : ℝ)) else 0
    let A : ℤ → ℂ := fun m => ∑ h ∈ H_range, z (m - (h : ℤ))
    let S : ℂ := ∑ n ∈ Finset.Icc (N + 1) (N + L), Complex.exp (2 * π * I * f n)
    have hsum_z_K : ∑ k ∈ K_range, z k = S := by
      calc ∑ k ∈ K_range, z k
          = ∑ k ∈ K_range, Complex.exp (2 * π * I * f (k : ℝ)) := by
              refine Finset.sum_congr rfl fun k hk => ite_eq_left hk
        _ = S := by
              dsimp [K_range, S]
              exact sum_Icc_int_eq_nat (N + 1) (N + L)
                (fun k => Complex.exp (2 * π * I * f (k : ℝ)))
    have h_shift_sum : ∀ h ∈ H_range, ∑ m ∈ M_range, z (m - (h : ℤ)) = S := by
      intro h hh
      rw [Finset.mem_Icc] at hh
      let M_h : Finset ℤ := M_range.filter (fun m => m - (h : ℤ) ∈ K_range)
      have hfilt : ∑ m ∈ M_range, z (m - (h : ℤ)) = ∑ m ∈ M_h, z (m - (h : ℤ)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro m _ hm_not
        have hnotK : m - (h : ℤ) ∉ K_range := fun hK =>
          hm_not (Finset.mem_filter.2 ⟨‹_›, hK⟩)
        exact ite_eq_right hnotK
      rw [hfilt, ← hsum_z_K]
      refine Finset.sum_bij (fun m _ => m - (h : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm
        exact (Finset.mem_filter.1 hm).2
      · intro m₁ _ m₂ _ heq
        omega
      · intro k hk
        refine ⟨k + (h : ℤ), Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_Icc] at hk ⊢
          omega
        · rw [add_sub_cancel_right]
          exact hk
        · omega
      · intro _ _; rfl
    have hHS : (H : ℂ) * S = ∑ m ∈ M_range, A m := by
      calc (H : ℂ) * S
          = ∑ h ∈ H_range, S := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              exact_mod_cast (by dsimp [H_range]; rw [Nat.card_Icc]; omega : H = H_range.card)
        _ = ∑ h ∈ H_range, ∑ m ∈ M_range, z (m - (h : ℤ)) :=
              Finset.sum_congr rfl fun h hh => (h_shift_sum h hh).symm
        _ = ∑ m ∈ M_range, ∑ h ∈ H_range, z (m - (h : ℤ)) := Finset.sum_comm
    have hCS : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (L + H : ℝ) * ∑ m ∈ M_range, ‖A m‖ ^ 2 := by
      have h1 : (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖(H : ℂ) * S‖ ^ 2 := by
        rw [norm_mul, Complex.norm_natCast]
        ring
      have h2 : ‖∑ m ∈ M_range, A m‖ ^ 2 ≤ (∑ m ∈ M_range, (1 : ℝ) * ‖A m‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [one_mul] using norm_sum_le M_range A
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq M_range (fun _ => (1 : ℝ)) (fun m => ‖A m‖)
      have hcard : ∑ _ ∈ M_range, (1 : ℝ) ^ 2 ≤ (L + H : ℝ) := by
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcZ : (M_range.card : ℤ) = (L : ℤ) + (H : ℤ) - 1 := by
          dsimp [M_range]
          rw [Int.card_Icc]
          omega
        have hcR : (M_range.card : ℝ) = (L : ℝ) + (H : ℝ) - 1 := by exact_mod_cast hcZ
        linarith
      have hAm_nonneg : 0 ≤ ∑ m ∈ M_range, ‖A m‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [h1, hHS]
      exact h2.trans (h3.trans (mul_le_mul_of_nonneg_right hcard hAm_nonneg))
    let c : ℕ → ℕ → ℝ := fun h₁ h₂ =>
      ∑ m ∈ M_range, (z (m - (h₁ : ℤ)) * starRingEnd ℂ (z (m - (h₂ : ℤ)))).re
    have hexpand : ∑ m ∈ M_range, ‖A m‖ ^ 2 =
        ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range, c h₁ h₂ := by
      have h_each : ∀ m ∈ M_range, ‖A m‖ ^ 2 =
          ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range,
            (z (m - (h₁ : ℤ)) * starRingEnd ℂ (z (m - (h₂ : ℤ)))).re := by
        intro m _
        rw [complex_norm_sq_eq_mul_conj_re]
        dsimp [A]
        rw [map_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
    have hc_symm : ∀ h₁ h₂, c h₁ h₂ = c h₂ h₁ := by
      intro h₁ h₂
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Complex.conj_re (z (m - (h₁ : ℤ)) * starRingEnd ℂ (z (m - (h₂ : ℤ))))]
      simp only [map_mul, starRingEnd_self_apply, mul_comm]
    have hsplit : ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range, c h₁ h₂ =
        (∑ h₁ ∈ H_range, c h₁ h₁) +
          2 * ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range with h₁ < h₂, c h₁ h₂ := by
      have h_row : ∀ h₁ ∈ H_range, ∑ h₂ ∈ H_range, c h₁ h₂ =
          c h₁ h₁ + (∑ h₂ ∈ H_range with h₁ < h₂, c h₁ h₂) +
            (∑ h₂ ∈ H_range with h₂ < h₁, c h₁ h₂) := by
        intro h₁ hh₁
        have h1 := (Finset.sum_filter_add_sum_filter_not H_range (fun h₂ => h₂ = h₁)
          (fun h₂ => c h₁ h₂)).symm
        have heq_part : ∑ h₂ ∈ H_range with h₂ = h₁, c h₁ h₂ = c h₁ h₁ := by
          have hfilt : H_range.filter (fun h₂ => h₂ = h₁) = {h₁} := by
            ext h₂; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hh₁, h⟩⟩
          rw [hfilt, Finset.sum_singleton]
        have h2 := (Finset.sum_filter_add_sum_filter_not
          (H_range.filter (fun h₂ => ¬(h₂ = h₁))) (fun h₂ => h₁ < h₂)
          (fun h₂ => c h₁ h₂)).symm
        have hlt_filt : (H_range.filter (fun h₂ => ¬(h₂ = h₁))).filter (fun h₂ => h₁ < h₂) =
            H_range.filter (fun h₂ => h₁ < h₂) := by
          ext h₂; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
        have hgt_filt : (H_range.filter (fun h₂ => ¬(h₂ = h₁))).filter (fun h₂ => ¬(h₁ < h₂)) =
            H_range.filter (fun h₂ => h₂ < h₁) := by
          ext h₂; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
        rw [h1, heq_part, h2, hlt_filt, hgt_filt]
        ring
      rw [Finset.sum_congr rfl h_row, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hlow_eq : ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range with h₂ < h₁, c h₁ h₂ =
          ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range with h₁ < h₂, c h₁ h₂ := by
        have h_swap : ∀ h₁ h₂, (if h₂ < h₁ then c h₁ h₂ else 0) =
            if h₂ < h₁ then c h₂ h₁ else 0 := fun h₁ h₂ => by
          split_ifs <;> simp [hc_symm]
        simp_rw [Finset.sum_filter]
        calc ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range, (if h₂ < h₁ then c h₁ h₂ else 0)
            = ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range, (if h₂ < h₁ then c h₂ h₁ else 0) :=
                Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => h_swap h₁ h₂
          _ = ∑ h₂ ∈ H_range, ∑ h₁ ∈ H_range, (if h₂ < h₁ then c h₂ h₁ else 0) :=
                Finset.sum_comm
      rw [hlow_eq]
      ring
    have hdiag : ∑ h₁ ∈ H_range, c h₁ h₁ = (H : ℝ) * (L : ℝ) := by
      have h_each : ∀ h₁ ∈ H_range, c h₁ h₁ = (L : ℝ) := by
        intro h₁ hh₁
        rw [Finset.mem_Icc] at hh₁
        have hc_eq : c h₁ h₁ = ∑ m ∈ M_range, ‖z (m - (h₁ : ℤ))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun m _ => (complex_norm_sq_eq_mul_conj_re _).symm
        rw [hc_eq]
        let M_h : Finset ℤ := M_range.filter (fun m => m - (h₁ : ℤ) ∈ K_range)
        have hfilt : ∑ m ∈ M_range, ‖z (m - (h₁ : ℤ))‖ ^ 2 =
            ∑ m ∈ M_h, ‖z (m - (h₁ : ℤ))‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro m _ hm_not
          have hnotK : m - (h₁ : ℤ) ∉ K_range := fun hK =>
            hm_not (Finset.mem_filter.2 ⟨‹_›, hK⟩)
          dsimp [z]
          rw [ite_eq_right hnotK, norm_zero, zero_pow (by norm_num)]
        have hbij : ∑ m ∈ M_h, ‖z (m - (h₁ : ℤ))‖ ^ 2 = ∑ _ ∈ K_range, (1 : ℝ) := by
          refine Finset.sum_bij (fun m _ => m - (h₁ : ℤ)) ?_ ?_ ?_ ?_
          · intro m hm; exact (Finset.mem_filter.1 hm).2
          · intro m₁ _ m₂ _ heq; omega
          · intro k hk
            refine ⟨k + (h₁ : ℤ), Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
            · rw [Finset.mem_Icc] at hk ⊢; omega
            · rw [add_sub_cancel_right]; exact hk
            · omega
          · intro m hm
            have hk : m - (h₁ : ℤ) ∈ K_range := (Finset.mem_filter.1 hm).2
            dsimp [z]
            rw [ite_eq_left hk]
            have hnorm : ‖Complex.exp (2 * π * I * f ((m - (h₁ : ℤ) : ℤ) : ℝ))‖ = 1 := by
              rw [show (2 : ℂ) * π * I * (f ((m - (h₁ : ℤ) : ℤ) : ℝ) : ℂ) =
                ((2 * π * f ((m - (h₁ : ℤ) : ℤ) : ℝ) : ℝ) : ℂ) * I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [hnorm, one_pow]
        rw [hfilt, hbij, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcardK : (K_range.card : ℤ) = (L : ℤ) := by
          dsimp [K_range]; rw [Int.card_Icc]; omega
        exact_mod_cast hcardK
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast (by dsimp [H_range]; rw [Nat.card_Icc]; omega : H_range.card = H)
    have h_offdiag_sum :
        ∑ h₁ ∈ H_range, ∑ h₂ ∈ H_range with h₁ < h₂, c h₁ h₂ =
          ∑ h ∈ Finset.Icc 1 (H - 1), ∑ h₁ ∈ Finset.Icc 1 (H - h), c h₁ (h₁ + h) :=
      sum_offdiag_eq c
    have h_offdiag_bd : ∀ h ∈ Finset.Icc 1 (H - 1), ∀ h₁ ∈ Finset.Icc 1 (H - h),
        c h₁ (h₁ + h) ≤
          ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
            Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ := by
      intro h hh h₁ hh₁
      rw [Finset.mem_Icc] at hh hh₁
      have hre_le : c h₁ (h₁ + h) ≤
          ‖∑ m ∈ M_range, z (m - (h₁ : ℤ)) * starRingEnd ℂ (z (m - ((h₁ + h : ℕ) : ℤ)))‖ := by
        dsimp [c]
        rw [← Complex.re_sum]
        exact Complex.re_le_norm _
      refine hre_le.trans_eq ?_
      congr 1
      let M_good : Finset ℤ := M_range.filter
        (fun m => m - (h₁ : ℤ) ∈ K_range ∧ m - ((h₁ + h : ℕ) : ℤ) ∈ K_range)
      have hfilt :
          ∑ m ∈ M_range, z (m - (h₁ : ℤ)) * starRingEnd ℂ (z (m - ((h₁ + h : ℕ) : ℤ))) =
          ∑ m ∈ M_good, z (m - (h₁ : ℤ)) * starRingEnd ℂ (z (m - ((h₁ + h : ℕ) : ℤ))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro m hm_M hm_not
        have hnot : ¬(m - (h₁ : ℤ) ∈ K_range ∧ m - ((h₁ + h : ℕ) : ℤ) ∈ K_range) :=
          fun hc => hm_not (Finset.mem_filter.2 ⟨hm_M, hc⟩)
        rw [not_and_or] at hnot
        rcases hnot with h1 | h2
        · dsimp only [z]; rw [ite_eq_right h1, zero_mul]
        · dsimp only [z]; rw [ite_eq_right h2, map_zero, mul_zero]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun n _ => (n : ℤ) + ((h₁ + h : ℕ) : ℤ)) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Icc] at hn
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro n₁ _ n₂ _ heq; omega
      · intro m hm
        rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc] at hm
        refine ⟨(m - ((h₁ + h : ℕ) : ℤ)).toNat, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
        · omega
        · omega
        · omega
      · intro n hn
        rw [Finset.mem_Icc] at hn
        have hm1 : ((n : ℤ) + ((h₁ + h : ℕ) : ℤ)) - (h₁ : ℤ) ∈ K_range := by
          rw [Finset.mem_Icc]; omega
        have hm2 : ((n : ℤ) + ((h₁ + h : ℕ) : ℤ)) - ((h₁ + h : ℕ) : ℤ) ∈ K_range := by
          rw [Finset.mem_Icc]; omega
        dsimp only [z]
        rw [ite_eq_left hm1, ite_eq_left hm2]
        have heq1 : ((((n : ℤ) + ((h₁ + h : ℕ) : ℤ)) - (h₁ : ℤ) : ℤ) : ℝ) =
            ((n + h : ℕ) : ℝ) := by
          push_cast; ring
        have heq2 : ((((n : ℤ) + ((h₁ + h : ℕ) : ℤ)) - ((h₁ + h : ℕ) : ℤ) : ℤ) : ℝ) =
            (n : ℝ) := by
          push_cast; ring
        rw [heq1, heq2, ← Complex.exp_conj]
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
    have h_inner_sum_bd :
        ∑ h ∈ Finset.Icc 1 (H - 1), ∑ h₁ ∈ Finset.Icc 1 (H - h), c h₁ (h₁ + h) ≤
          ∑ h ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (h : ℝ)) *
            ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
              Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ := by
      refine Finset.sum_le_sum fun h hh => ?_
      have h1 := Finset.sum_le_sum fun h₁ hh₁ => h_offdiag_bd h hh h₁ hh₁
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      rw [Finset.mem_Icc] at hh
      have hc_eq : ((Finset.Icc 1 (H - h)).card : ℝ) = (H : ℝ) - (h : ℝ) := by
        rw [Nat.card_Icc]
        have hsub : H - h + 1 - 1 = H - h := by omega
        rw [hsub, Nat.cast_sub (by omega)]
      rwa [hc_eq] at h1
    have h_comb :
        (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
          (L + H : ℝ) * ((H : ℝ) * (L : ℝ) +
            2 * ∑ h ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (h : ℝ)) *
              ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖) := by
      refine hCS.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hexpand, hsplit, hdiag, h_offdiag_sum]
      linarith
    have h_div_H :
        (H : ℝ) * (L : ℝ) +
            2 * ∑ h ∈ Finset.Icc 1 (H - 1), ((H : ℝ) - (h : ℝ)) *
              ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖ =
          (H : ℝ) * ((L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (H - 1),
            (1 - (h : ℝ) / H) *
              ‖∑ n ∈ Finset.Icc (N + 1) (N + L - h),
                Complex.exp (2 * π * I * (f ((n + h : ℕ) : ℝ) - f (n : ℝ)))‖) := by
      rw [mul_add, mul_left_comm (H : ℝ) 2 _]
      congr 1
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 : (H : ℝ) - (h : ℝ) = (H : ℝ) * (1 - (h : ℝ) / H) := by
        field_simp [hH_pos.ne']
      rw [h1]; ring
    rw [h_div_H] at h_comb
    have hH_sq_pos : 0 < (H : ℝ) ^ 2 := by positivity
    rw [← le_div_iff₀' hH_sq_pos] at h_comb
    refine h_comb.trans_eq ?_
    field_simp [hH_pos.ne']

/-! ### Elementary `h`-sum inequalities -/

lemma sum_one_sub_div_mul_rpow_le {H : ℕ} (hH : 1 ≤ H) {p : ℝ} (hp : 0 ≤ p) :
    2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ p ≤ (H : ℝ) ^ (1 + p) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have h1 : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ p ≤
      (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H)) * (H : ℝ) ^ p := by
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => ?_) (by norm_num)
    rw [Finset.mem_Icc] at hh
    have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : h ≤ H)
    have hcoeff : 0 ≤ 1 - (h : ℝ) / H := by linarith [div_le_one_of_le₀ hh_le hH_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hh_le hp) hcoeff
  have h_sum_eq : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) = (H : ℝ) - 1 := by
    have hreflect : ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) =
        ∑ h ∈ Finset.Icc 1 (H - 1), ((h : ℝ) / H) := by
      refine Finset.sum_bij (fun h _ => H - h) ?_ ?_ ?_ ?_
      · intro h hh; rw [Finset.mem_Icc] at hh ⊢; omega
      · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Icc] at hh₁ hh₂; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨H - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro h hh
        rw [Finset.mem_Icc] at hh
        rw [Nat.cast_sub (by omega : h ≤ H)]
        field_simp [hH_pos.ne']
    have hadd : 2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) =
        ∑ h ∈ Finset.Icc 1 (H - 1), ((1 - (h : ℝ) / H) + (h : ℝ) / H) := by
      rw [two_mul]
      conv_lhs => rhs; rw [hreflect]
      rw [Finset.sum_add_distrib]
    rw [hadd]
    have hconst : ∑ h ∈ Finset.Icc 1 (H - 1), ((1 - (h : ℝ) / H) + (h : ℝ) / H) =
        ∑ _ ∈ Finset.Icc 1 (H - 1), (1 : ℝ) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    have hsub : H - 1 + 1 - 1 = H - 1 := by omega
    rw [hsub, Nat.cast_sub hH, Nat.cast_one]
  have h2 : (2 * ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H)) * (H : ℝ) ^ p ≤
      (H : ℝ) * (H : ℝ) ^ p := by
    rw [h_sum_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hH_pos.le p)
  have hpow : (H : ℝ) * (H : ℝ) ^ p = (H : ℝ) ^ (1 + p) := by
    rw [Real.rpow_add hH_pos, Real.rpow_one]
  exact h1.trans (h2.trans_eq hpow)

private lemma abel_sum_Icc_weight (M : ℕ) (a : ℕ → ℝ) :
    ∑ h ∈ Finset.Icc 1 M, ((M + 1 - h : ℕ) : ℝ) * a h =
      ∑ m ∈ Finset.Icc 1 M, ∑ h ∈ Finset.Icc 1 m, a h := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit1 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext h; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp [Finset.mem_Icc]
    rw [hsplit1, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have h_each : ∑ h ∈ Finset.Icc 1 M, ((M + 1 + 1 - h : ℕ) : ℝ) * a h =
        (∑ h ∈ Finset.Icc 1 M, ((M + 1 - h : ℕ) : ℝ) * a h) +
          ∑ h ∈ Finset.Icc 1 M, a h := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      have hcast : ((M + 1 + 1 - h : ℕ) : ℝ) = ((M + 1 - h : ℕ) : ℝ) + 1 := by
        have : M + 1 + 1 - h = (M + 1 - h) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [hcast]
      ring
    have hlast : ((M + 1 + 1 - (M + 1) : ℕ) : ℝ) * a (M + 1) = a (M + 1) := by
      have : M + 1 + 1 - (M + 1) = 1 := by omega
      rw [this, Nat.cast_one, one_mul]
    rw [h_each, hlast, ih, hsplit1, Finset.sum_insert hnot]
    ring

private lemma sum_inv_rpow_le {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ h ∈ Finset.Icc 1 m, (h : ℝ) ^ (-p) ≤ (m : ℝ) ^ (1 - p) / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hstep : ∀ h ∈ Finset.Icc 1 m,
      (h : ℝ) ^ (-p) ≤
        ((h : ℝ) ^ (1 - p) - ((h - 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    by_cases hh1 : h = 1
    · subst hh1
      simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow h1p.ne', sub_zero]
      exact le_div_self (by norm_num) h1p (by linarith)
    · have hh2 : 2 ≤ h := by omega
      let g : ℝ → ℝ := fun x => x ^ (1 - p)
      have ha_pos : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < h - 1)
      have hab : ((h - 1 : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : h - 1 < h)
      have hcont : ContinuousOn g (Set.Icc ((h - 1 : ℕ) : ℝ) (h : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx => ?_
        exact Or.inl (lt_of_lt_of_le ha_pos hx.1).ne'
      have hderiv : ∀ z ∈ Set.Ioo ((h - 1 : ℕ) : ℝ) (h : ℝ),
          HasDerivAt g ((1 - p) * z ^ (-p)) z := by
        intro z hz
        have hz_pos : 0 < z := ha_pos.trans hz.1
        have hd := Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hz_pos.ne')
        simpa [g, show (1 - p) - 1 = -p by ring] using hd
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun z => (1 - p) * z ^ (-p)) hab hcont hderiv
      have hden : (h : ℝ) - ((h - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]; ring
      rw [hden, div_one] at hc_eq
      have hc_pos : 0 < c := ha_pos.trans hc_mem.1
      have hc_le : c ≤ (h : ℝ) := hc_mem.2.le
      have hrpow_le : (h : ℝ) ^ (-p) ≤ c ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc_le (by linarith)
      rw [le_div_iff₀ h1p]
      calc (h : ℝ) ^ (-p) * (1 - p)
          ≤ c ^ (-p) * (1 - p) := mul_le_mul_of_nonneg_right hrpow_le h1p.le
        _ = (1 - p) * c ^ (-p) := by ring
        _ = (h : ℝ) ^ (1 - p) - ((h - 1 : ℕ) : ℝ) ^ (1 - p) := hc_eq
  have hsum := Finset.sum_le_sum hstep
  have htel : ∑ h ∈ Finset.Icc 1 m,
        ((h : ℝ) ^ (1 - p) - ((h - 1 : ℕ) : ℝ) ^ (1 - p)) / (1 - p) =
      (m : ℝ) ^ (1 - p) / (1 - p) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    by_cases hm0 : m = 0
    · subst hm0
      simp [Real.zero_rpow h1p.ne']
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have h_sub := sum_Icc_sub_succ_nat (fun k : ℕ => ((k - 1 : ℕ) : ℝ) ^ (1 - p))
        (a := 1) (b := m) (by omega)
      have hneg : ∑ h ∈ Finset.Icc 1 m,
            ((h : ℝ) ^ (1 - p) - ((h - 1 : ℕ) : ℝ) ^ (1 - p)) =
          -(∑ h ∈ Finset.Icc 1 m,
            (((h - 1 : ℕ) : ℝ) ^ (1 - p) - ((h + 1 - 1 : ℕ) : ℝ) ^ (1 - p))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Nat.add_sub_cancel]
        ring
      rw [hneg]
      have heq0 : ∑ h ∈ Finset.Icc 1 m,
            (((h - 1 : ℕ) : ℝ) ^ (1 - p) - ((h + 1 - 1 : ℕ) : ℝ) ^ (1 - p)) =
          (((1 - 1 : ℕ) : ℝ) ^ (1 - p) - ((m + 1 - 1 : ℕ) : ℝ) ^ (1 - p)) := by
        simpa [Nat.add_sub_cancel] using h_sub
      rw [heq0]
      simp only [Nat.sub_self, Nat.cast_zero, Real.zero_rpow h1p.ne', Nat.add_sub_cancel]
      ring
  exact hsum.trans_eq htel

private lemma sum_pos_rpow_le {H : ℕ} (hH : 1 ≤ H) {p : ℝ} (hp1 : p < 1) :
    ∑ m ∈ Finset.Icc 1 (H - 1), (m : ℝ) ^ (1 - p) ≤ (H : ℝ) ^ (2 - p) / (2 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  have hstep : ∀ m ∈ Finset.Icc 1 (H - 1),
      (m : ℝ) ^ (1 - p) ≤
        (((m + 1 : ℕ) : ℝ) ^ (2 - p) - (m : ℝ) ^ (2 - p)) / (2 - p) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    let g : ℝ → ℝ := fun x => x ^ (2 - p)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1 : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < m + 1)
    have hcont : ContinuousOn g (Set.Icc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun x hx => ?_
      exact Or.inl (lt_of_lt_of_le hm_pos hx.1).ne'
    have hderiv : ∀ z ∈ Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ),
        HasDerivAt g ((2 - p) * z ^ (1 - p)) z := by
      intro z hz
      have hz_pos : 0 < z := hm_pos.trans hz.1
      have hd := Real.hasDerivAt_rpow_const (p := 2 - p) (Or.inl hz_pos.ne')
      simpa [g, show (2 - p) - 1 = 1 - p by ring] using hd
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun z => (2 - p) * z ^ (1 - p)) hm1 hcont hderiv
    have hden : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hc_eq
    have hrpow_le : (m : ℝ) ^ (1 - p) ≤ c ^ (1 - p) :=
      Real.rpow_le_rpow hm_pos.le hc_mem.1.le h1p.le
    rw [le_div_iff₀ h2p]
    calc (m : ℝ) ^ (1 - p) * (2 - p)
        ≤ c ^ (1 - p) * (2 - p) := mul_le_mul_of_nonneg_right hrpow_le h2p.le
      _ = (2 - p) * c ^ (1 - p) := by ring
      _ = ((m + 1 : ℕ) : ℝ) ^ (2 - p) - (m : ℝ) ^ (2 - p) := hc_eq
  have hsum := Finset.sum_le_sum hstep
  by_cases hH1 : H = 1
  · subst hH1
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1),
      Finset.sum_empty, Nat.cast_one, Real.one_rpow]
    positivity
  · have hH2 : 1 ≤ H - 1 := by omega
    have htel : ∑ m ∈ Finset.Icc 1 (H - 1),
          (((m + 1 : ℕ) : ℝ) ^ (2 - p) - (m : ℝ) ^ (2 - p)) / (2 - p) =
        ((H : ℝ) ^ (2 - p) - 1) / (2 - p) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      congr 1
      have h_sub := sum_Icc_sub_succ_nat (fun k : ℕ => (k : ℝ) ^ (2 - p))
        (a := 1) (b := H - 1) (by omega)
      have hneg : ∑ m ∈ Finset.Icc 1 (H - 1),
            (((m + 1 : ℕ) : ℝ) ^ (2 - p) - (m : ℝ) ^ (2 - p)) =
          -(∑ m ∈ Finset.Icc 1 (H - 1),
            ((m : ℝ) ^ (2 - p) - ((m + 1 : ℕ) : ℝ) ^ (2 - p))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, h_sub]
      have hH_eq : H - 1 + 1 = H := by omega
      rw [hH_eq, Nat.cast_one, Real.one_rpow]
      ring
    have hle : ((H : ℝ) ^ (2 - p) - 1) / (2 - p) ≤ (H : ℝ) ^ (2 - p) / (2 - p) :=
      div_le_div_of_nonneg_right (by linarith) h2p.le
    exact hsum.trans (htel.le.trans hle)

lemma sum_one_sub_div_mul_neg_rpow_le {H : ℕ} (hH : 1 ≤ H) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (-p) ≤
      (H : ℝ) ^ (1 - p) / ((1 - p) * (2 - p)) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h2p : 0 < 2 - p := by linarith
  by_cases hH1 : H = 1
  · subst hH1
    simp only [Nat.sub_self]
    have hempty : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hH2 : 2 ≤ H := by omega
    have hrew : ∑ h ∈ Finset.Icc 1 (H - 1), (1 - (h : ℝ) / H) * (h : ℝ) ^ (-p) =
        (∑ h ∈ Finset.Icc 1 (H - 1), ((H - 1 + 1 - h : ℕ) : ℝ) * (h : ℝ) ^ (-p)) / (H : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_Icc] at hh
      have h1 : H - 1 + 1 - h = H - h := by omega
      rw [h1, Nat.cast_sub (by omega : h ≤ H)]
      field_simp [hH_pos.ne']
    rw [hrew, abel_sum_Icc_weight (H - 1) (fun h => (h : ℝ) ^ (-p))]
    have hinner : ∑ m ∈ Finset.Icc 1 (H - 1), ∑ h ∈ Finset.Icc 1 m, (h : ℝ) ^ (-p) ≤
        ∑ m ∈ Finset.Icc 1 (H - 1), (m : ℝ) ^ (1 - p) / (1 - p) :=
      Finset.sum_le_sum fun m _ => sum_inv_rpow_le hp0 hp1
    have houter : ∑ m ∈ Finset.Icc 1 (H - 1), (m : ℝ) ^ (1 - p) / (1 - p) ≤
        ((H : ℝ) ^ (2 - p) / (2 - p)) / (1 - p) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (sum_pos_rpow_le hH hp1) h1p.le
    refine (div_le_div_of_nonneg_right (hinner.trans houter) hH_pos.le).trans_eq ?_
    have hpow : (H : ℝ) ^ (2 - p) / (H : ℝ) = (H : ℝ) ^ (1 - p) := by
      rw [div_eq_iff hH_pos.ne']
      conv_rhs => rhs; rw [← Real.rpow_one (H : ℝ)]
      rw [← Real.rpow_add hH_pos]
      congr 1; ring
    calc (((H : ℝ) ^ (2 - p) / (2 - p)) / (1 - p)) / (H : ℝ)
        = ((H : ℝ) ^ (2 - p) / (H : ℝ)) / ((1 - p) * (2 - p)) := by
          field_simp [h1p.ne', h2p.ne', hH_pos.ne']
      _ = (H : ℝ) ^ (1 - p) / ((1 - p) * (2 - p)) := by rw [hpow]

end Hiary
