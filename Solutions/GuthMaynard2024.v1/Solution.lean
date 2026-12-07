/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.GuthMaynard2024.v1.Conclusions

/-!
# Solution for `GuthMaynard2024.v1`

Unconditional (`0 sorryAx`) proofs of all four challenges in `GuthMaynard2024.v1`.
-/

open Complex Finset IEANTN MeasureTheory
open scoped BigOperators

private lemma star_nat_cpow_mul_nat_cpow (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) =
      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma star_nat_cpow_diff (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma hollow_gram_expand_complex (N : ℕ) (W : Finset ℝ) (f : ℝ → ℂ) (hN : 0 < N) :
    (((∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
      (((N : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (if t₁ = t₂ then 0 else
            ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
  let S : Finset ℕ := Finset.Ioc N (2 * N)
  have hSCard : S.card = N := by
    dsimp [S]; rw [Nat.card_Ioc]; omega
  have hPoint : ∀ n ∈ S,
      ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
    intro n hn
    have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t₂ _
    rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₁ t₂ hnPos]
    ring
  calc
    (((∑ n ∈ S, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ S, ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    _ = ∑ n ∈ S, ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := Finset.sum_congr rfl hPoint
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₂ _
      rw [← Finset.mul_sum]
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ((if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
            star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
              ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))) := by
      apply Finset.sum_congr rfl
      intro t₁ _
      apply Finset.sum_congr rfl
      intro t₂ _
      by_cases hEq : t₁ = t₂ <;> simp [hEq]
    _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      simp only [Finset.sum_add_distrib]
    _ = (((N : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      have hDiag :
          (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) =
            ∑ t₁ ∈ W, ((‖f t₁‖ ^ 2 : ℝ) : ℂ) * (N : ℂ) := by
        apply Finset.sum_congr rfl
        intro t₁ ht₁
        rw [Finset.sum_ite_eq W t₁]; simp only [ht₁, ↓reduceIte]
        simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        have hSumOne : (∑ _n ∈ S, (1 : ℂ)) = (N : ℂ) := by
          rw [Finset.sum_const, hSCard, nsmul_eq_mul, mul_one]
        have hStarF : star (f t₁) * f t₁ = ((‖f t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [hSumOne, hStarF]
      rw [hDiag, ← Finset.sum_mul]
      push_cast
      ring

theorem GuthMaynard2024.v1.challenge_hollow_gram_decomposition :
    GuthMaynard2024.v1.hollow_gram_decomposition := by
  intro N W f hN
  have hRe := congr_arg Complex.re (hollow_gram_expand_complex N W f hN)
  simpa only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] using hRe

theorem GuthMaynard2024.v1.challenge_lemma_4_2_centered_cubic_gram :
    GuthMaynard2024.v1.lemma_4_2_centered_cubic_gram := by
  intro N V W u hN _hV hDiag huNorm huL2
  dsimp only
  let S : Finset ℕ := Finset.Ioc N (2 * N)
  have hSCard : S.card = N := by dsimp [S]; rw [Nat.card_Ioc]; omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ ↦ if t₁ = t₂ then 0 else
    ∑ n ∈ S, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ ↦ ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let v : ℕ → ℂ := fun n ↦ ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let w : ℕ → ℂ := fun n ↦ ∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)
  let d : ℝ := ∑ n ∈ S, ‖v n‖ ^ 2
  have hdLower : (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤ d := huL2
  have hdPos : 0 < d := by
    have h1 : 2 * (N : ℝ) < (W.card : ℝ) * V ^ 2 / (N : ℝ) := by
      rw [lt_div_iff₀ hNR]; linarith [hDiag]
    linarith
  have hdSubHalf : (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) ≤ d - (N : ℝ) := by
    have hHalf : (N : ℝ) < (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [hDiag]
    have hSplit : (W.card : ℝ) * V ^ 2 / (N : ℝ) =
        (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) + (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by ring
    linarith [hdLower, hHalf, hSplit]
  have hdSubPos : 0 < d - (N : ℝ) := by
    have hHalfPos : 0 < (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) :=
      div_pos (lt_trans (by positivity : (0 : ℝ) < 2 * (N : ℝ) ^ 2) hDiag) (by positivity)
    linarith
  have hFreqEq : (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re =
      ∑ n ∈ S, ‖w n‖ ^ 2 := by
    have hRe := congr_arg Complex.re (hollow_gram_expand_complex N W h hN)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hRe
    exact hRe.symm
  have hInnerUH : (∑ t₁ ∈ W, star (u t₁) * h t₁) = ((d - (N : ℝ) : ℝ) : ℂ) := by
    have hRewrite : (∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂) =
        ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      apply Finset.sum_congr rfl
      intro t₁ _
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _; ring
    have hU : (d : ℂ) = (((N : ℝ) * 1 : ℝ) : ℂ) + ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      have hTmp : (d : ℂ) = (((N : ℝ) * ∑ t ∈ W, ‖u t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂ := hollow_gram_expand_complex N W u hN
      rw [huNorm, hRewrite] at hTmp
      exact hTmp
    push_cast at hU ⊢
    linear_combination -hU
  have hHNormLower : (d - (N : ℝ)) ^ 2 ≤ ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
    have h1 : d - (N : ℝ) ≤ ∑ t₁ ∈ W, ‖u t₁‖ * ‖h t₁‖ := by
      calc
        d - (N : ℝ) = |d - (N : ℝ)| := (abs_of_pos hdSubPos).symm
        _ = ‖((d - (N : ℝ) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖∑ t₁ ∈ W, star (u t₁) * h t₁‖ := by rw [hInnerUH]
        _ ≤ ∑ t₁ ∈ W, ‖star (u t₁) * h t₁‖ := norm_sum_le _ _
        _ = ∑ t₁ ∈ W, ‖u t₁‖ * ‖h t₁‖ := by
          apply Finset.sum_congr rfl; intro t₁ _; rw [norm_mul, norm_star]
    have hSq := pow_le_pow_left₀ hdSubPos.le h1 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W (fun t ↦ ‖u t‖) (fun t ↦ ‖h t‖)
    rw [huNorm, one_mul] at hCS
    exact hSq.trans hCS
  have hInnerVW : (∑ n ∈ S, star (v n) * w n) =
      (((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
    have hStarKernel : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
        (∑ n ∈ S, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)) =
          (if t₁ = t₂ then (N : ℂ) else 0) + star (H t₁ t₂) := by
      intro t₁ _ t₂ _
      by_cases hEq : t₁ = t₂
      · subst hEq
        simp only [H, ↓reduceIte, star_zero, add_zero, sub_self,
          Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        rw [Finset.sum_const, hSCard, nsmul_eq_mul, mul_one]
      · simp only [H, hEq, ↓reduceIte, zero_add, star_sum]
        apply Finset.sum_congr rfl
        intro n hn
        exact (star_nat_cpow_diff n t₁ t₂ (lt_trans hN (Finset.mem_Ioc.mp hn).1)).symm
    have hAdjV : ∀ t₁ ∈ W,
        (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
          (N : ℂ) * star (u t₁) + star (h t₁) := by
      intro t₁ ht₁
      calc
        (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
            ∑ n ∈ S, ∑ t₂ ∈ W, star (u t₂) *
              (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
          change star (∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (n : ℂ) ^ ((t₁ : ℂ) * Complex.I) =
            ∑ t₂ ∈ W, star (u t₂) * (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t₂ _
          rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₂ t₁ hnPos]; ring
        _ = ∑ t₂ ∈ W, star (u t₂) *
              ∑ n ∈ S, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t₂ _; rw [← Finset.mul_sum]
        _ = ∑ t₂ ∈ W, ((if t₁ = t₂ then star (u t₂) * (N : ℂ) else 0) +
              star (H t₁ t₂ * u t₂)) := by
          apply Finset.sum_congr rfl
          intro t₂ ht₂
          rw [hStarKernel t₁ ht₁ t₂ ht₂, mul_add, star_mul]
          by_cases hEq : t₁ = t₂ <;> simp [hEq, mul_comm]
        _ = (N : ℂ) * star (u t₁) + star (h t₁) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq W t₁]; simp only [ht₁, ↓reduceIte]
          have hStarH : star (h t₁) = ∑ t₂ ∈ W, star (H t₁ t₂ * u t₂) := by
            change star (∑ t₂ ∈ W, H t₁ t₂ * u t₂) = _; exact star_sum _ _
          rw [hStarH, mul_comm]
    calc
      (∑ n ∈ S, star (v n) * w n) =
          ∑ t₁ ∈ W, (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
        calc
          (∑ n ∈ S, star (v n) * w n) =
              ∑ n ∈ S, ∑ t₁ ∈ W, (star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            apply Finset.sum_congr rfl
            intro n _; dsimp [w]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t₁ _; ring
          _ = ∑ t₁ ∈ W, (∑ n ∈ S, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t₁ _; rw [← Finset.sum_mul]
      _ = ∑ t₁ ∈ W, ((N : ℂ) * (star (u t₁) * h t₁) + ((‖h t₁‖ ^ 2 : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro t₁ ht₁
        rw [hAdjV t₁ ht₁]
        have hStarH : star (h t₁) * h t₁ = ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        linear_combination hStarH
      _ = (N : ℂ) * (∑ t₁ ∈ W, star (u t₁) * h t₁) +
            ∑ t₁ ∈ W, ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [hInnerUH]; push_cast; ring
  have hWSqLower : d * (d - (N : ℝ)) ^ 2 ≤ ∑ n ∈ S, ‖w n‖ ^ 2 := by
    have hValPos : 0 < (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
      have h1 : 0 < (N : ℝ) * (d - (N : ℝ)) := mul_pos hNR hdSubPos
      have h2 : 0 ≤ ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
      linarith
    have hStep : d * (d - (N : ℝ)) ≤ ∑ n ∈ S, ‖v n‖ * ‖w n‖ := by
      have hAlg : d * (d - (N : ℝ)) ≤ (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
        nlinarith [hHNormLower]
      calc
        d * (d - (N : ℝ)) ≤ (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := hAlg
        _ = |(N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2| := (abs_of_pos hValPos).symm
        _ = ‖(((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ)‖ :=
          (Complex.norm_real _).symm
        _ = ‖∑ n ∈ S, star (v n) * w n‖ := by rw [hInnerVW]
        _ ≤ ∑ n ∈ S, ‖star (v n) * w n‖ := norm_sum_le _ _
        _ = ∑ n ∈ S, ‖v n‖ * ‖w n‖ := by
          apply Finset.sum_congr rfl; intro n _; rw [norm_mul, norm_star]
    have hSq := pow_le_pow_left₀ (mul_nonneg hdPos.le hdSubPos.le) hStep 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun n ↦ ‖v n‖) (fun n ↦ ‖w n‖)
    have hComb : d ^ 2 * (d - (N : ℝ)) ^ 2 ≤ d * ∑ n ∈ S, ‖w n‖ ^ 2 := by
      calc
        d ^ 2 * (d - (N : ℝ)) ^ 2 = (d * (d - (N : ℝ))) ^ 2 := by ring
        _ ≤ (∑ n ∈ S, ‖v n‖ * ‖w n‖) ^ 2 := hSq
        _ ≤ d * ∑ n ∈ S, ‖w n‖ ^ 2 := hCS
    nlinarith [hdPos, hComb]
  have hSubSq : ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 ≤ (d - (N : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdSubHalf 2
  have hProd : ((W.card : ℝ) * V ^ 2 / (N : ℝ)) *
      ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 ≤ d * (d - (N : ℝ)) ^ 2 :=
    mul_le_mul hdLower hSubSq (sq_nonneg _) hdPos.le
  have hEqLHS : (W.card : ℝ) ^ 3 * V ^ 6 / (4 * (N : ℝ) ^ 3) =
      ((W.card : ℝ) * V ^ 2 / (N : ℝ)) *
        ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 := by
    field_simp [hNR.ne']; ring
  rw [hEqLHS, hFreqEq]
  exact hProd.trans hWSqLower

private lemma point_le_unit_right_integral (G G' : ℝ → ℂ)
    (hDeriv : ∀ τ : ℝ, HasDerivAt G (G' τ) τ) (hCont' : Continuous G') (s : ℝ) :
    ‖G s‖ ^ 2 ≤ ∫ τ in Set.Ioc s (s + 1), (2 * ‖G τ‖ ^ 2 + ‖G' τ‖ ^ 2) := by
  have hContG : Continuous G :=
    continuous_iff_continuousAt.mpr (fun τ ↦ (hDeriv τ).continuousAt)
  let f : ℝ → ℝ := fun τ ↦ ‖G τ‖ ^ 2
  let f' : ℝ → ℝ := fun τ ↦ 2 * ((G τ).re * (G' τ).re + (G τ).im * (G' τ).im)
  have hfEq : ∀ τ : ℝ, f τ = (G τ).re * (G τ).re + (G τ).im * (G τ).im := by
    intro τ; dsimp only [f]; rw [Complex.sq_norm, Complex.normSq_apply]
  have hReDeriv : ∀ τ : ℝ, HasDerivAt (fun t ↦ (G t).re) (G' τ).re τ :=
    fun τ ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hDeriv τ)
  have hImDeriv : ∀ τ : ℝ, HasDerivAt (fun t ↦ (G t).im) (G' τ).im τ :=
    fun τ ↦ Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hDeriv τ)
  have hfDeriv : ∀ τ : ℝ, HasDerivAt f (f' τ) τ := by
    intro τ
    have hEqFun : f = fun t ↦ (G t).re * (G t).re + (G t).im * (G t).im := funext hfEq
    rw [hEqFun]
    exact (((hReDeriv τ).mul (hReDeriv τ)).add ((hImDeriv τ).mul (hImDeriv τ))).congr_deriv
      (by dsimp only [f']; ring)
  let Φ : ℝ → ℝ := fun τ ↦ (s + 1 - τ) * f τ
  let Φ' : ℝ → ℝ := fun τ ↦ (-1 : ℝ) * f τ + (s + 1 - τ) * f' τ
  have hPhiDeriv : ∀ τ : ℝ, HasDerivAt Φ (Φ' τ) τ := by
    intro τ
    have hLin : HasDerivAt (fun t ↦ s + 1 - t) (-1 : ℝ) τ :=
      ((hasDerivAt_const τ (s + 1)).sub (hasDerivAt_id' τ)).congr_deriv (by ring)
    exact hLin.mul (hfDeriv τ)
  have hCont_f : Continuous f := Continuous.pow (Continuous.norm hContG) 2
  have hCont_f' : Continuous f' :=
    continuous_const.mul
      (((Complex.continuous_re.comp hContG).mul (Complex.continuous_re.comp hCont')).add
        ((Complex.continuous_im.comp hContG).mul (Complex.continuous_im.comp hCont')))
  have hContPhi' : Continuous Φ' :=
    (continuous_const.mul hCont_f).add ((continuous_const.sub continuous_id).mul hCont_f')
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := s) (b := s + 1) (fun τ _ ↦ hPhiDeriv τ)
    (hContPhi'.intervalIntegrable (μ := volume) s (s + 1))
  have hBoundary : Φ (s + 1) - Φ s = -f s := by dsimp only [Φ]; ring
  rw [hBoundary] at hFTC
  have hFsEq : f s = ∫ τ in s..(s + 1), (-Φ' τ) := by
    rw [intervalIntegral.integral_neg, hFTC, neg_neg]
  let g : ℝ → ℝ := fun τ ↦ 2 * ‖G τ‖ ^ 2 + ‖G' τ‖ ^ 2
  have hCont_g : Continuous g :=
    (continuous_const.mul hCont_f).add (Continuous.pow (Continuous.norm hCont') 2)
  have hPointwise : ∀ τ ∈ Set.Icc s (s + 1), -Φ' τ ≤ g τ := by
    intro τ hτ
    have h1 : 0 ≤ s + 1 - τ := by linarith [hτ.2]
    have h2 : s + 1 - τ ≤ 1 := by linarith [hτ.1]
    have hG'Sq : ‖G' τ‖ ^ 2 = (G' τ).re * (G' τ).re + (G' τ).im * (G' τ).im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    have hCauchy : -f' τ ≤ f τ + ‖G' τ‖ ^ 2 := by
      rw [hfEq τ, hG'Sq]; dsimp only [f']
      nlinarith [sq_nonneg ((G τ).re + (G' τ).re), sq_nonneg ((G τ).im + (G' τ).im)]
    have hSumNN : 0 ≤ f τ + ‖G' τ‖ ^ 2 := by dsimp only [f]; positivity
    calc
      -Φ' τ = f τ + (s + 1 - τ) * (-f' τ) := by dsimp only [Φ']; ring
      _ ≤ f τ + (s + 1 - τ) * (f τ + ‖G' τ‖ ^ 2) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hCauchy h1)
      _ ≤ f τ + 1 * (f τ + ‖G' τ‖ ^ 2) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h2 hSumNN)
      _ = g τ := by dsimp only [f, g]; ring
  have hMono := intervalIntegral.integral_mono_on (by linarith : s ≤ s + 1)
    (hContPhi'.neg.intervalIntegrable (μ := volume) s (s + 1))
    (hCont_g.intervalIntegrable (μ := volume) s (s + 1)) hPointwise
  have hSetEq := intervalIntegral.integral_of_le (μ := volume) (f := g) (by linarith : s ≤ s + 1)
  exact hFsEq.trans_le (hMono.trans_eq hSetEq)

theorem GuthMaynard2024.v1.challenge_continuous_gallagher_sobolev :
    GuthMaynard2024.v1.continuous_gallagher_sobolev := by
  intro D W₀ G G' hDNN hSep hIn hDeriv hCont'
  have hContG : Continuous G :=
    continuous_iff_continuousAt.mpr (fun τ ↦ (hDeriv τ).continuousAt)
  let g : ℝ → ℝ := fun τ ↦ 2 * ‖G τ‖ ^ 2 + ‖G' τ‖ ^ 2
  have hCont_g : Continuous g :=
    (continuous_const.mul (Continuous.pow (Continuous.norm hContG) 2)).add
      (Continuous.pow (Continuous.norm hCont') 2)
  have hUpperNN : (0 : ℝ) ≤ 4 * D + 1 := by linarith
  have hIntBig : IntegrableOn g (Set.Ioc 0 (4 * D + 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hUpperNN).mp
      (hCont_g.intervalIntegrable (μ := volume) 0 (4 * D + 1))
  let S : ℝ → Set ℝ := fun s ↦ Set.Ioc s (s + 1)
  have hSub : ∀ s ∈ W₀, S s ⊆ Set.Ioc 0 (4 * D + 1) := by
    intro s hs x hx
    obtain ⟨hs0, hs4D⟩ := hIn s hs
    exact ⟨lt_of_le_of_lt hs0 hx.1, le_trans hx.2 (by linarith)⟩
  have hDisj : (↑W₀ : Set ℝ).PairwiseDisjoint S := by
    intro s₁ hs₁ s₂ hs₂ h12
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hDist : 1 ≤ |s₁ - s₂| := by
      have hd := hSep s₁ hs₁ s₂ hs₂ h12
      rwa [Real.dist_eq] at hd
    rcases le_or_gt s₁ s₂ with hle | hgt
    · have hAbs : |s₁ - s₂| = s₂ - s₁ := by rw [abs_of_nonpos (by linarith)]; ring
      linarith [hx1.2, hx2.1]
    · have hAbs : |s₁ - s₂| = s₁ - s₂ := abs_of_pos (by linarith)
      linarith [hx1.1, hx2.2]
  have hSumLe : (∑ s ∈ W₀, ‖G s‖ ^ 2) ≤ ∑ s ∈ W₀, ∫ τ in S s, g τ :=
    Finset.sum_le_sum (fun s _ ↦ point_le_unit_right_integral G G' hDeriv hCont' s)
  have hUnionEq : (∑ s ∈ W₀, ∫ τ in S s, g τ) = ∫ τ in (⋃ s ∈ W₀, S s), g τ :=
    (MeasureTheory.integral_biUnion_finset W₀ (fun _ _ ↦ measurableSet_Ioc) hDisj
      (fun s hs ↦ hIntBig.mono_set (hSub s hs))).symm
  have hUnionSub : (⋃ s ∈ W₀, S s) ⊆ Set.Ioc 0 (4 * D + 1) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
    exact hSub s hs hxs
  have hSetMono : (∫ τ in (⋃ s ∈ W₀, S s), g τ) ≤ ∫ τ in Set.Ioc 0 (4 * D + 1), g τ :=
    MeasureTheory.setIntegral_mono_set hIntBig
      (Filter.Eventually.of_forall (fun τ ↦ by dsimp only [g]; positivity))
      (LE.le.eventuallyLE hUnionSub)
  have hToInterval :
      (∫ τ in Set.Ioc 0 (4 * D + 1), g τ) =
        2 * (∫ τ in (0 : ℝ)..(4 * D + 1), ‖G τ‖ ^ 2) +
          ∫ τ in (0 : ℝ)..(4 * D + 1), ‖G' τ‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le hUpperNN]
    have hI1 : IntervalIntegrable (fun τ ↦ ‖G τ‖ ^ 2) volume 0 (4 * D + 1) :=
      (Continuous.pow (Continuous.norm hContG) 2).intervalIntegrable (μ := volume) 0 (4 * D + 1)
    have hI2 : IntervalIntegrable (fun τ ↦ ‖G' τ‖ ^ 2) volume 0 (4 * D + 1) :=
      (Continuous.pow (Continuous.norm hCont') 2).intervalIntegrable (μ := volume) 0 (4 * D + 1)
    dsimp only [g]
    rw [intervalIntegral.integral_add (hI1.const_mul 2) hI2, intervalIntegral.integral_const_mul]
  exact hSumLe.trans (hUnionEq.trans_le (hSetMono.trans_eq hToInterval))

theorem GuthMaynard2024.v1.challenge_zero_density_30_13_crossover :
    GuthMaynard2024.v1.zero_density_30_13_crossover := by
  intro hI hGM ε hε
  obtain ⟨CI, hCI, hI'⟩ := hI ε hε
  obtain ⟨CG, hCG, hGM'⟩ := hGM ε hε
  refine ⟨max CI CG, lt_max_of_lt_left hCI, fun σ T hσ12 hσ1 hT2 ↦ ?_⟩
  have hT1 : (1 : ℝ) ≤ T := by linarith
  rcases le_or_gt σ (7 / 10) with hle | hgt
  · have hexp : (3 * (1 - σ)) / (2 - σ) + ε ≤ (30 / 13 : ℝ) * (1 - σ) + ε := by
      have hpos : (0 : ℝ) < 2 - σ := by linarith
      rw [add_le_add_iff_right, div_le_iff₀ hpos]
      nlinarith
    exact (hI' σ T hσ12 hσ1 hT2).trans (mul_le_mul (le_max_left CI CG)
      (Real.rpow_le_rpow_of_exponent_le hT1 hexp) (by positivity) (by positivity))
  · have hexp : (15 * (1 - σ)) / (5 * σ + 3) + ε ≤ (30 / 13 : ℝ) * (1 - σ) + ε := by
      have hpos : (0 : ℝ) < 5 * σ + 3 := by linarith
      rw [add_le_add_iff_right, div_le_iff₀ hpos]
      nlinarith
    exact (hGM' σ T hσ12 hσ1 hT2).trans (mul_le_mul (le_max_right CI CG)
      (Real.rpow_le_rpow_of_exponent_le hT1 hexp) (by positivity) (by positivity))
