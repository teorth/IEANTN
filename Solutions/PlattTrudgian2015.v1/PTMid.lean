/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import EM

/-!
# Bound on the critical line for `0.2 ≤ t ≤ 2`

The order-six remainder estimate and triangle inequality argument are adapted from
Wenzhuo Zhao's `Hiary/ZetaRange1.lean`. We retain the cancellation in the first
three terms by multiplying their sum by `s - 1` before estimating its norm.
-/

open Complex Hiary

namespace PT

private lemma mid_main (s : ℂ) (hs : s.re = 1 / 2)
    (ha : 0.04 ≤ s.im ^ 2) (hb : s.im ^ 2 ≤ 4) :
    ‖1 / (s - 1) + 1 / 2 + s / 12‖ ≤ 1.361 := by
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hs)
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hn)).mp
  rw [← norm_mul, add_mul, add_mul, div_mul_cancel₀ _ hn]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
  simp [normSq_apply, hs]
  linarith only [ha, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

private lemma mid_cubic (s : ℂ) (hs : s.re = 1 / 2) (hb : s.im ^ 2 ≤ 4) :
    ‖s * (s + 1) * (s + 2)‖ ≤ 17 := by
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  simp only [normSq_mul]
  simp [normSq_apply, hs, ← sq]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ 2 + 4) * ((1 / 2 + 1) ^ 2 + 4) * ((1 / 2 + 2) ^ 2 + 4) := by
      gcongr <;> norm_num
    _ ≤ 17 ^ 2 := by norm_num

lemma p6_le (s : ℂ) (hs : s.re = 1 / 2) (b M : ℝ) (hb : s.im ^ 2 ≤ b) (hm : 0 ≤ M)
    (h : ((1 / 2 : ℝ) ^ 2 + b) * ((1 / 2 + 1) ^ 2 + b) * ((1 / 2 + 2) ^ 2 + b) *
        ((1 / 2 + 3) ^ 2 + b) * ((1 / 2 + 4) ^ 2 + b) * ((1 / 2 + 5) ^ 2 + b) ≤ M ^ 2) :
    ‖P6 s‖ ≤ M := by
  rw [Complex.norm_def, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  simp only [P6, normSq_mul]
  simp [normSq_apply, hs, ← sq]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ 2 + b) * ((1 / 2 + 1) ^ 2 + b) * ((1 / 2 + 2) ^ 2 + b) *
        ((1 / 2 + 3) ^ 2 + b) * ((1 / 2 + 4) ^ 2 + b) * ((1 / 2 + 5) ^ 2 + b) := by
      have : 0 ≤ b := le_trans (sq_nonneg _) hb
      gcongr <;> norm_num
    _ ≤ M ^ 2 := h

theorem mid (t : ℝ) (ha : 0.2 ≤ t) (hb : t ≤ 2) :
    ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ 1.4605 := by
  let s : ℂ := 1 / 2 + t * I
  have hs : s.re = 1 / 2 := by simp [s]
  have ht : s.im = t := by simp [s]
  have h0 : s ∈ QP0 := ⟨by rw [hs]; norm_num, by rw [ht]; linarith⟩
  have hlo : 0.04 ≤ s.im ^ 2 := by rw [ht]; nlinarith
  have hhi : s.im ^ 2 ≤ 4 := by rw [ht]; nlinarith
  have herr := zeta_em6_error_one h0
  rw [hs] at herr
  have hfac : ‖em6Factor 1 s‖ ≤ 1.361 + 17 / 720 := by
    simp only [em6Factor, Nat.cast_one, one_pow, mul_one]
    refine (norm_sub_le _ _).trans (add_le_add (mid_main s hs hlo hhi) ?_)
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (mid_cubic s hs hhi) (by norm_num)
  calc
    ‖riemannZeta s‖ ≤ ‖riemannZeta s - em6Factor 1 s‖ + ‖em6Factor 1 s‖ := by
      simpa using norm_add_le (riemannZeta s - em6Factor 1 s) (em6Factor 1 s)
    _ ≤ 1.4605 := by linarith only [herr, hfac, p6_le s hs 4 1920 hhi (by norm_num) (by norm_num)]

end PT
