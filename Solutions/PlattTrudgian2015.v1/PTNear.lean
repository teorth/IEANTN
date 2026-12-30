/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import EM

/-!
# A bound near the real axis

We use Wenzhuo Zhao's order-six Euler-Maclaurin main term with cutoff two.
Multiplication by `2 ^ s * (s - 1)` leaves one exponential and a polynomial.
-/

open Complex

namespace PT

private lemma nearAngles (t x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ t) (ht : t ≤ 0.2) :
    (1 / 2 ≤ Real.cos x / 2 + t * Real.sin x ∧
      Real.cos x / 2 + t * Real.sin x ≤ 1) ∧
    (0 ≤ t * Real.cos x - Real.sin x / 2 ∧ t * Real.cos x - Real.sin x / 2 ≤ t) := by
  have ht₀ := h₀.trans h₁
  have hx : x ^ 2 ≤ 1 := by nlinarith
  have hs : x / 2 ≤ Real.sin x := by
    nlinarith [Real.sin_ge_sub_cube h₀, mul_le_mul_of_nonneg_right hx h₀]
  have hs₀ : 0 ≤ Real.sin x := by linarith
  have hc : 1 / 2 ≤ Real.cos x := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hs₁ := Real.sin_le h₀
  have hc₁ := Real.cos_le_one x
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [Real.one_sub_sq_div_two_le_cos (x := x),
      mul_le_mul h₁ hs (by positivity) ht₀, sq_nonneg x]
  · linarith [mul_le_mul ht (hs₁.trans (h₁.trans ht)) hs₀ (by norm_num)]
  · linarith [mul_le_mul_of_nonneg_left hc ht₀]
  · linarith [mul_le_mul_of_nonneg_left hc₁ ht₀]

private lemma nearReal (t a b c : ℝ) (ht : 0 < t) (ht' : t ≤ 0.2)
    (ha : a ^ 2 = 2) (ha' : 0 < a) (hb : 1 / 2 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ t) :
    (7 / 4 - (1 / 4 + t ^ 2) * (236.25 + t ^ 2) / 5760 - a * b) ^ 2 +
    (t / 2 + (1 / 4 + t ^ 2) * 4 * t / 5760 + a * c) ^ 2 ≤
    1.46039 ^ 2 * 2 * (1 / 4 + t ^ 2) := by
  have h₁ : 1.41421 ≤ a := by nlinarith
  have h₂ : a ≤ 1.5 := by nlinarith
  have ht₂ : t ^ 2 ≤ 0.04 := by nlinarith
  have hr : (7 / 4 - (1 / 4 + t ^ 2) * (236.25 + t ^ 2) / 5760 - a * b) ^ 2 ≤
      (1.03265 : ℝ) ^ 2 := by
    apply sq_le_sq'
    · have h := mul_le_mul (show 1 / 4 + t ^ 2 ≤ 1 by linarith)
        (show 236.25 + t ^ 2 ≤ 237 by linarith) (by positivity) (by norm_num)
      linarith [mul_le_mul h₂ hb.2 (by linarith [hb.1]) (by norm_num)]
    · linarith [mul_le_mul h₁ hb.1 (by norm_num) ha'.le, sq_nonneg t, sq_nonneg (t ^ 2)]
  have hi : (t / 2 + (1 / 4 + t ^ 2) * 4 * t / 5760 + a * c) ^ 2 ≤ (2.01 * t) ^ 2 := by
    apply (sq_le_sq₀ (by have := hc.1; positivity) (by positivity)).2
    linarith [mul_le_mul h₂ hc.2 hc.1 (by norm_num), mul_le_mul_of_nonneg_right ht₂ ht.le]
  linarith [sq_nonneg t]

private lemma nearScaled (s : ℂ) (hs : s - 1 ≠ 0) :
    Hiary.em6Main 2 s * (2 : ℂ) ^ s * (s - 1) =
      2 + (s - 1) / 2 + (s - 1) * s / 24 -
      (s - 1) * s * (s + 1) * (s + 2) / 5760 + (2 : ℂ) ^ s * (s - 1) := by
  have hpow : (2 : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have hIco : Finset.Ico 1 (2 : ℕ) = {1} := by decide
  simp only [Hiary.em6Main, Hiary.em6Factor, hIco, Finset.sum_singleton, Nat.cast_one,
    one_cpow, Nat.cast_ofNat, cpow_neg]
  field_simp
  ring

private lemma nearExp (t : ℝ) :
    let z := (2 : ℂ) ^ (1 / 2 + t * I)
    let a := Real.exp (Real.log 2 / 2)
    let x := Real.log 2 * t
    z.re = a * Real.cos x ∧ z.im = a * Real.sin x ∧ ‖z‖ = a := by
  have hl : log 2 = (Real.log 2 : ℂ) := by
    rw [ofReal_log (by norm_num)]
    norm_num
  dsimp only
  rw [cpow_def_of_ne_zero (by norm_num), hl, exp_re, exp_im, norm_exp]
  simp only [mul_re, mul_im, div_ofNat_re, div_ofNat_im, add_re, add_im, I_re, I_im,
    ofReal_re, ofReal_im, one_re, one_im, mul_zero, zero_mul, mul_one, zero_div,
    sub_zero, add_zero, zero_add, ← mul_div_assoc, and_self]

private lemma nearComponents (z : ℂ) (t a x : ℝ)
    (hz : z.re = a * Real.cos x) (hz' : z.im = a * Real.sin x) :
    let s : ℂ := 1 / 2 + t * I
    let w := 2 + (s - 1) / 2 + (s - 1) * s / 24 -
      (s - 1) * s * (s + 1) * (s + 2) / 5760 + z * (s - 1)
    w.re = 7 / 4 - (1 / 4 + t ^ 2) * (236.25 + t ^ 2) / 5760 -
      a * (Real.cos x / 2 + t * Real.sin x) ∧
    w.im = t / 2 + (1 / 4 + t ^ 2) * 4 * t / 5760 +
      a * (t * Real.cos x - Real.sin x / 2) := by
  dsimp only
  simp only [add_re, add_im, sub_re, sub_im, div_ofNat_re, div_ofNat_im, I_re, I_im,
    mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, hz, hz',
    show re 2 = 2 by norm_num, show im 2 = 0 by norm_num]
  constructor <;> ring

/-- The cutoff-two Euler-Maclaurin main term on the low part of the critical line. -/
theorem near (t : ℝ) (ha : 0 < t) (hb : t ≤ 0.2) :
    ‖Hiary.em6Main 2 (1 / 2 + t * Complex.I)‖ ≤ 1.46039 := by
  let s : ℂ := 1 / 2 + t * I
  let a := Real.exp (Real.log 2 / 2)
  let x := Real.log 2 * t
  have ha₂ : a ^ 2 = 2 := by
    unfold a
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num)]
  have hx : x ≤ t := by
    exact mul_le_of_le_one_left ha.le (by linarith [Real.log_two_lt_d9])
  obtain ⟨hb₁, hc₁⟩ := nearAngles t x (by unfold x; positivity) hx hb
  obtain ⟨hz, hz', hz''⟩ := nearExp t
  obtain ⟨hr, hi⟩ := nearComponents ((2 : ℂ) ^ s) t a x hz hz'
  have hs₂ : ‖s - 1‖ ^ 2 = 1 / 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [s, sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im,
      one_re, one_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im]
    ring
  have hs : s - 1 ≠ 0 := by
    intro he
    rw [he, norm_zero] at hs₂
    nlinarith
  change ‖Hiary.em6Main 2 s‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (1 / 4 + t ^ 2) by positivity)
  have hscale : ‖Hiary.em6Main 2 s‖ ^ 2 * (2 * (1 / 4 + t ^ 2)) =
      ‖Hiary.em6Main 2 s * (2 : ℂ) ^ s * (s - 1)‖ ^ 2 := by
    change ‖(2 : ℂ) ^ s‖ = a at hz''
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hz'', ha₂, hs₂, mul_assoc]
  rw [hscale, nearScaled s hs, Complex.sq_norm, Complex.normSq_apply, hr, hi, ← sq, ← sq,
    ← mul_assoc (1.46039 ^ 2 : ℝ) 2]
  exact nearReal t a _ _ ha hb ha₂ (Real.exp_pos _) hb₁ hc₁

end PT
