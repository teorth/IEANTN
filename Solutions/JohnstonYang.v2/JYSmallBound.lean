/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import JYDefs

/-! Lower bounds for the two Johnston and Yang error factors at small `L = log x`. -/
namespace JY

open Real IEANTN

private lemma fifth_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ ((n : ℝ) / 5)) ^ 5 = x ^ n := by
  rw [← rpow_mul_natCast hx, show (n : ℝ) / 5 * (↑(5 : ℕ) : ℝ) = n by norm_num,
    rpow_natCast]

private lemma log_fifth_lower {L : ℝ} (h : 4 ≤ L) : 1.06 ≤ log L ^ ((1 : ℝ) / 5) := by
  have hl : 1.38 ≤ log L := by
    calc
      (1.38 : ℝ) ≤ log 2 + log 2 := by linarith [log_two_gt_d9]
      _ = log (2 * 2) := (log_mul (by norm_num) (by norm_num)).symm
      _ ≤ log L := log_le_log (by norm_num) (by linarith)
  have hp : 0 ≤ log L := by linarith
  apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (rpow_nonneg hp _)
  simpa using (show (1.06 : ℝ) ^ 5 ≤ (log L ^ ((↑(1 : ℕ) : ℝ) / 5)) ^ 5 by
    rw [fifth_pow_rpow hp, pow_one]
    exact le_trans (by norm_num) hl)

/-- On `[l,u]`, use `a ≤ l^(4/5)` and `u^(3/5) ≤ b`, then bound the
exponential below by the sixteenth power of a rational number. -/
private lemma factor_piece {L l u c : ℝ} (a b : ℝ) (h : 4 ≤ L) (hl : l ≤ L) (hu : L ≤ u)
    (hl0 : 0 ≤ l) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ^ 5 ≤ l ^ 4) (hb : u ^ 3 ≤ b ^ 5)
    (ht : 0.1853 * b / 1.06 ≤ 16)
    (hnum : c ≤ a * (1 - 0.1853 * b / 1.06 / 16) ^ 16) :
    c ≤ L ^ (0.801 : ℝ) * weight L := by
  have h0 : 0 ≤ L := hl0.trans hl
  have hm : a ≤ L ^ (0.801 : ℝ) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ L)
      (by norm_num : (↑(4 : ℕ) : ℝ) / 5 ≤ 0.801))
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (rpow_nonneg h0 _)
    rw [fifth_pow_rpow h0]
    exact ha.trans (pow_le_pow_left₀ hl0 hl 4)
  have hn : L ^ ((3 : ℝ) / 5) ≤ b := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) hb0
    have he := fifth_pow_rpow h0 3
    norm_num at he
    rw [he]
    exact (pow_le_pow_left₀ h0 hu 3).trans hb
  have hw : (1 - 0.1853 * b / 1.06 / 16) ^ 16 ≤ weight L := by
    calc
      _ ≤ exp (-(0.1853 * b / 1.06)) := by
        simpa using one_sub_div_pow_le_exp_neg (n := 16) (t := 0.1853 * b / 1.06)
          (by simpa using ht)
      _ ≤ weight L := by
        unfold weight
        rw [exp_le_exp, neg_mul, neg_div, neg_le_neg_iff]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn (by norm_num))
          (by norm_num) (log_fifth_lower h)
  exact hnum.trans ((mul_le_mul_of_nonneg_left hw ha0).trans
    (mul_le_mul_of_nonneg_right hm (exp_pos _).le))

private lemma factor_lower {L : ℝ} (h : 4.25 ≤ L) (hL : L ≤ 8) :
    2.072 ≤ L ^ (0.801 : ℝ) * weight L := by
  have h₀ : 4 ≤ L := by linarith
  rcases le_total L 4.35 with h₁ | h₁
  · apply factor_piece 3.182 2.416 h₀ h h₁ <;> norm_num
  rcases le_total L 4.65 with h₂ | h₂
  · apply factor_piece 3.24 2.52 h₀ h₁ h₂ <;> norm_num
  rcases le_total L 5.5 with h₃ | h₃
  · apply factor_piece 3.41 2.79 h₀ h₂ h₃ <;> norm_num
  · apply factor_piece 3.91 3.49 h₀ h₃ hL <;> norm_num

theorem theta_factor {L : ℝ} (h : 4 ≤ L) (hL : L ≤ 7) :
    0.21 ≤ 0.027 * L ^ (1.801 : ℝ) * weight L := by
  have hf : 1.97 ≤ L ^ (0.801 : ℝ) * weight L := by
    rcases le_total L 4.25 with h₁ | h₁
    · apply factor_piece 3.03 2.39 h h h₁ <;> norm_num
    · exact le_trans (by norm_num) (factor_lower h₁ (by linarith))
  calc
    (0.21 : ℝ) ≤ 0.027 * 4 * 1.97 := by norm_num
    _ ≤ 0.027 * L * (L ^ (0.801 : ℝ) * weight L) := by gcongr
    _ = _ := by
      rw [show (1.801 : ℝ) = 0.801 + 1 by norm_num, rpow_add_one (by linarith : L ≠ 0)]
      ring

theorem pi_factor {L : ℝ} (h : 4.25 ≤ L) (hL : L ≤ 8) :
    0.058 ≤ 0.028 * L ^ (0.801 : ℝ) * weight L := by
  rw [mul_assoc]
  exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (factor_lower h hL)
    (by norm_num : (0 : ℝ) ≤ 0.028))

end JY
