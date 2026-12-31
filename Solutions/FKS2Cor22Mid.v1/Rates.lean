/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Curve

namespace Mid22
open Real

private lemma F_cube {t : ℝ} (ht : 0 ≤ t) :
    F t = √(t / 5.5666305) ^ 3 * exp (-2 * √(t / 5.5666305)) := by
  unfold F
  congr 1
  rw [sqrt_eq_rpow, ← rpow_mul_natCast (by positivity)]
  norm_num

-- The cube root of the profile decreases once s ≥ 3/2.
private lemma profile_lower {s a : ℝ} (hs : 2 ≤ s) (ha : s ≤ a) :
    a ^ 3 * exp (-2 * a) ≤ s ^ 3 * exp (-2 * s) := by
  have hs0 : 0 ≤ s := by linarith
  have h : a ≤ s * exp (2 * (a - s) / 3) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hs0)
    nlinarith [mul_nonneg (show 0 ≤ s - 1.5 by linarith) (sub_nonneg.mpr ha)]
  calc
    _ ≤ (s * exp (2 * (a - s) / 3)) ^ 3 * exp (-2 * a) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs0.trans ha) h _) (exp_pos _).le
    _ = _ := by
      rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]
      congr 2
      push_cast
      ring

private lemma neg_exp_pow (n : ℕ) : exp (- (n : ℝ)) = exp (-1) ^ n := by
  rw [← exp_nat_mul, mul_neg_one]

private lemma exp_half_bound {t : ℝ} {n : ℕ} (ht : (n : ℝ) ≤ t / 2) :
    exp (-t / 2) ≤ 0.37 ^ n := by
  calc
    _ ≤ exp (-(n : ℝ)) := exp_le_exp.mpr (by linarith)
    _ = _ := neg_exp_pow n
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_neg_one_lt_d9]) _

private lemma sqrt_lower {t : ℝ} (ht : 40 ≤ t) : 2 ≤ √(t / 5.5666305) := by
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ (by norm_num)]
  linarith

private lemma F_lower_small {t : ℝ} (ht : 40 ≤ t) (ht' : t ≤ 60) : 0.01 ≤ F t := by
  rw [F_cube (by linarith)]
  have ha : √(t / 5.5666305) ≤ 4 := by
    rw [sqrt_le_iff, div_le_iff₀ (by norm_num)]
    constructor <;> linarith
  refine le_trans ?_ (profile_lower (sqrt_lower ht) ha)
  rw [show (-2 * 4 : ℝ) = -(↑(8 : ℕ) : ℝ) by norm_num, neg_exp_pow]
  have he : (0.36 : ℝ) ^ 8 ≤ exp (-1) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [exp_neg_one_gt_d9]) _
  linarith

private lemma F_lower_mid {t : ℝ} (ht : 40 ≤ t) (ht' : t ≤ 1000) : 5e-9 ≤ F t := by
  rw [F_cube (by linarith)]
  have hs := sqrt_lower ht
  have ha : √(t / 5.5666305) ≤ 13.41 := by
    rw [sqrt_le_iff, div_le_iff₀ (by norm_num)]
    constructor <;> linarith
  have he : 0.36787 ^ 27 * 1.18 ≤ exp (-2 * 13.41) := by
    rw [show (-2 * 13.41 : ℝ) = -(↑(27 : ℕ) : ℝ) + 0.18 by norm_num, exp_add,
      neg_exp_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_neg_one_gt_d9]) _)
      (by linarith [add_one_le_exp 0.18]) (by norm_num) (by positivity)
  exact le_trans (by norm_num) ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ (13.41 : ℝ) ^ 3 by norm_num)).trans (profile_lower hs ha))

private lemma F_lower_large {t : ℝ} (ht : 1000 < t) :
    62 * exp (-t / 2) ≤ 0.0005 * F t := by
  rw [F_cube (by linarith)]
  set s := √(t / 5.5666305)
  have hs : 2 ≤ s := sqrt_lower (by linarith)
  have hs' : s ≤ t / 5.5666305 := by
    have hsq : s ^ 2 = t / 5.5666305 := sq_sqrt (div_nonneg (by linarith) (by norm_num))
    nlinarith
  rw [le_div_iff₀ (by norm_num)] at hs'
  have h : exp (-t / 2) ≤ exp (-20) * exp (-2 * s) := by
    rw [← exp_add, exp_le_exp]
    linarith
  have he : 62 * exp (-20) ≤ 0.0005 := by
    rw [show (-20 : ℝ) = -(↑(20 : ℕ) : ℝ) by norm_num, neg_exp_pow]
    have he' : exp (-1) ^ 20 ≤ (0.37 : ℝ) ^ 20 :=
      pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_neg_one_lt_d9]) _
    linarith
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 62)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he.trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by linarith)))) (exp_pos _).le

lemma rates {t : ℝ} (ht : 40 ≤ t) :
    (if t ≤ 1000 then 1.93378e-8 else (if t ≤ 4000 then 113.91 else 121.0565) * F t) +
      (1 + 1.93378e-8) * exp (-t / 2) + 60 * exp (-2 * t / 3) ≤ C t * F t := by
  have h : exp (-2 * t / 3) ≤ exp (-t / 2) := exp_le_exp.mpr (by linarith)
  have hpos := exp_pos (-t / 2)
  unfold C
  by_cases h₁ : t ≤ 1000
  · rw [ite_eq_left h₁, ite_eq_left h₁]
    by_cases h₂ : t ≤ 60
    · have he := exp_half_bound (n := 20) (t := t) (by norm_num; linarith)
      linarith [F_lower_small ht h₂]
    · have he := exp_half_bound (n := 30) (t := t) (by norm_num; linarith)
      linarith [F_lower_mid ht h₁]
  · rw [ite_eq_right h₁, ite_eq_right h₁]
    have hl := F_lower_large (lt_of_not_ge h₁)
    have hf := F_pos (t := t) (by linarith)
    split <;> linarith

end Mid22
