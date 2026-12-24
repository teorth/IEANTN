/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Saddle

/-!
# Nine layers of the normalized weight

For each `w`, `eᵢ` bounds the exponential in `rectangle` and `bᵢ` bounds the
weight threshold at `L = 180`. For the last layer (`w = 2`) retain the exact
threshold `exp (-L/2)`. The nine width times count estimates sum to at most
`39.810706 L³`, leaving room for `tail` in the bound `39.999 L³`.
-/

noncomputable section
namespace FKSTransfer.v1.Saddle
open Real Finset IEANTN FKSInputs.v1
set_option maxHeartbeats 1500000

private lemma exp_neg_le {x b : ℝ} (n : ℕ) (hx : 0 ≤ x - n)
    (h : 1 ≤ 2.7182818283 ^ n * (∑ k ∈ range 7, (x - n) ^ k / k.factorial) * b)
    (hb : 0 ≤ b) : exp (-x) ≤ b := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _),
    show x = (n : ℝ) + (x - n) by ring, exp_add, ← exp_one_pow, mul_comm b]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n) (sum_le_exp_of_nonneg hx 7)
    (sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hx _) (by positivity)) (by positivity)) hb)

private lemma e0 : exp (0.48 * 1.04 ^ 2 + 0.015 * 1.04) ≤ 1.708 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b0 : exp (-(1.04 - 1) ^ 2 / 1.04 * 180) ≤ 0.7582 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 0 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e1 : exp (0.48 * 1.06 ^ 2 + 0.015 * 1.06) ≤ 1.743 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b1 : exp (-(1.06 - 1) ^ 2 / 1.06 * 180) ≤ 0.5427 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 0 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e2 : exp (0.48 * 1.08 ^ 2 + 0.015 * 1.08) ≤ 1.78 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b2 : exp (-(1.08 - 1) ^ 2 / 1.08 * 180) ≤ 0.3442 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 1 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e3 : exp (0.48 * 1.1 ^ 2 + 0.015 * 1.1) ≤ 1.818 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b3 : exp (-(1.1 - 1) ^ 2 / 1.1 * 180) ≤ 0.1947 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 1 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e4 : exp (0.48 * 1.12 ^ 2 + 0.015 * 1.12) ≤ 1.857 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b4 : exp (-(1.12 - 1) ^ 2 / 1.12 * 180) ≤ 0.0989 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 2 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e5 : exp (0.48 * 1.15 ^ 2 + 0.015 * 1.15) ≤ 1.92 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b5 : exp (-(1.15 - 1) ^ 2 / 1.15 * 180) ≤ 0.0296 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 3 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e6 : exp (0.48 * 1.2 ^ 2 + 0.015 * 1.2) ≤ 2.033 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b6 : exp (-(1.2 - 1) ^ 2 / 1.2 * 180) ≤ 0.0025 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 5 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e7 : exp (0.48 * 1.3 ^ 2 + 0.015 * 1.3) ≤ 2.295 := by
  apply le_trans (exp_bound' (by norm_num) (by norm_num) (n := 7) (by decide))
  norm_num [sum_range_succ, Nat.factorial]

private lemma b7 : exp (-(1.3 - 1) ^ 2 / 1.3 * 180) ≤ 0.0001 := by
  rw [neg_div, neg_mul]
  apply exp_neg_le 12 (by norm_num) _ (by norm_num)
  norm_num [sum_range_succ, Nat.factorial]

private lemma e8 : exp (0.48 * 2 ^ 2 + 0.015 * 2) ≤ 7.029 := by
  apply le_trans (b := exp 1 * exp 0.95)
  · rw [← exp_add, exp_le_exp]; norm_num
  apply le_trans (mul_le_mul exp_one_lt_d9.le
      (exp_bound' (by norm_num : (0 : ℝ) ≤ 0.95) (by norm_num) (n := 8) (by decide))
      (exp_pos _).le (by norm_num))
  norm_num [sum_range_succ, Nat.factorial]

lemma total {L : ℝ} {S : Finset ℂ} (hl : 180 ≤ L)
    (hs : ZetaZeroes.v1.zeroes_off_axis_in_strip) (hd : density_bound)
    (hS : ∀ z ∈ S, z ∈ zeros Set.univ (exp (4 * L)) ∧ 1 < z.im ∧ z.re < 1 ∧
       z.re ≤ 1 - 1 / (5.5666305 * log z.im)) (hr : ∀ z ∈ S, 0.99 < z.re) :
    mass L 1 S ≤ 39.999 * L ^ 3 := by
  have hp : 0 < L := by linarith
  have htail := tail (S := S) hl hs hd (fun z hz ↦
    ⟨⟨hr z hz, (hS z hz).2.2.1⟩, (hS z hz).1.2⟩)
  have ht : exp (-(2 - 1) ^ 2 / 2 * L) ≤ 0.0001 := by
    apply le_trans (b := exp (-(10 : ℝ))) (exp_le_exp.mpr (by linarith))
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _),
      show (10 : ℝ) = ↑(10:ℕ) by norm_num, ← exp_one_pow]
    grw [← exp_one_gt_d9]; norm_num
  have h0 := layer (a := 1) (b := 0.7582) (D := 33.49)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.04)
    (by norm_num) e0 (by norm_num) (by norm_num) (weight hl (by norm_num) b0)
  have h1 := layer (a := 0.7582) (b := 0.5427) (D := 36.19)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.06)
    (by norm_num) e1 (by norm_num) (by norm_num) (weight hl (by norm_num) b1)
  have h2 := layer (a := 0.5427) (b := 0.3442) (D := 39.08)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.08)
    (by norm_num) e2 (by norm_num) (by norm_num) (weight hl (by norm_num) b2)
  have h3 := layer (a := 0.3442) (b := 0.1947) (D := 42.18)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.1)
    (by norm_num) e3 (by norm_num) (by norm_num) (weight hl (by norm_num) b3)
  have h4 := layer (a := 0.1947) (b := 0.0989) (D := 45.47)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.12)
    (by norm_num) e4 (by norm_num) (by norm_num) (weight hl (by norm_num) b4)
  have h5 := layer (a := 0.0989) (b := 0.0296) (D := 50.89)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.15)
    (by norm_num) e5 (by norm_num) (by norm_num) (weight hl (by norm_num) b5)
  have h6 := layer (a := 0.0296) (b := 0.0025) (D := 61.22)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.2)
    (by norm_num) e6 (by norm_num) (by norm_num) (weight hl (by norm_num) b6)
  have h7 := layer (a := 0.0025) (b := 0.0001) (D := 87.86)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 1.3)
    (by norm_num) e7 (by norm_num) (by norm_num) (weight hl (by norm_num) b7)
  have h8 := layer (a := 0.0001) (b := (exp (-(2 - 1) ^ 2 / 2 * L))) (D := 979.6)
    hl hs hd hS (by norm_num : (1 : ℝ) ≤ 2)
    (by norm_num) e8 (by norm_num) ht le_rfl
  have h8' : mass L 0.0001 S ≤ mass L (exp (-(2 - 1) ^ 2 / 2 * L)) S + 0.0001 * 979.6 * L ^ 3 := by
    linarith only [h8, mul_nonneg (exp_pos (-(2 - 1) ^ 2 / 2 * L)).le (pow_nonneg hp.le 3),
      pow_nonneg hp.le 3]
  linarith only [htail, h0, h1, h2, h3, h4, h5, h6, h7, h8',
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 180) hl 3]

end FKSTransfer.v1.Saddle
