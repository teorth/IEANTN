/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace RS1962SevenScalar
open Real

/-- A polynomial budget valid on the whole logarithmic half-line. -/
theorem exp_half_gt_quartic {L : ℝ} (hL : 18 ≤ L) :
    (8000 / 18 ^ 4 : ℝ) * L ^ 4 < exp (L / 2) := by
  have hpos : 0 < L := by linarith
  have he1 : (2.718 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  have h9 : (8000 : ℝ) < exp 9 := by
    have hpow : (2.718 : ℝ) ^ 9 < exp 1 ^ 9 := by gcongr
    have he : exp (9 : ℝ) = exp 1 ^ 9 := by simpa using exp_nat_mul 1 9
    rw [he]
    norm_num at hpow ⊢
    linarith
  have hs : L / 18 ≤ exp ((L - 18) / 8) := by
    have := add_one_le_exp ((L - 18) / 8)
    linarith
  have hpow : (L / 18) ^ 4 ≤ exp ((L - 18) / 8) ^ 4 := by gcongr
  have he : exp ((L - 18) / 8) ^ 4 = exp ((L - 18) / 2) := by
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [he] at hpow
  calc
    (8000 / 18 ^ 4 : ℝ) * L ^ 4 = 8000 * (L / 18) ^ 4 := by ring
    _ < exp 9 * (L / 18) ^ 4 := mul_lt_mul_of_pos_right h9 (by positivity)
    _ ≤ exp 9 * exp ((L - 18) / 2) := mul_le_mul_of_nonneg_left hpow (exp_pos _).le
    _ = exp (L / 2) := by rw [← exp_add]; congr 1; ring

/-- The elementary seven-sqrt correction fits the existing theta-tail API. -/
theorem theta_coefficient_budget {L : ℝ} (hL : 18 ≤ L) :
    exp (-(L / 2)) * (L ^ 2 / (8 * Real.pi) + 7) < (6 / 7 : ℝ) / L ^ 2 := by
  have hpos : 0 < L := by linarith
  have hsq : 0 < L ^ 2 := sq_pos_of_pos hpos
  have hp : L ^ 2 / (8 * Real.pi) < L ^ 2 / 24 := by
    apply div_lt_div_of_pos_left hsq (by norm_num)
    nlinarith [pi_gt_three]
  have hc : L ^ 2 / (8 * Real.pi) + 7 < (13 / 200 : ℝ) * L ^ 2 := by
    nlinarith [sq_nonneg (L - 18)]
  have he := exp_half_gt_quartic hL
  have hb : L ^ 2 * (L ^ 2 / (8 * Real.pi) + 7) < (6 / 7 : ℝ) * exp (L / 2) := by
    have hm := mul_lt_mul_of_pos_left hc hsq
    nlinarith [sq_pos_of_pos hsq]
  rw [exp_neg, mul_comm, mul_inv_lt_iff₀ (exp_pos _)]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hsq]
  nlinarith

/-- The original corrected logarithmic radius dominates a uniform rational budget. -/
theorem radius_gt_budget {L : ℝ} (hL : 18 ≤ L) :
    (247 / 500 : ℝ) / L ^ 2 <
      log (1 + 1 / (2 * L ^ 2)) - (51 / 50 : ℝ) / ((exp L - 1) * L) := by
  have hpos : 0 < L := by linarith
  have hsq : 0 < L ^ 2 := sq_pos_of_pos hpos
  have hlog := le_log_one_add_of_nonneg (show 0 ≤ 1 / (2 * L ^ 2) by positivity)
  have hl : (499 / 1000 : ℝ) / L ^ 2 <
      2 * (1 / (2 * L ^ 2)) / (1 / (2 * L ^ 2) + 2) := by
    apply (lt_div_iff₀ (by positivity : 0 < 1 / (2 * L ^ 2) + 2)).2
    field_simp
    nlinarith [sq_nonneg (L - 18)]
  have he := pow_div_factorial_le_exp L hpos.le 4
  norm_num [Nat.factorial] at he
  have hcube : (18 : ℝ) ^ 3 ≤ L ^ 3 := by gcongr
  have hexp : 204 * L < exp L - 1 := by
    have hm := mul_le_mul_of_nonneg_right hcube hpos.le
    norm_num at hm
    nlinarith
  have hexp0 : 0 < exp L - 1 := by linarith
  have hc : (51 / 50 : ℝ) / ((exp L - 1) * L) < 1 / (200 * L ^ 2) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_lt_mul_of_pos_right hexp hpos]
  have hid : (499 / 1000 : ℝ) / L ^ 2 - 1 / (200 * L ^ 2) =
      (247 / 500 : ℝ) / L ^ 2 := by ring
  linarith

/-- Uniform strict comparison for the already proved theta-tail integral. -/
theorem tail_lt_original_radius {L : ℝ} (hL : 18 ≤ L) :
    (6 / 7 : ℝ) / (2 * L ^ 2) + 4 * (6 / 7 : ℝ) / (3 * L ^ 3) <
      log (1 + 1 / (2 * L ^ 2)) - (51 / 50 : ℝ) / ((exp L - 1) * L) := by
  have hpos : 0 < L := by linarith
  have ht : (6 / 7 : ℝ) / (2 * L ^ 2) + 4 * (6 / 7 : ℝ) / (3 * L ^ 3) ≤
      (31 / 63 : ℝ) / L ^ 2 := by
    field_simp
    nlinarith
  have hm : (31 / 63 : ℝ) / L ^ 2 < (247 / 500 : ℝ) / L ^ 2 := by
    apply div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hpos)
  exact ht.trans_lt (hm.trans (radius_gt_budget hL))

#print axioms exp_half_gt_quartic
#print axioms theta_coefficient_budget
#print axioms radius_gt_budget
#print axioms tail_lt_original_radius
end RS1962SevenScalar
