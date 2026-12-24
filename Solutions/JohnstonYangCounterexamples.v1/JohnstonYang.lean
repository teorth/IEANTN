/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import LogIntegral
import Primes
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.JohnstonYang.v1.Conclusions

/-!
# The `θ` and `π` lines of Johnston and Yang's Theorem 1.4 are false

`θ` at `x = 28`, and `π − li` at `x = 28.9`.
-/

open Real MeasureTheory Set ButheNumerics.v2.Dev

namespace JohnstonYangCounterexamples.v1.JohnstonYang

/-! ### The `θ` line, (1.8), at `x = 28` -/

theorem primorial_28 : primorial 28 = 223092870 := by
  rw [primorial, filter_prime]
  decide +kernel

/-- `θ(28) ≤ 27.75 log 2`, from `223092870 ^ 20 ≤ 2 ^ 555`. -/
theorem theta_28_le : Chebyshev.theta 28 ≤ 555 / 20 * log 2 := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_ofNat, primorial_28]
  have h : (20 : ℝ) * log (223092870 : ℝ) ≤ 555 * log 2 := by
    calc (20 : ℝ) * log (223092870 : ℝ) = log ((223092870 : ℝ) ^ 20) := by rw [log_pow]; norm_num
      _ ≤ log ((2 : ℝ) ^ 555) :=
          log_le_log (by positivity)
            (by exact_mod_cast (by decide +kernel : (223092870 : ℕ) ^ 20 ≤ 2 ^ 555))
      _ = 555 * log 2 := by rw [log_pow]; norm_num
  push_cast
  linarith

/-- `log 28 ≤ 4.85 log 2`, from `28 ^ 20 ≤ 2 ^ 97`. -/
theorem log_28_le : log 28 ≤ 97 / 20 * log 2 := by
  have h : (20 : ℝ) * log 28 ≤ 97 * log 2 := by
    calc (20 : ℝ) * log 28 = log ((28 : ℝ) ^ 20) := by rw [log_pow]; norm_num
      _ ≤ log ((2 : ℝ) ^ 97) := log_le_log (by positivity) (by norm_num)
      _ = 97 * log 2 := by rw [log_pow]; norm_num
  linarith

theorem one_le_log_28 : 1 ≤ log 28 := by
  have h : 2 * log 2 ≤ log 28 := by
    calc 2 * log 2 = log ((2 : ℝ) ^ 2) := by rw [log_pow]; norm_num
      _ ≤ log 28 := log_le_log (by positivity) (by norm_num)
  linarith [log_two_gt_d9]

/-- The `θ` line of Theorem 1.4 fails at `x = 28`: `|θ(28) − 28| ≥ 8.76`, while the right side is at
most `0.027 · 28 · (log 28)² < 8.55` once the exponential factor is dropped. -/
theorem not_theorem_1_4_theta : ¬ JohnstonYang.v1.theorem_1_4_theta := by
  intro h
  have h28 := h 28 (by norm_num)
  simp only [IEANTN.Eθ] at h28
  have hL1 := one_le_log_28
  have hL2 : log 28 ≤ 3.362 := by linarith [log_28_le, log_two_lt_d9]
  have hpow : (log 28) ^ (1.801 : ℝ) ≤ 11.304 := by
    calc (log 28) ^ (1.801 : ℝ) ≤ (log 28) ^ (2 : ℝ) :=
          rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = (log 28) ^ 2 := rpow_two _
      _ ≤ 11.304 := by nlinarith
  have hpow0 : 0 ≤ (log 28) ^ (1.801 : ℝ) := rpow_nonneg (by linarith) _
  have hA : 0 ≤ (log 28) ^ ((3 : ℝ) / 5) := rpow_nonneg (by linarith) _
  have hB : 0 ≤ (log (log 28)) ^ ((1 : ℝ) / 5) := rpow_nonneg (log_nonneg hL1) _
  have hexp : exp (-0.1853 * (log 28) ^ ((3 : ℝ) / 5) / (log (log 28)) ^ ((1 : ℝ) / 5)) ≤ 1 := by
    rw [exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hB
  have hexp0 := exp_pos (-0.1853 * (log 28) ^ ((3 : ℝ) / 5) / (log (log 28)) ^ ((1 : ℝ) / 5))
  have hrhs : 0.027 * (log 28) ^ (1.801 : ℝ) *
      exp (-0.1853 * (log 28) ^ ((3 : ℝ) / 5) / (log (log 28)) ^ ((1 : ℝ) / 5)) ≤ 0.30521 := by
    calc 0.027 * (log 28) ^ (1.801 : ℝ) *
          exp (-0.1853 * (log 28) ^ ((3 : ℝ) / 5) / (log (log 28)) ^ ((1 : ℝ) / 5))
        ≤ 0.027 * (log 28) ^ (1.801 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 0.30521 := by nlinarith
  have hlhs : 8.76 ≤ |Chebyshev.theta 28 - 28| := by
    have := neg_abs_le (Chebyshev.theta 28 - 28)
    linarith [theta_28_le, log_two_lt_d9]
  rw [div_le_iff₀ (by norm_num)] at h28
  linarith

/-! ### The `π` line, (1.9) read with `li`, at `x = 28.9` -/

theorem primeCounting_28_9 : IEANTN.primeCounting 28.9 = 9 := by
  have hf : ⌊(28.9 : ℝ)⌋₊ = 28 := by rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hp : Nat.primeCounting 28 = 9 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, filter_prime]
    decide +kernel
  rw [IEANTN.primeCounting, hf, hp]
  norm_num

/-- `Li(28.9) > 11.54`, by the midpoint rule on eight blocks with midpoints
`9/4, 3, 4, 6, 9, 12, 16` and `23.7 ≤ 24`. The true value is `11.6523`. -/
theorem Li_28_9_gt : (11.54 : ℝ) < IEANTN.Li 28.9 := by
  have hl2 := log_two_lt_d9
  have hl2' := log_two_gt_d9
  have hl3 := log_three_le
  have hint : ∀ a b : ℝ, 1 < a → a ≤ b → IntervalIntegrable (fun t ↦ 1 / log t) volume a b :=
    fun a b ha hab ↦ ContinuousOn.intervalIntegrable fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      exact (continuousAt_const.div (continuousAt_log (by linarith [ht.1]))
        (log_pos (by linarith [ht.1])).ne').continuousWithinAt
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have l6 : log 6 = log 2 + log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
  have l12 : log 12 = 2 * log 2 + log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, log_mul (by norm_num) (by norm_num), l4]
  have l16 : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have l24 : log 24 = 3 * log 2 + log 3 := by
    rw [show (24 : ℝ) = 2 ^ 3 * 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have b1 := midpoint_le_integral (a := 2) (b := 2.5)
    (c := 2 * ((3 * 0.6931471808 + 1 / 8) / 2) - 2 * 0.6931471803) (by norm_num) (by norm_num) (by
      rw [show ((2 : ℝ) + 2.5) / 2 = 9 / 4 by norm_num, log_div (by norm_num) (by norm_num), l9, l4]
      linarith)
  have b2 := midpoint_le_integral (a := 2.5) (b := 3.5) (c := (3 * 0.6931471808 + 1 / 8) / 2)
    (by norm_num) (by norm_num) (by rw [show ((2.5 : ℝ) + 3.5) / 2 = 3 by norm_num]; linarith)
  have b3 := midpoint_le_integral (a := 3.5) (b := 4.5) (c := 2 * 0.6931471808)
    (by norm_num) (by norm_num) (by rw [show ((3.5 : ℝ) + 4.5) / 2 = 4 by norm_num, l4]; linarith)
  have b4 := midpoint_le_integral (a := 4.5) (b := 7.5)
    (c := 0.6931471808 + (3 * 0.6931471808 + 1 / 8) / 2)
    (by norm_num) (by norm_num) (by rw [show ((4.5 : ℝ) + 7.5) / 2 = 6 by norm_num, l6]; linarith)
  have b5 := midpoint_le_integral (a := 7.5) (b := 10.5) (c := 2 * ((3 * 0.6931471808 + 1 / 8) / 2))
    (by norm_num) (by norm_num) (by rw [show ((7.5 : ℝ) + 10.5) / 2 = 9 by norm_num, l9]; linarith)
  have b6 := midpoint_le_integral (a := 10.5) (b := 13.5)
    (c := 2 * 0.6931471808 + (3 * 0.6931471808 + 1 / 8) / 2)
    (by norm_num) (by norm_num) (by rw [show ((10.5 : ℝ) + 13.5) / 2 = 12 by norm_num, l12]; linarith)
  have b7 := midpoint_le_integral (a := 13.5) (b := 18.5) (c := 4 * 0.6931471808)
    (by norm_num) (by norm_num) (by rw [show ((13.5 : ℝ) + 18.5) / 2 = 16 by norm_num, l16]; linarith)
  have b8 := midpoint_le_integral (a := 18.5) (b := 28.9)
    (c := 3 * 0.6931471808 + (3 * 0.6931471808 + 1 / 8) / 2)
    (by norm_num) (by norm_num) (by
      calc log ((18.5 + 28.9) / 2) ≤ log 24 := log_le_log (by norm_num) (by norm_num)
        _ ≤ _ := by rw [l24]; linarith)
  rw [IEANTN.Li,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 18.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 13.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 10.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 7.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 4.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 3.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num)),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 2.5)
      (hint _ _ (by norm_num) (by norm_num)) (hint _ _ (by norm_num) (by norm_num))]
  norm_num at b1 b2 b3 b4 b5 b6 b7 b8 ⊢
  linarith

/-- The right side of (1.9) at `x = 28.9` is below `2.34`: the exponential factor is at most `1`,
and `(log x)^0.801 = log x / (log x)^0.199 ≤ 5 log 2 / 1.199`, since `3 ≤ log x ≤ 5 log 2`. -/
theorem rhs_28_9_lt :
    0.028 * 28.9 * log 28.9 ^ (0.801 : ℝ) *
      exp (-0.1853 * log 28.9 ^ ((3 : ℝ) / 5) / log (log 28.9) ^ ((1 : ℝ) / 5)) < 2.34 := by
  set L := log 28.9 with hLdef
  have hl2 := log_two_lt_d9
  have he := exp_one_lt_d9
  have hL3 : 3 ≤ L := by
    rw [hLdef, le_log_iff_exp_le (by norm_num), show (3 : ℝ) = (3 : ℕ) by norm_num,
      ← exp_one_pow]
    calc exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
      _ ≤ 28.9 := by norm_num
  have hL5 : L ≤ 5 * log 2 := by
    calc L ≤ log ((2 : ℝ) ^ 5) := log_le_log (by norm_num) (by norm_num)
      _ = 5 * log 2 := by rw [log_pow]; norm_num
  have hL0 : 0 < L := by linarith
  have hlogL : 1 ≤ log L := by
    rw [le_log_iff_exp_le hL0]; linarith
  have h199 : (1.199 : ℝ) ≤ L ^ (0.199 : ℝ) := by
    rw [rpow_def_of_pos hL0]
    have := add_one_le_exp (log L * 0.199)
    nlinarith
  have hsplit : L ^ (0.801 : ℝ) * L ^ (0.199 : ℝ) = L := by
    rw [← rpow_add hL0]; norm_num
  have hpow : L ^ (0.801 : ℝ) ≤ 5 * 0.6931471808 / 1.199 := by
    rw [le_div_iff₀ (by norm_num)]
    have h0 : 0 ≤ L ^ (0.801 : ℝ) := rpow_nonneg hL0.le _
    nlinarith
  have hA : 0 ≤ L ^ ((3 : ℝ) / 5) := rpow_nonneg hL0.le _
  have hB : 0 ≤ log L ^ ((1 : ℝ) / 5) := rpow_nonneg (by linarith) _
  have hexp : exp (-0.1853 * L ^ ((3 : ℝ) / 5) / log L ^ ((1 : ℝ) / 5)) ≤ 1 := by
    rw [exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hB
  have h0 : 0 ≤ L ^ (0.801 : ℝ) := rpow_nonneg hL0.le _
  calc 0.028 * 28.9 * L ^ (0.801 : ℝ) * exp (-0.1853 * L ^ ((3 : ℝ) / 5) / log L ^ ((1 : ℝ) / 5))
      ≤ 0.028 * 28.9 * L ^ (0.801 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < 2.34 := by nlinarith

/-- The `π` line of Theorem 1.4, read with `li`, fails at `x = 28.9`:
`li(28.9) − π(28.9) ≥ Li(28.9) − 9 > 2.54`, against a right side below `2.34`. -/
theorem not_theorem_1_4_pi : ¬ JohnstonYang.v1.theorem_1_4_pi := by
  intro h
  have hx := h 28.9 (by norm_num)
  rw [primeCounting_28_9] at hx
  have hli := Li_le_li (x := 28.9) (by norm_num)
  have := neg_abs_le ((9 : ℝ) - IEANTN.li 28.9)
  linarith [Li_28_9_gt, rhs_28_9_lt]

end JohnstonYangCounterexamples.v1.JohnstonYang
