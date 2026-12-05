/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Håkon Xue-Lønmo
-/
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace RS1962Theorem5

open Real

lemma log_681_lt : log 681 < (65237 : ℝ) / 10000 := by
  have h := log_le_sub_one_of_pos (show (0 : ℝ) < 681 / 675 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at h
  have he : log (675 : ℝ) = 3 * log 3 + 2 * log 5 := by
    have hn : (675 : ℝ) = 3 ^ 3 * 5 ^ 2 := by norm_num
    rw [hn, log_mul (by positivity) (by positivity), log_pow, log_pow]
    norm_num
  rw [he] at h
  linarith [log_three_lt_d9, log_five_lt_d9]

lemma four_log_lt_sqrt (x : ℝ) (hx : 681 ≤ x) : 4 * log x < sqrt x := by
  have h681 : 4 * log (681 : ℝ) < sqrt 681 := by
    have hs : (26095 : ℝ) / 1000 < sqrt 681 := by
      rw [lt_sqrt (by norm_num)]
      norm_num
    linarith [log_681_lt]
  have he : exp 2 ≤ (681 : ℝ) := by
    have h := exp_one_lt_three
    have hp := exp_pos (1 : ℝ)
    have heq : exp (2 : ℝ) = exp 1 * exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    rw [heq]
    nlinarith
  have h := log_div_sqrt_antitoneOn he (he.trans hx) hx
  have hs0 : (0 : ℝ) < sqrt 681 := by positivity
  have hsx : 0 < sqrt x := sqrt_pos.2 (by linarith)
  have hb : log (681 : ℝ) / sqrt 681 < 1 / 4 := by
    apply (div_lt_iff₀ hs0).2
    linarith
  have hh := (div_lt_iff₀ hsx).1 (h.trans_lt hb)
  linarith

lemma theorem20_upper (B S x : ℝ) (hx : 681 ≤ x)
    (h : S < log (log x) + B + 2 / (sqrt x * log x)) :
    S < log (log x) + B + 1 / (2 * log x ^ 2) := by
  have hL : 0 < log x := log_pos (by linarith)
  have hs : 0 < sqrt x := sqrt_pos.2 (by linarith)
  have hc : 2 / (sqrt x * log x) < 1 / (2 * log x ^ 2) := by
    apply (div_lt_div_iff₀ (mul_pos hs hL) (by positivity)).2
    nlinarith [mul_pos hL (sub_pos.2 (four_log_lt_sqrt x hx))]
  linarith

lemma lemma13_bounds (B S x : ℝ) (hx : 1 < x)
    (h : |S - log (log x) - B| <
      log (1 + 1 / (2 * log x ^ 2)) - 1.02 / ((x - 1) * log x)) :
    log (log x) + B - 1 / (2 * log x ^ 2) < S ∧
      S < log (log x) + B + 1 / (2 * log x ^ 2) := by
  have hL : 0 < log x := log_pos hx
  have ht : 0 < 1 / (2 * log x ^ 2) := by positivity
  have hc : 0 < 1.02 / ((x - 1) * log x) := by positivity
  have hlog := log_lt_sub_one_of_pos (show 0 < 1 + 1 / (2 * log x ^ 2) by positivity)
    (show 1 + 1 / (2 * log x ^ 2) ≠ 1 by linarith)
  have ha : |S - log (log x) - B| < 1 / (2 * log x ^ 2) := by linarith
  rcases abs_lt.mp ha with ⟨hl, hu⟩
  constructor <;> linarith

end RS1962Theorem5
