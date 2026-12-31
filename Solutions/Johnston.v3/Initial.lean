/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.PrimeCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

open IEANTN Real

namespace Johnston.v3

/-- Group the primes into three ranges, with each endpoint count small enough for
`π(x) log x < x + √x log² x` by AM-GM. -/
private lemma initial_count {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 100) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ^ 2 < 4 * x * √x := by
  have h (n : ℕ) (hn : x ≤ n) :
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ^ 2 ≤ (Nat.primeCounting n : ℝ) ^ 2 := by
    gcongr
    exact Nat.monotone_primeCounting (Nat.floor_le_of_le hn)
  have hx0 : 0 ≤ x := by linarith
  rcases le_or_gt x 9 with h9 | h9
  · refine (h 9 (by norm_num; exact h9)).trans_lt ?_
    rw [show Nat.primeCounting 9 = 4 by decide]
    have hs : 1.5 ≤ √x := (le_sqrt (by norm_num) hx0).2 (by linarith)
    norm_num
    nlinarith
  rcases le_or_gt x 30 with h30 | h30
  · refine (h 30 (by norm_num; exact h30)).trans_lt ?_
    rw [show Nat.primeCounting 30 = 10 by decide +kernel]
    have hs : 3 ≤ √x := (le_sqrt (by norm_num) hx0).2 (by linarith)
    norm_num
    nlinarith
  refine (h 100 (by norm_num; exact hu)).trans_lt ?_
  rw [show Nat.primeCounting 100 = 25 by decide +kernel]
  have hs : 5.4 ≤ √x := (le_sqrt (by norm_num) hx0).2 (by linarith)
  norm_num
  nlinarith

private lemma initial_psi_upper {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 100) :
    Chebyshev.psi x < x + √x * log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  refine (Chebyshev.psi_le_primeCounting_mul_log' x).trans_lt ?_
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow]
  apply (mul_lt_mul_of_pos_right (initial_count hx hu) (pow_pos hl 2)).trans_le
  nlinarith only [sq_nonneg (x - √x * log x ^ 2)]

private lemma initial_log_six : 1.79 < log 6 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith [log_two_gt_d9, log_three_gt_d9]

/-- Above six, the error allowance exceeds `x` itself. -/
private lemma initial_log_sq {x : ℝ} (hx : 6 ≤ x) (hu : x ≤ 100) :
    √x < log x ^ 2 := by
  have h (a b : ℝ) (ha : 0 < a) (hab : b < log a) (hl : a ≤ x)
      (hb : 0 ≤ b) (hr : x ≤ (b ^ 2) ^ 2) : √x < log x ^ 2 := by
    exact (sqrt_le_iff.mpr ⟨sq_nonneg b, hr⟩).trans_lt
      ((sq_lt_sq₀ hb (log_nonneg (by linarith))).2 (hab.trans_le (log_le_log ha hl)))
  rcases le_or_gt x 10 with h10 | h10
  · exact h 6 1.79 (by norm_num) initial_log_six hx (by norm_num) (by linarith)
  rcases le_or_gt x 16 with h16 | h16
  · refine h (3 ^ 2) 2 (by norm_num) ?_ (by linarith) (by norm_num) (by linarith)
    rw [log_pow]
    norm_num
    linarith [log_three_gt_d9]
  rcases le_or_gt x 49 with h49 | h49
  · refine h (2 ^ 4) 2.7 (by norm_num) ?_ (by linarith) (by norm_num) (by linarith)
    rw [log_pow]
    norm_num
    linarith [log_two_gt_d9]
  refine h (6 ^ 2) 3.5 (by norm_num) ?_ (by linarith) (by norm_num) (by linarith)
  rw [log_pow]
  norm_num
  linarith [initial_log_six]

private lemma initial_theta_lower {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 100) :
    x < Chebyshev.theta x + √x * log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  rcases le_or_gt 6 x with h6 | h6
  · have h := mul_lt_mul_of_pos_left (initial_log_sq h6 hu) (sqrt_pos.2 hx0)
    rw [mul_self_sqrt hx0.le] at h
    exact h.trans_le (le_add_of_nonneg_left (Chebyshev.theta_nonneg x))
  have ht : 1.79 < Chebyshev.theta x := by
    apply lt_of_lt_of_le _ (Chebyshev.theta_mono hx)
    rw [Chebyshev.theta_eq_log_primorial, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num,
      show primorial 3 = 6 by decide]
    exact_mod_cast initial_log_six
  have hs := sqrt_nonneg x
  have he := sq_sqrt hx0.le
  rcases le_or_gt x 4 with h4 | h4
  · have hu' : √x ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have hl : 1.09 < log x := by
      linarith [log_three_gt_d9, log_le_log (by norm_num : (0 : ℝ) < 3) hx]
    have hl' : 1.18 ≤ log x ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hl' hs]
  have hu' : √x ≤ 2.5 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hl : 1.38 < log x := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (show 2 ^ 2 ≤ x by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith [log_two_gt_d9]
  have hl' : 1.9 ≤ log x ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hl' hs]

lemma initial {x : ℝ} (hx : 3 ≤ x) (hu : x ≤ 100) :
    |Chebyshev.psi x - x| < √x * log x ^ 2 ∧ |Chebyshev.theta x - x| < √x * log x ^ 2 := by
  have hl := initial_theta_lower hx hu
  have hr := initial_psi_upper hx hu
  have h := Chebyshev.theta_le_psi x
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

end Johnston.v3
