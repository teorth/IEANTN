/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ZeroCountOpen.v1.Conclusions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zeroes to the left of `0.99` and the truncation error

At `T = exp (4L)` the rough bound `N(T) ≤ exp (7L)` suffices: each zero with
`Re ρ ≤ 0.99` and ordinate at least one contributes at most `exp (-9L)` per copy.
For the truncation error we absorb the polynomial factor using the cubic term of `exp L`.
-/

namespace FKSTransfer.v1
open Real IEANTN

private lemma count_le {L : ℝ} (hL : 180 ≤ L) (hr : ZeroCountOpen.v1.rvm_error_bound_open) :
    zetaN (exp (4 * L)) ≤ exp (7 * L) := by
  have hT : 1 ≤ exp (4 * L) := one_le_exp (by linarith)
  have h := (abs_le.mp (hr _ hT)).2
  rw [ZeroCount.v1.rvmMain, log_exp] at h
  have hp : 0 < exp (4 * L) / (2 * π) := by positivity
  have hu : exp (4 * L) / (2 * π) ≤ exp (4 * L) :=
    div_le_self (exp_pos _).le (by linarith [two_le_pi])
  have hl := log_le_log hp hu
  rw [log_exp] at hl
  have hm := (mul_le_mul_of_nonneg_left hl hp.le).trans
    (mul_le_mul_of_nonneg_right hu (by linarith))
  calc
    _ ≤ exp (4 * L) * (6 * L) := by
      linarith only [h, hp, hm, hL, le_mul_of_one_le_left (show 0 ≤ 2 * L by linarith) hT]
    _ ≤ exp (4 * L) * exp (3 * L) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith only [quadratic_le_exp_of_nonneg (show 0 ≤ 3 * L by linarith), sq_nonneg (3 * L - 1)]
    _ = exp (7 * L) := by rw [← exp_add]; ring_nf

/-- Contribution of the zeroes with real part at most `0.99`, counted with multiplicity. -/
theorem low {S : Finset ℂ} {L : ℝ} (hL : 180 ≤ L)
    (hS : ∀ z ∈ S, 1 ≤ z.im ∧ 0 ≤ (zetaOrder z : ℝ) ∧ z.re ≤ 0.99)
    (hmass : (∑ z ∈ S, (zetaOrder z : ℝ)) ≤ zetaN (exp (4 * L)))
    (hr : ZeroCountOpen.v1.rvm_error_bound_open) :
    (∑ z ∈ S, exp ((5.5666305 * L ^ 2) * (z.re - 1)) / z.im * (zetaOrder z : ℝ)) ≤
      exp (-2 * L) := by
  calc
    _ ≤ ∑ z ∈ S, exp (-9 * L) * (zetaOrder z : ℝ) := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      obtain ⟨hi, ho, hre⟩ := hS z hz
      apply mul_le_mul_of_nonneg_right _ ho
      refine (div_le_self (exp_pos _).le hi).trans (exp_le_exp.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left hre (show 0 ≤ 5.5666305 * L ^ 2 by positivity),
        mul_le_mul_of_nonneg_right hL (show 0 ≤ L by linarith), hL]
    _ ≤ exp (-9 * L) * exp (7 * L) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hmass.trans (count_le hL hr)) (exp_pos _).le
    _ = exp (-2 * L) := by rw [← exp_add]; ring_nf

/-- The truncation height lies in the required range and the remainder is at most `exp (-2L)`. -/
theorem truncation {L : ℝ} (hL : 180 ≤ L) :
    3 * (5.5666305 * L ^ 2) < exp (4 * L) ∧
    exp (4 * L) < Real.sqrt (exp (5.5666305 * L ^ 2)) / 3 ∧
    2 * (5.5666305 * L ^ 2) ^ 2 / exp (4 * L) ≤ exp (-2 * L) := by
  have h0 : 0 < L := by linarith
  have hpoly : 3 * (5.5666305 * L ^ 2) ≤ exp L := by
    have h := pow_div_factorial_le_exp L h0.le 3
    norm_num [Nat.factorial] at h
    linarith only [h, mul_le_mul_of_nonneg_right hL (sq_nonneg L), sq_nonneg L]
  refine ⟨hpoly.trans_lt (exp_lt_exp.mpr (by linarith)), ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), sqrt_eq_rpow, ← exp_mul]
    calc
      _ ≤ exp (4 * L) * exp L := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp L])
        (exp_pos _).le
      _ < _ := by rw [← exp_add, exp_lt_exp]; nlinarith
  · rw [div_le_iff₀ (exp_pos _), ← exp_add, show -2 * L + 4 * L = L + L by ring, exp_add, ← sq]
    exact le_trans (by nlinarith only [sq_nonneg (5.5666305 * L ^ 2)])
      (pow_le_pow_left₀ (by positivity) hpoly 2)

end FKSTransfer.v1
