/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
module

public import Mathlib

@[expose] public section

/-!
Three facts about `∑_{k ≤ x} log k` that the lab's Mathlib provides and this one does not:
the sum is `log ⌊x⌋!`, and for `x ≥ 1` it lies between `x log x - x - log x + 1` and
`x log x - x + log x + 1`. Proved here for the port.
-/

open Finset

namespace Real

theorem sum_log_eq_log_factorial (n : ℕ) :
    ∑ k ∈ Ioc 0 n, Real.log k = Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), add_comm]

/-- `log(n + 1) - log n ≥ 1 / (n + 1)` and `≤ 1 / n`. -/
private theorem log_succ_sub (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n ∧
      Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < n + 1 := by positivity
  constructor
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / (n + 1) by positivity)
    rw [Real.log_div hn0.ne' h1.ne'] at this
    have e : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by field_simp; ring
    linarith
  · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / n by positivity)
    rw [Real.log_div h1.ne' hn0.ne'] at this
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith

private theorem log_factorial_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ Real.log (N.factorial : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨-, hb⟩ := log_succ_sub n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have hm : (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 1 := by
      calc (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ n * (1 / n) :=
            mul_le_mul_of_nonneg_left hb hn0.le
        _ = 1 := by field_simp
    nlinarith

private theorem log_factorial_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N.factorial : ℝ) ≤ ((N : ℝ) + 1) * Real.log N - N + 1 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨ha, -⟩ := log_succ_sub n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    have hm : 1 ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) := by
      calc (1 : ℝ) = (n + 1) * (1 / (n + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith

theorem le_sum_log {x : ℝ} (hx : 1 ≤ x) :
    x * Real.log x - x - Real.log x + 1 ≤ ∑ k ∈ Ioc 0 ⌊x⌋₊, Real.log k := by
  rw [sum_log_eq_log_factorial]
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hfac := log_factorial_ge N hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  -- `log x ≤ log N + (x - N) / N`
  have hlx : Real.log x ≤ Real.log N + (x - N) / N := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / N by positivity)
    rw [Real.log_div (by linarith) hN0.ne'] at this
    have e : x / N - 1 = (x - N) / N := by field_simp
    linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  set t := x - N with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t < 1 := by linarith
  have hx1 : 0 ≤ x - 1 := by linarith
  have key : (x - 1) * Real.log x ≤ (x - 1) * (Real.log N + t / N) :=
    mul_le_mul_of_nonneg_left (by rw [ht]; exact hlx) hx1
  have hprod : 0 ≤ (1 - t) * (Real.log N + t / N) := by
    apply mul_nonneg (by linarith)
    have : 0 ≤ t / N := div_nonneg ht0 hN0.le
    linarith
  have htN : t / N * N = t := by field_simp
  have hxe : x = N + t := by rw [ht]; ring
  rw [hxe] at key ⊢
  nlinarith [key, hprod, hfac, htN]

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ k ∈ Ioc 0 ⌊x⌋₊, Real.log k ≤ x * Real.log x - x + Real.log x + 1 := by
  rw [sum_log_eq_log_factorial]
  set N := ⌊x⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hfac := log_factorial_le N hN
  have hx0 : 0 < x := by linarith
  -- `log x - log N ≥ 1 - N / x`
  have hlx : 1 - N / x ≤ Real.log x - Real.log N := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N / x by positivity)
    rw [Real.log_div hN0.ne' hx0.ne'] at this
    linarith
  have h2 : ((N : ℝ) + 1) * (1 - N / x) ≥ x - N := by
    have e : ((N : ℝ) + 1) * (1 - N / x) = (N + 1) * (x - N) / x := by field_simp
    rw [e, ge_iff_le, le_div_iff₀ hx0]
    nlinarith
  have h3 : ((N : ℝ) + 1) * (1 - N / x) ≤ ((N : ℝ) + 1) * (Real.log x - Real.log N) :=
    mul_le_mul_of_nonneg_left hlx (by positivity)
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h4 : ((N : ℝ) + 1) * Real.log x ≤ (x + 1) * Real.log x :=
    mul_le_mul_of_nonneg_right (by linarith) hlx0
  nlinarith

end Real
