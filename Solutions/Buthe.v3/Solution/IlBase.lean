/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Arithmetic

set_option maxHeartbeats 800000 in
/-- The constant in `ilog` rounds `scale * log 2` down. -/
theorem ilog_two :
    762123384785 / (scale : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ 762123384786 / (scale : ℝ) := by
  have hl := Real.sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 14
  have hu := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 14
  norm_num [Finset.sum_range_succ, scale] at hl hu ⊢
  constructor <;> linarith

/-- Reduce the argument by the largest power of two not exceeding `n`. -/
theorem ilog_reduce (n : ℕ) (hn : 1 ≤ n) :
    let k := n.log2
    let z := ((n - 2^k : ℕ) : ℝ) / ((n + 2^k : ℕ) : ℝ)
    z ≤ 1/3 ∧ Real.log n = k * Real.log 2 + Real.log ((1+z)/(1-z)) := by
  let k := n.log2
  have hl : 2^k ≤ n := Nat.log2_self_le (by omega)
  have hu : n < 2^k * 2 := by rw [← pow_succ]; exact Nat.lt_log2_self
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hu' : (n:ℝ) < 2^k * 2 := by exact_mod_cast hu
  dsimp only
  rw [Nat.cast_sub hl, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  change ((n:ℝ) - 2^k) / (n + 2^k) ≤ 1/3 ∧ _
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have h : (1 + ((n:ℝ) - 2^k) / (n + 2^k)) / (1 - ((n:ℝ) - 2^k) / (n + 2^k)) = (n:ℝ) / 2^k := by
      have ht : 0 < 1 - ((n:ℝ) - 2^k) / (n + 2^k) := by
        rw [sub_pos, div_lt_iff₀ (by positivity)]
        linarith [show (0:ℝ) < 2^k by positivity]
      rw [div_eq_div_iff ht.ne' (by positivity)]
      field_simp
      ring
    rw [h, Real.log_div hn'.ne' (by positivity), Real.log_pow]
    exact (add_sub_cancel _ _).symm

end Arithmetic
