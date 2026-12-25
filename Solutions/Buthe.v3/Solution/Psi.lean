/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Weighted

/-!
# A finite upper bound for Chebyshev's `ψ`

We check `lcm(1, …, n)² ≤ 2^(3n)` through `60000`, which suffices since
`3 log 2 / 2 < 1.04`. Squaring avoids rounding the exponent `3n/2` down at odd
integers, which would give a false inequality at `n = 113`.

For each block `(a, b]` we compare the LCM at `b` against the bound at `a + 1`.
Computing the block LCM separately keeps most GCDs small. Each block has length
`max 1 (a / 64)` so the initial checks are pointwise.
-/

namespace Buthe.Weighted
open Chebyshev Set

private def lcmBlock (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => Nat.lcm (lcmBlock a k) (a + k + 1)

private def covers (a m : ℕ) : Prop :=
  0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ a → i ∣ m

private theorem covers_extend {a m : ℕ} (h : covers a m) (k : ℕ) :
    covers (a + k) (Nat.lcm m (lcmBlock a k)) := by
  induction k with
  | zero => simpa [lcmBlock] using h
  | succ k ih =>
    rw [lcmBlock, ← Nat.lcm_assoc]
    refine ⟨Nat.lcm_pos ih.1 (by omega), fun i hi hi' ↦ ?_⟩
    rcases lt_or_eq_of_le hi' with hlt | rfl
    · exact dvd_trans (ih.2 i hi (by omega)) (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _

private def checkBlocks : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => Nat.ble 60000 a
  | k + 1, a, m =>
    let len := max 1 (a / 64)
    let next := Nat.lcm m (lcmBlock a len)
    Nat.ble (next ^ 2) (2 ^ (3 * (a + 1))) && checkBlocks k (a + len) next

private theorem checkBlocks_sound {k a m n : ℕ} (h : checkBlocks k a m = true)
    (hm : covers a m) (ha : a < n) (hn : n ≤ 60000) :
    (Nat.lcmUpto n) ^ 2 ≤ 2 ^ (3 * n) := by
  induction k generalizing a m with
  | zero => simp only [checkBlocks, Nat.ble_eq] at h; omega
  | succ k ih =>
    simp only [checkBlocks, Bool.and_eq_true, Nat.ble_eq] at h
    have he := covers_extend hm (max 1 (a / 64))
    rcases lt_or_ge (a + max 1 (a / 64)) n with hlt | hle
    · exact ih h.2 he hlt
    refine le_trans (Nat.pow_le_pow_left (Nat.le_of_dvd he.1 ?_) 2)
      (h.1.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    refine Finset.lcm_dvd fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact he.2 i hi.1 (hi.2.trans hle)

private theorem blocks_checked : checkBlocks 542 0 1 = true := by decide +kernel

private theorem lcmUpto_sq_le (n : ℕ) (hn : n ≤ 60000) :
    (Nat.lcmUpto n) ^ 2 ≤ 2 ^ (3 * n) := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [Nat.lcmUpto]
  · exact checkBlocks_sound blocks_checked (by simp [covers]; omega) h hn

/-- The finite-range `ψ` input for weighted cancellation. -/
theorem psiBounds : PsiBounds := by
  constructor
  rintro t ⟨ht, ht'⟩
  rw [psi_eq_psi_coe_floor, psi_eq_log_lcmUpto]
  let n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hn' : n ≤ 60000 := by exact_mod_cast hn.trans ht'
  have hpos : 0 < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  have hlog : Real.log ((Nat.lcmUpto n : ℝ) ^ 2) ≤ Real.log ((2 : ℝ) ^ (3 * n)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast lcmUpto_sq_le n hn')
  norm_num [Real.log_pow] at hlog
  linarith only [ht, hn, hlog,
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)]

end Buthe.Weighted
