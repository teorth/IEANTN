/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Solution.Arithmetic
import Solution.IlBase
import Solution.IlRound
import Solution.IlTail

namespace Arithmetic

private theorem binary_part (k : ℕ) (hk : k < 26) :
    let r := 762123384785 * (k : ℝ) / scale
    r ≤ k * Real.log 2 ∧ k * Real.log 2 ≤ r + 25 / scale := by
  have hk' : (k : ℝ) ≤ 25 := by exact_mod_cast (show k ≤ 25 by omega)
  have h0 : (0:ℝ) ≤ k := by positivity
  have hl := mul_le_mul_of_nonneg_left ilog_two.1 h0
  have hu := mul_le_mul_of_nonneg_left ilog_two.2 h0
  dsimp only
  norm_num [scale] at hl hu ⊢
  constructor <;> linarith only [hl, hu, hk']

/-- Certified one-sided fixed-point error for the logarithm in `Arithmetic.Valid`. -/
theorem ilog_bound (n : ℕ) (hn : 1 ≤ n) (hu : n < 2^26) :
    (ilog n : ℝ) / scale ≤ Real.log n ∧ Real.log n ≤ (ilog n : ℝ) / scale + 1/(10:ℝ)^9 := by
  let k := n.log2
  let a := n - 2^k
  let b := n + 2^k
  let z := (a:ℝ) / b
  have hk : k < 26 := (Nat.log2_lt (by omega)).mpr hu
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨hz, he⟩ := ilog_reduce n hn
  obtain ⟨bl, bu⟩ := binary_part k hk
  obtain ⟨rl, ru⟩ := ilog_round a b hb hz
  obtain ⟨tl, tu⟩ := ilog_tail z (by unfold z; positivity) hz
  have budget : 25 / (scale:ℝ) + 20 / scale + 4/(10:ℝ)^10 ≤ 1/(10:ℝ)^9 := by
    norm_num [scale]
  rw [he]
  unfold ilog
  dsimp only
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_div]
  constructor
  · exact add_le_add bl (rl.trans tl)
  · refine (add_le_add bu (tu.trans (add_le_add_left ru _))).trans ?_
    linarith only [budget]

end Arithmetic
