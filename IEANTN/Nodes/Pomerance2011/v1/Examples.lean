/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import IEANTN.Nodes.Pomerance2011.v1.Conclusions

/-!
# Examples for `Pomerance2011.v1`
-/

namespace Pomerance2011.v1.Examples

open Real

/-- For an even character, pairing `a` with `-a` on `[-N, N]` doubles the initial sum
since `χ(0) = 0`. This halves the bound for initial sums. -/
example (h : theorem_1_even) (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (he : χ.Even) (N : ℕ) :
    ‖∑ a ∈ Finset.range (N + 1), χ (a : ZMod q)‖ ≤
      1 / π ^ 2 * √q * log q + 2 / π ^ 2 * √q * log (log q) + 3 / 4 * √q := by
  have hf : Function.Even (fun a : ℤ => χ (a : ZMod q)) := by
    intro a
    simp only [Int.cast_neg, he.eval_neg]
  have hb := h q hq χ hp he (-N) N
  rw [Finset.sum_Icc_of_even_eq_range hf N] at hb
  norm_num [χ.map_zero' hq.ne', nsmul_eq_mul, norm_mul] at hb
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  exact hb.trans_eq (by ring)

/-- The odd bound limits the length of a run of any fixed value of modulus one.
Both endpoints count, so the length is `N - M + 1`. -/
example (h : theorem_1_odd) (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (ho : χ (-1) = -1)
    (M N : ℤ) (hMN : M ≤ N) (z : ℂ) (hz : ‖z‖ = 1)
    (hrun : ∀ a ∈ Finset.Icc M N, χ (a : ZMod q) = z) :
    (N : ℝ) - M + 1 ≤ 1 / (2 * π) * √q * log q + 1 / π * √q * log (log q) + √q := by
  have hb := h q hq χ hp ho M N
  rw [Finset.sum_congr rfl hrun, Finset.sum_const, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, hz, mul_one, ← Int.cast_natCast,
    Int.card_Icc_of_le M N (by omega)] at hb
  push_cast at hb
  linarith

end Pomerance2011.v1.Examples
