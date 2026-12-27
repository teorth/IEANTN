/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.HelfgottTernary.v1.Conclusions

/-!
# Examples for `HelfgottTernary.v1`
-/

namespace HelfgottTernary.v1.Examples

open Real

/-- For the character mod `1` at `T = 2πe³ ≈ 126.2`, the main term is `2e³ ≈ 40.2`, so
the zero count is pinned to `36 ≤ N(T, χ) ≤ 45`. The true count is `41` (zero 41 is at height
`124.26`, zero 42 at `127.52`). The two-sided count of the module docstring's warning, with main
term `(T/π) log(qT/2πe) ≈ 80`, would be `82`. -/
example (h : zero_count_3_95) :
    36 ≤ zeroCount (1 : DirichletCharacter ℂ 1) (2 * π * exp 3) ∧
      zeroCount (1 : DirichletCharacter ℂ 1) (2 * π * exp 3) ≤ 45 := by
  have hT : (1 : ℝ) ≤ 2 * π * exp 3 := by
    have := Real.add_one_le_exp 3
    nlinarith [Real.pi_gt_three]
  have hb := h 1 1 DirichletCharacter.isPrimitive_one_level_one _ hT
  have hmain : ((1 : ℕ) : ℝ) * (2 * π * exp 3) / (2 * π * exp 1) = exp 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
    field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
    push_cast; ring
  have hcoef : 2 * π * exp 3 / (2 * π) = exp 3 := by
    field_simp [Real.pi_pos.ne']
  have hlogT : log (2 * π * exp 3) ≤ 5 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_exp]
    have h2 : log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have := Real.add_one_le_exp 1
      have he2 : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9]
    linarith
  rw [hmain, hcoef, Real.log_exp] at hb
  have he3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlo : (2.7182818283 : ℝ) ^ 3 ≤ exp 3 := by
    rw [he3]; gcongr; exact Real.exp_one_gt_d9.le
  have hhi : exp 3 ≤ (2.7182818286 : ℝ) ^ 3 := by
    rw [he3]; gcongr; exact Real.exp_one_lt_d9.le
  norm_num at hlo hhi
  rw [Nat.cast_one, one_mul] at hb
  obtain ⟨hl, hu⟩ := abs_le.mp hb
  constructor <;> linarith

end HelfgottTernary.v1.Examples
