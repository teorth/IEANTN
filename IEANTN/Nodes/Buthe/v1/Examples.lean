/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import IEANTN.Nodes.Buthe.v1.Conclusions

/-!
# Examples for `Buthe.v1`
-/

namespace Buthe.v1.Examples

open IEANTN

/-- (1.9) and (1.10) make the bound two-sided: at `x = 10¹⁹`, `0 < li(x) − π(x) ≤ 1.6 · 10⁸`. -/
example (h₉ : theorem_2_li_minus_pi) (h₁₀ : theorem_2_li_gt_pi) :
    primeCounting (10 ^ (19 : ℕ)) < li (10 ^ (19 : ℕ)) ∧
      |primeCounting (10 ^ (19 : ℕ)) - li (10 ^ (19 : ℕ))| ≤ 1.6e8 := by
  have hX : (2 : ℝ) ≤ 10 ^ (19 : ℕ) := by norm_num
  have hu := h₉ _ hX le_rfl
  have hl := h₁₀ _ hX le_rfl
  refine ⟨by linarith, ?_⟩
  rw [abs_sub_comm, abs_of_pos hl]
  refine hu.trans ?_
  have hL : (43 : ℝ) ≤ Real.log (10 ^ (19 : ℕ)) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    calc Real.exp 43 = Real.exp 1 ^ (43 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ (43 : ℕ) := by gcongr; exact Real.exp_one_lt_d9.le
      _ ≤ 10 ^ (19 : ℕ) := by norm_num
  have hS : Real.sqrt (10 ^ (19 : ℕ)) ≤ 3.17e9 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc Real.sqrt (10 ^ (19 : ℕ)) / Real.log (10 ^ (19 : ℕ)) *
          (1.95 + 3.9 / Real.log (10 ^ (19 : ℕ)) + 19.5 / (Real.log (10 ^ (19 : ℕ))) ^ (2 : ℕ))
      ≤ 3.17e9 / 43 * (1.95 + 3.9 / 43 + 19.5 / 43 ^ (2 : ℕ)) := by gcongr
    _ ≤ 1.6e8 := by norm_num

end Buthe.v1.Examples
