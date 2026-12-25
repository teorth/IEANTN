/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace Arithmetic

theorem ilog_tail (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1/3) :
    let p := 2 * ∑ i ∈ Finset.range 9, z^(2*i+1) / (2*(i:ℝ)+1)
    p ≤ Real.log ((1+z)/(1-z)) ∧ Real.log ((1+z)/(1-z)) ≤ p + 4/(10:ℝ)^10 := by
  dsimp only
  have hz : z < 1 := by linarith
  constructor
  · linarith only [Real.sum_range_le_log_div h0 hz 9]
  · have hu := Real.log_div_le_sum_range_add h0 hz 10
    rw [show 10 = 9 + 1 from rfl, Finset.sum_range_succ] at hu
    norm_num at hu
    have tenth : z ^ 19 / 19 ≤ (1 / 3 : ℝ) ^ 19 / 19 := by gcongr
    have rest : z ^ 21 / (1 - z ^ 2) ≤ (1 / 3 : ℝ) ^ 21 / (1 - (1 / 3 : ℝ) ^ 2) := by
      gcongr
    linarith only [hu, tenth, rest]

end Arithmetic
