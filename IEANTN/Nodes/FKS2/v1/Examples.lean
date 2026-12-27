/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKS2.v1.Conclusions

/-!
# Examples for `FKS2.v1`
-/

namespace FKS2.v1.Examples

open IEANTN

/-- Corollary 22 at `R = 1` unwinds to the paper's display
`|π(x) − Li(x)| ≤ 9.2211 x √(log x) exp(−0.84768363 √(log x))` for `x ≥ 2`. -/
example (h : corollary_22) (x : ℝ) (hx : 2 ≤ x) :
    |primeCounting x - Li x| ≤
      9.2211 * x * Real.sqrt (Real.log x) *
        Real.exp (-0.84768363 * Real.sqrt (Real.log x)) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hx0 : 0 < x := by linarith
  have h32 : Real.log x ^ ((3 : ℝ) / 2) = Real.log x * Real.sqrt (Real.log x) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hb := h x hx
  rw [Eπ, admissibleBound, div_one, ← Real.sqrt_eq_rpow, h32,
    div_le_iff₀ (by positivity)] at hb
  refine hb.trans_eq ?_
  field_simp

end FKS2.v1.Examples
