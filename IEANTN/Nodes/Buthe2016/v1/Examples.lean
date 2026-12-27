/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import IEANTN.Nodes.Buthe2016.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions

/-!
# Examples for `Buthe2016.v1`
-/

namespace Buthe2016.v1.Examples

open IEANTN

/-- Platt–Trudgian's height `3 · 10¹²` puts all of `(2657, 10²³]` in range, so (7.2) holds there
unconditionally. -/
example (h : theorem_2_li_minus_pi) (hPT : PlattTrudgian.v1.rh_up_to) (x : ℝ) (hx : 2657 < x)
    (hX : x ≤ 10 ^ (23 : ℕ)) :
    |primeCounting x - li x| ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine h _ hPT x hx ?_
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hq : x / Real.log x ≤ 10 ^ (23 : ℕ) :=
    (div_le_self (by linarith) hL).trans hX
  have hS : Real.sqrt (x / Real.log x) ≤ 3.2e11 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  unfold withinRange
  linarith

/-- Table 2's row `b = 60` at Platt–Trudgian's height: `|ψ(x) − x| ≤ 1.22147 · 10⁻¹¹ x` for every
`x ≥ e⁶⁰`, with no hypothesis left. -/
example (h : theorem_1_table2) (hPT : PlattTrudgian.v1.rh_up_to) (x : ℝ)
    (hx : Real.exp 60 ≤ x) : |Chebyshev.psi x - x| ≤ 1.22147e-11 * x := by
  have hRH : RiemannHypothesisUpTo 2.445e12 :=
    ⟨fun ⟨s, hs⟩ ↦ hPT.false ⟨s, hs.1, ⟨hs.2.1.1, by linarith [hs.2.1.2]⟩, hs.2.2⟩⟩
  have hrow : ((60 : ℕ), (2.445e12 : ℝ), (1.22147e-11 : ℝ)) ∈ table2 :=
    List.mem_cons_of_mem _ List.mem_cons_self
  simpa [margin] using h _ hrow hRH x (by exact_mod_cast hx)

end Buthe2016.v1.Examples
