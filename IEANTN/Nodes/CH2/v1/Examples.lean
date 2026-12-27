/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Real.Pi.Bounds
import IEANTN.Nodes.CH2.v1.Conclusions

/-!
# Examples for `CH2.v1`
-/

namespace CH2.v1.Examples

open IEANTN

/-- Past `10³⁰` the `√x` term of Corollary 1.3 falls under `1.2 · 10⁻¹³ x`, so
`|ψ(x) − x| ≤ 1.2 · 10⁻¹² x` there. The `π · 3 · 10⁻¹²` and `π · √3 · 10⁻¹²` readings the module
docstring warns about would not give this. -/
example (h : corollary_1_3_psi) (x : ℝ) (hx : (10 : ℝ) ^ (30 : ℕ) ≤ x) :
    |Chebyshev.psi x - x| ≤ 1.2e-12 * x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hs : (10 : ℝ) ^ (15 : ℕ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx0]
    norm_num at hx ⊢
    exact hx
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hroot : (10 : ℝ) ^ (15 : ℕ) * Real.sqrt x ≤ x := by
    nlinarith [Real.sqrt_nonneg x]
  have hpi : Real.pi / (3 * (10 : ℝ) ^ (12 : ℕ)) * x ≤ 1.05e-12 * x := by
    gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hb := h x (le_trans (by norm_num) hx)
  nlinarith

/-- The same cut-off gives `|∑_{n ≤ x} Λ(n)/n − (log x − γ)| ≤ 1.2 · 10⁻¹²` for `x ≥ 10³⁰`. -/
example (h : corollary_1_3_lambda_sum) (x : ℝ) (hx : (10 : ℝ) ^ (30 : ℕ) ≤ x) :
    |lambdaSum x - (Real.log x - Real.eulerMascheroniConstant)| ≤ 1.2e-12 := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hs : (10 : ℝ) ^ (15 : ℕ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) hx0]
    norm_num at hx ⊢
    exact hx
  have hroot : 113.67 / Real.sqrt x ≤ 1.2e-13 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpi : Real.pi / (3 * (10 : ℝ) ^ (12 : ℕ)) ≤ 1.05e-12 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d2]
  have hb := h x (le_trans (by norm_num) hx)
  linarith

end CH2.v1.Examples
