/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.KLN.v1.Conclusions

/-!
# Examples for `KLN.v1`
-/

namespace KLN.v1.Examples

open IEANTN

/-- At `σ = 0.9` the exponents are `T^{4/15}` and `(log T)^{16/5}`, the shape of the paper's printed
`N(0.90, T) < 11.499 (log T)^{16/5} T^{4/15} + 3.186 (log T)²`. -/
example (h : zero_density) : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ T : ℝ, 3.0610046e10 ≤ T →
    zetaN' 0.9 T ≤ C₁ * T ^ ((4 : ℝ) / 15) * Real.log T ^ ((16 : ℝ) / 5) +
      C₂ * Real.log T ^ (2 : ℕ) := by
  obtain ⟨C₁, C₂, h₁, h₂, hb⟩ := h 0.9 (by norm_num) (by norm_num)
  refine ⟨C₁, C₂, h₁, h₂, fun T hT => ?_⟩
  have := hb T hT
  rwa [show (8 * (1 - 0.9) / 3 : ℝ) = 4 / 15 by norm_num,
    show (5 - 2 * 0.9 : ℝ) = 16 / 5 by norm_num] at this

/-- Above `H₀` the `(log T)²` term is absorbed: one constant bounds `N(σ, T)` by
`T^{8(1−σ)/3} (log T)^{5−2σ}`. -/
example (h : zero_density) (σ : ℝ) (hσ : 0.75 ≤ σ) (hσ' : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3.0610046e10 ≤ T →
      zetaN' σ T ≤ C * T ^ (8 * (1 - σ) / 3) * Real.log T ^ (5 - 2 * σ) := by
  obtain ⟨C₁, C₂, h₁, h₂, hb⟩ := h σ hσ hσ'
  refine ⟨C₁ + C₂, by positivity, fun T hT => ?_⟩
  have hlog : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hA : 1 ≤ T ^ (8 * (1 - σ) / 3) := Real.one_le_rpow (by linarith) (by linarith)
  have hB : Real.log T ^ (2 : ℕ) ≤ Real.log T ^ (5 - 2 * σ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by push_cast; linarith)
  have hL : 0 ≤ Real.log T ^ (5 - 2 * σ) := by positivity
  have hC : C₂ * Real.log T ^ (2 : ℕ) ≤
      C₂ * (T ^ (8 * (1 - σ) / 3) * Real.log T ^ (5 - 2 * σ)) := by
    gcongr
    nlinarith
  have := hb T hT
  nlinarith

end KLN.v1.Examples
