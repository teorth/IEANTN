/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import IEANTN.Nodes.GammaAsymptotics.v1.Conclusions

/-!
# Examples: `GammaAsymptotics.v1`

Consequences of `digamma_sub_log_isBigO`, taken as a hypothesis: the `O(log |w|)` bound on `ψ`
that the module docstring says a ladder argument consumes, and, at the positive integers, the
classical `H_n = log (n + 1) + γ + O(1/n)`.
-/

namespace GammaAsymptotics.v1.Examples

open Complex

/-- On `Re w ≥ 1`, `‖ψ(w)‖ ≤ log ‖w‖ + C'`: the real part of `log w` is `log ‖w‖` and its
imaginary part, `arg w`, is at most `π/2` in absolute value there. -/
example (h : digamma_sub_log_isBigO) :
    ∃ C' : ℝ, ∀ w : ℂ, 1 ≤ w.re → ‖digamma w‖ ≤ Real.log ‖w‖ + C' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C| + Real.pi / 2, fun w hw ↦ ?_⟩
  have hn : 1 ≤ ‖w‖ := hw.trans (Complex.re_le_norm w)
  have hn0 : 0 < ‖w‖ := by linarith
  have hlog : ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi / 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hn)] at h1
    have h2 : |arg w| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.2 (by linarith)
    linarith
  have hd : ‖digamma w - Complex.log w‖ ≤ |C| := by
    refine (hC w hw).trans ?_
    rw [div_le_iff₀ hn0]
    nlinarith [le_abs_self C, abs_nonneg C]
  have := norm_le_norm_add_norm_sub' (digamma w) (Complex.log w)
  have := norm_sub_rev (digamma w) (Complex.log w)
  linarith

/-- At `w = n + 1`, `ψ(n + 1) = H_n - γ`, so the hypothesis is `H_n = log (n + 1) + γ + O(1/n)`. -/
example (h : digamma_sub_log_isBigO) :
    ∃ C : ℝ, ∀ n : ℕ,
      |(harmonic n : ℝ) - Real.log (n + 1) - Real.eulerMascheroniConstant| ≤ C / (n + 1) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n ↦ ?_⟩
  have hw : 1 ≤ ((n : ℂ) + 1).re := by simp
  have H := hC _ hw
  have hpos : (0 : ℝ) ≤ n + 1 := by positivity
  have hcast : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [digamma_nat_add_one, hcast, ← Complex.ofReal_log hpos, Complex.norm_real,
    Real.norm_of_nonneg hpos] at H
  have : ((harmonic n : ℚ) : ℂ) - (Real.eulerMascheroniConstant : ℂ) - (Real.log (n + 1) : ℂ) =
      (((harmonic n : ℝ) - Real.log (n + 1) - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs] at H
  exact H

end GammaAsymptotics.v1.Examples
