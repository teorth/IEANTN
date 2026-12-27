/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import IEANTN.Nodes.PlattTrudgian2015.v1.Conclusions

/-!
# Examples for `PlattTrudgian2015.v1`
-/

namespace PlattTrudgian2015.v1.Examples

open IEANTN

/-- Theorem 1 at `t = 64 = 2^6`, where `t^{1/6} = 2` and `log t = 6 log 2`. -/
example (h : theorem_1) :
    ‖riemannZeta (1 / 2 + 64 * Complex.I)‖ ≤ 8.784 * Real.log 2 := by
  have h64 : (64 : ℝ) ^ ((1 : ℝ) / 6) = 2 := by
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, one_div,
      show ((6 : ℝ))⁻¹ = ((6 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  have hl : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have := h 64 (by norm_num)
  rw [h64, hl] at this
  push_cast at this
  linarith

/-- Corollary 2 at `t = 0` bounds the central value. The right side there is
`0.732 · 4.678^(1/6) · log 4.678 = 1.46055…`, just above `|ζ(1/2)| = 1.46035…`, so `4.678` cannot be
lowered much; the example rounds it up to `1.47`. -/
example (h : corollary_q) : ‖riemannZeta (1 / 2)‖ < 1.47 := by
  have := h 0 4.678 le_rfl
  have hn : ‖((4.678 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I‖ = 4.678 := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hn, Complex.ofReal_zero, zero_mul, add_zero] at this
  have hr : (4.678 : ℝ) ^ ((1 : ℝ) / 6) < 1.294 := by
    rw [show (1.294 : ℝ) = (1.294 ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) by
      rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hlog : Real.log 4.678 < 1.55 := by
    have q := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.275 by norm_num)
    have e : Real.exp 1.55 = Real.exp 1 * (Real.exp 0.275 * Real.exp 0.275) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have : (4.678 : ℝ) < Real.exp 1.55 := by
      rw [e]; nlinarith [Real.exp_one_gt_d9]
    rwa [Real.log_lt_iff_lt_exp (by norm_num)]
  have hlog0 : 0 < Real.log 4.678 := Real.log_pos (by norm_num)
  have hr0 : 0 < (4.678 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
  calc ‖riemannZeta (1 / 2)‖ < _ := this
    _ ≤ 0.732 * 1.294 * 1.55 := by gcongr
    _ < 1.47 := by norm_num

/-- Corollary 1 at `T = e`, where `log log T = 0`: `|S(e)| ≤ 2.4`. -/
example (h : corollary_1)
    (hz : ∀ σ : ℝ, 1 / 2 ≤ σ → riemannZeta (σ + Real.exp 1 * Complex.I) ≠ 0) :
    |zetaS (Real.exp 1)| ≤ 2.4 := by
  have := h _ le_rfl hz
  rw [Real.log_exp, Real.log_one] at this
  linarith

end PlattTrudgian2015.v1.Examples
