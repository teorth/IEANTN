/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import LeanCert.Tactic.LeanCert
import IEANTN.Nodes.ZetaLogDerivValues.v1.Conclusions
import FE
import Two
import EulerGamma

/-!
# `ζ'/ζ(-1) = 1.9850537244…`

## Route

1. The functional equation (`FE.logDeriv_riemannZeta_one_sub`) at `s = 2`. Every side
   condition holds there, `cos π = -1` included, and `tan π = 0` kills the last term:
   `ζ'/ζ(2) = -ζ'/ζ(-1) + log 2π - ψ(2)`.
2. `ψ(2) = H₁ - γ = 1 - γ` (Mathlib's `digamma_nat_add_one`).
3. `ζ'/ζ(2) = -6S/π²` (`Two.logDeriv_two_eq`), so
   `ζ'/ζ(-1) = 6S/π² + log 2π - 1 + γ`.
4. Numerics: `6S/π² ∈ [0.5699604153, 0.5699615711]` from `Two.S_bounds`,
   `log 2π ∈ [1.837877066, 1.837877067]` from LeanCert, and
   `γ ∈ [0.577215662, 0.577215984]` from `EulerGamma.gamma_bounds`, giving
   `ζ'/ζ(-1) ∈ [1.9850531433, 1.9850546221]`, inside `[1.985053, 1.985055]`.
-/

namespace ZetaLogDerivValues.v1.NegOne

open Complex Real

lemma log_lo : (1837877066 : ℝ) / 1000000000 ≤ Real.log (6 + 2831853071 / 10000000000) := by
  leancert (trust := kernel)

lemma log_hi : Real.log (6 + 2831853072 / 10000000000) ≤ (1837877067 : ℝ) / 1000000000 := by
  leancert (trust := kernel)

lemma log_two_pi_ge : (1837877066 : ℝ) / 1000000000 ≤ Real.log (2 * π) :=
  log_lo.trans (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d20]))

lemma log_two_pi_le : Real.log (2 * π) ≤ (1837877067 : ℝ) / 1000000000 :=
  (Real.log_le_log (by positivity) (by linarith [Real.pi_lt_d20])).trans log_hi

/-- `6S/π² ∈ [0.5699604153, 0.5699615711]`. -/
lemma q_bounds : (5699604153 : ℝ) / 10 ^ 10 ≤ 6 * Two.S / π ^ 2 ∧
    6 * Two.S / π ^ 2 ≤ (5699615711 : ℝ) / 10 ^ 10 := by
  obtain ⟨hS1, hS2⟩ := Two.S_bounds
  have hπ1 := Real.pi_gt_d20
  have hπ2 := Real.pi_lt_d20
  have hπ0 : 0 < π ^ 2 := by positivity
  have hsq1 : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hπ1.le 2
  have hsq2 : π ^ 2 ≤ (3.14159265358979323847 : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hπ2.le 2
  rw [le_div_iff₀ hπ0, div_le_iff₀ hπ0]
  constructor <;> nlinarith

/-- `ζ'/ζ(-1) = 6S/π² + log 2π - 1 + γ`. -/
lemma logDeriv_neg_one_eq :
    deriv riemannZeta (-1) / riemannZeta (-1)
      = ((6 * Two.S / π ^ 2 + Real.log (2 * π) - 1 + eulerMascheroniConstant : ℝ) : ℂ) := by
  have h1 : ∀ n : ℕ, (2 : ℂ) ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : (2 : ℂ) ≠ 1 := by norm_num
  have h3 : riemannZeta 2 ≠ 0 := by
    rw [riemannZeta_two]
    exact div_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.mpr Real.pi_ne_zero)) (by norm_num)
  have hπ2 : (π : ℂ) * 2 / 2 = π := by ring
  have h4 : Complex.cos (π * 2 / 2) ≠ 0 := by
    rw [hπ2, Complex.cos_pi]; norm_num
  have hfe := FE.logDeriv_riemannZeta_one_sub h1 h2 h3 h4
  rw [logDeriv_apply, logDeriv_apply] at hfe
  have h12 : (1 : ℂ) - 2 = -1 := by norm_num
  have htan : Complex.tan (π * 2 / 2) = 0 := by
    rw [hπ2, Complex.tan_eq_sin_div_cos, Complex.sin_pi, zero_div]
  have hdig : digamma 2 = 1 - (eulerMascheroniConstant : ℂ) := by
    have h := digamma_nat_add_one 1
    simp only [harmonic, Finset.sum_range_one] at h
    push_cast at h
    rw [show (2 : ℂ) = 1 + 1 by norm_num, h]
    norm_num
  have hlog : Complex.log (2 * π) = ((Real.log (2 * π) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    ring_nf
  rw [h12, htan, hdig, hlog, Two.logDeriv_two_eq] at hfe
  push_cast at hfe ⊢
  linear_combination hfe

/-- `ζ'/ζ(-1) = 1.985054 ± 10⁻⁶`. -/
theorem logDeriv_neg_one : ZetaLogDerivValues.v1.logDeriv_neg_one := by
  refine ⟨6 * Two.S / π ^ 2 + Real.log (2 * π) - 1 + eulerMascheroniConstant, ?_,
    logDeriv_neg_one_eq⟩
  obtain ⟨q1, q2⟩ := q_bounds
  obtain ⟨g1, g2⟩ := EulerGamma.gamma_bounds
  have l1 := log_two_pi_ge
  have l2 := log_two_pi_le
  rw [IEANTN.margin, pow_zero, one_mul, abs_le]
  constructor <;> linarith

end ZetaLogDerivValues.v1.NegOne
