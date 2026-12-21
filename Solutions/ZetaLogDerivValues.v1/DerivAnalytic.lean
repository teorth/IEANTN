/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import FE
import Two
import Trigamma

/-!
# `(ζ'/ζ)'(-1) = (ζ'/ζ)'(2) + ψ'(2) - π²/4`, and `(ζ'/ζ)'(2)` as a Dirichlet series

## Route

1. On the open set `{re s > 1, cos(πs/2) ≠ 0}` around `2`, the functional equation
   (`FE.logDeriv_riemannZeta_one_sub`) reads
   `L(1-s) = -L(s) + log 2π - ψ(s) + (π/2) tan(πs/2)`, `L = ζ'/ζ`.
   Both sides are differentiable at `2`; comparing derivatives, with `cos π = -1`,
   `L'(-1) = L'(2) + ψ'(2) - π²/4`.
2. `ψ'(2) = π²/6 - 1` (`Trigamma.D_two`).
3. `L'(2) = (ζ''(2) ζ(2) - ζ'(2)²)/ζ(2)²` with `ζ(2) = π²/6`, `ζ'(2) = -S`, and
   `ζ''(2) = T = ∑ log² n / n²` (`LSeries_deriv` twice).

So `L'(-1) = 6T/π² - 36S²/π⁴ - 1 - π²/12`.
-/

open Complex LSeries Filter Topology

namespace ZetaLogDerivValues.v1.DerivAnalytic

/-- `T = ∑ log² n / n² = ζ''(2)`. -/
noncomputable def T : ℝ := ∑' n : ℕ, Real.log n ^ 2 / (n : ℝ) ^ 2

/-- `L = ζ'/ζ`, written as the node writes it. -/
noncomputable abbrev L (s : ℂ) : ℂ := deriv riemannZeta s / riemannZeta s

lemma analyticAt_riemannZeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz ↦
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hd.analyticAt (hU.mem_nhds hs)

lemma differentiableAt_L {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    DifferentiableAt ℂ L s :=
  ((analyticAt_riemannZeta hs).deriv.differentiableAt).div
    (analyticAt_riemannZeta hs).differentiableAt hz

lemma riemannZeta_neg_one_ne_zero : riemannZeta (-1) ≠ 0 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  push_cast at h
  rw [h, bernoulli_two]
  norm_num

lemma riemannZeta_two_ne_zero : riemannZeta 2 ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by norm_num)

/-- Step 1: `L'(-1) = L'(2) + ψ'(2) - π²/4`. -/
lemma deriv_L_neg_one :
    deriv L (-1) = deriv L 2 + Trigamma.D 2 - (Real.pi : ℂ) ^ 2 / 4 := by
  set U : Set ℂ := {s | 1 < s.re} ∩ {s | Complex.cos (Real.pi * s / 2) ≠ 0} with hU
  have hπ2 : (Real.pi : ℂ) * 2 / 2 = Real.pi := by ring
  have hcos2 : Complex.cos (Real.pi * 2 / 2) = -1 := by rw [hπ2, Complex.cos_pi]
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by rw [Set.mem_ofPred_eq, hcos2]; norm_num⟩
  have hEq : (fun s ↦ L (1 - s)) =ᶠ[𝓝 (2 : ℂ)]
      (fun s ↦ -L s + Complex.log (2 * Real.pi) - digamma s
        + Real.pi / 2 * Complex.tan (Real.pi * s / 2)) := by
    filter_upwards [hUo.mem_nhds h2U] with s hs
    obtain ⟨hre, hc⟩ := hs
    simp only [Set.mem_ofPred_eq] at hre hc
    have hsn : ∀ n : ℕ, s ≠ -n := fun n h ↦ by
      rw [h] at hre; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1 : s ≠ 1 := fun h ↦ by rw [h] at hre; simp at hre
    have hfe := FE.logDeriv_riemannZeta_one_sub hsn hs1
      (riemannZeta_ne_zero_of_one_lt_re hre) hc
    rw [logDeriv_apply, logDeriv_apply] at hfe
    simp only [L]
    linear_combination hfe
  -- derivative of the left side
  have hm1 : (1 : ℂ) - 2 = -1 := by norm_num
  have hLm1 : HasDerivAt L (deriv L (-1)) ((1 : ℂ) - 2) := by
    rw [hm1]
    exact (differentiableAt_L (by norm_num) riemannZeta_neg_one_ne_zero).hasDerivAt
  have hin : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) (2 : ℂ) := by
    simpa using (hasDerivAt_id (2 : ℂ)).const_sub 1
  have hLHS : HasDerivAt (fun s ↦ L (1 - s)) (deriv L (-1) * -1) (2 : ℂ) := hLm1.comp _ hin
  -- derivative of the right side
  have hL2 : HasDerivAt L (deriv L 2) (2 : ℂ) :=
    (differentiableAt_L (by norm_num) riemannZeta_two_ne_zero).hasDerivAt
  have hψ := Trigamma.hasDerivAt_digamma Trigamma.re_two
  have hlin : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s / 2) (Real.pi / 2) (2 : ℂ) := by
    simpa using ((hasDerivAt_id (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2
  have htan0 : HasDerivAt Complex.tan (1 / Complex.cos (Real.pi * 2 / 2) ^ 2)
      ((Real.pi : ℂ) * 2 / 2) := Complex.hasDerivAt_tan (by rw [hcos2]; norm_num)
  have htan : HasDerivAt (fun s : ℂ ↦ Complex.tan (Real.pi * s / 2))
      (1 / Complex.cos (Real.pi * 2 / 2) ^ 2 * (Real.pi / 2)) (2 : ℂ) :=
    HasDerivAt.comp (h := fun s : ℂ ↦ (Real.pi : ℂ) * s / 2) (2 : ℂ) htan0 hlin
  have hRHS : HasDerivAt (fun s ↦ -L s + Complex.log (2 * Real.pi) - digamma s
        + Real.pi / 2 * Complex.tan (Real.pi * s / 2))
      (-deriv L 2 - Trigamma.D 2
        + Real.pi / 2 * (1 / Complex.cos (Real.pi * 2 / 2) ^ 2 * (Real.pi / 2))) (2 : ℂ) :=
    ((hL2.neg.add_const _).sub hψ).add (htan.const_mul _)
  have e := hLHS.unique (hRHS.congr_of_eventuallyEq hEq)
  rw [hcos2] at e
  linear_combination -e

/-! ### Step 3: `L'(2)` -/

lemma deriv_zeta_eventually :
    deriv riemannZeta =ᶠ[𝓝 (2 : ℂ)] -LSeries (logMul 1) := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by norm_num)
  have h1 : LSeries 1 =ᶠ[𝓝 (2 : ℂ)] riemannZeta :=
    Filter.eventually_of_mem hmem fun _ hz ↦ LSeries_one_eq_riemannZeta hz
  have h2 : deriv (LSeries 1) =ᶠ[𝓝 (2 : ℂ)] -LSeries (logMul 1) := by
    filter_upwards [hmem] with z hz
    apply LSeries_deriv
    rw [LSeries.abscissaOfAbsConv_one]
    exact_mod_cast hz
  exact h1.deriv.symm.trans h2

lemma deriv_deriv_zeta_two :
    deriv (deriv riemannZeta) 2 = LSeries (logMul (logMul 1)) 2 := by
  rw [deriv_zeta_eventually.deriv_eq, deriv.neg, LSeries_deriv, neg_neg]
  rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one]
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  exact_mod_cast h2

lemma LSeries_logMul_logMul_one_two : LSeries (logMul (logMul 1)) 2 = (T : ℂ) := by
  rw [T, Complex.ofReal_tsum]
  unfold LSeries
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn]
    simp only [logMul, Pi.one_apply, mul_one]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    push_cast
    ring

lemma deriv_L_two :
    deriv L 2 = ((6 * T / Real.pi ^ 2 - 36 * Two.S ^ 2 / Real.pi ^ 4 : ℝ) : ℂ) := by
  have hA := analyticAt_riemannZeta (s := 2) (by norm_num)
  have hd1 : HasDerivAt (deriv riemannZeta) (deriv (deriv riemannZeta) 2) 2 :=
    hA.deriv.differentiableAt.hasDerivAt
  have hd0 : HasDerivAt riemannZeta (deriv riemannZeta 2) 2 := hA.differentiableAt.hasDerivAt
  have hq := hd1.div hd0 riemannZeta_two_ne_zero
  rw [show L = deriv riemannZeta / riemannZeta from rfl, hq.deriv, deriv_deriv_zeta_two, LSeries_logMul_logMul_one_two, Two.deriv_riemannZeta_two_eq,
    Two.LSeries_logMul_one_two, riemannZeta_two]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **`(ζ'/ζ)'(-1) = 6T/π² - 36S²/π⁴ - 1 - π²/12`.** -/
theorem deriv_logDeriv_neg_one_eq :
    deriv (fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s) (-1)
      = ((6 * T / Real.pi ^ 2 - 36 * Two.S ^ 2 / Real.pi ^ 4 - 1 - Real.pi ^ 2 / 12 : ℝ) : ℂ) := by
  rw [show (fun s ↦ deriv riemannZeta s / riemannZeta s) = L from rfl, deriv_L_neg_one,
    deriv_L_two, Trigamma.D_two]
  push_cast
  ring

end ZetaLogDerivValues.v1.DerivAnalytic
