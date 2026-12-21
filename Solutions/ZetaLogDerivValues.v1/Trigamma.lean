/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bassem Abi-Farah
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# `ψ'(2) = π²/6 - 1`

Mathlib has no trigamma function. Its value at `2` comes from differentiating three identities
Mathlib does have, each on an open set around the point used:

* reflection `ψ(1-s) = ψ(s) + π cot(πs)` at `s = 1/2` gives `ψ'(1/2) = π²/2`;
* duplication `ψ(2s) = (ψ(s) + ψ(s+1/2))/2 + log 2` at `s = 1/2` gives `2ψ'(1) = (ψ'(1/2) + ψ'(1))/2`,
  so `ψ'(1) = π²/6`;
* the recurrence `ψ(s+1) = ψ(s) + 1/s` at `s = 1` gives `ψ'(2) = ψ'(1) - 1`.

Every point involved has positive real part, where `Γ` is analytic and non-zero, so `ψ` is
differentiable there.
-/

open Complex Filter Topology

namespace ZetaLogDerivValues.v1.Trigamma

/-- The right half-plane. -/
def H : Set ℂ := {z | 0 < z.re}

lemma isOpen_H : IsOpen H := isOpen_lt continuous_const continuous_re

lemma not_neg_nat {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m h
  have := congrArg re h
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma differentiableOn_Gamma_H : DifferentiableOn ℂ Gamma H :=
  fun z hz ↦ (differentiableAt_Gamma z (not_neg_nat hz)).differentiableWithinAt

lemma differentiableOn_digamma_H : DifferentiableOn ℂ digamma H := by
  intro z hz
  have hΓ : AnalyticAt ℂ Gamma z := differentiableOn_Gamma_H.analyticAt (isOpen_H.mem_nhds hz)
  have h1 : DifferentiableAt ℂ (deriv Gamma) z := hΓ.deriv.differentiableAt
  have h2 : DifferentiableAt ℂ Gamma z := hΓ.differentiableAt
  have h3 : Gamma z ≠ 0 := Gamma_ne_zero (not_neg_nat hz)
  have : digamma = fun w ↦ deriv Gamma w / Gamma w := by
    funext w; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact (h1.div h2 h3).differentiableWithinAt

/-- `D = ψ'`. -/
noncomputable def D : ℂ → ℂ := deriv digamma

lemma hasDerivAt_digamma {z : ℂ} (hz : 0 < z.re) : HasDerivAt digamma (D z) z :=
  ((differentiableOn_digamma_H z hz).differentiableAt (isOpen_H.mem_nhds hz)).hasDerivAt

lemma re_half : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
lemma re_one : (0 : ℝ) < (1 : ℂ).re := by norm_num
lemma re_two : (0 : ℝ) < (2 : ℂ).re := by norm_num

/-- `ψ'(1/2) = π²/2`, from the reflection formula. -/
lemma D_half : D (1 / 2) = (Real.pi : ℂ) ^ 2 / 2 := by
  -- reflection holds on the strip `0 < re z < 1`, which contains no integer
  have hS : IsOpen {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hmem : {z : ℂ | 0 < z.re ∧ z.re < 1} ∈ 𝓝 (1 / 2 : ℂ) :=
    hS.mem_nhds (by constructor <;> norm_num)
  have hEq : (fun z ↦ digamma (1 - z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z ↦ digamma z + Real.pi * (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z))) := by
    filter_upwards [hmem] with z hz
    rw [digamma_one_sub, Complex.cot_eq_cos_div_sin]
    intro n hn
    have h1 := hz.1
    have h2 := hz.2
    rw [hn] at h1 h2
    simp at h1 h2
    have : (0 : ℤ) < n := by exact_mod_cast h1
    have : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  -- derivatives of both sides at 1/2
  have hin : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) (1 / 2 : ℂ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℂ)).const_sub 1
  have hψ : HasDerivAt digamma (D (1 / 2)) (1 - 1 / 2 : ℂ) := by
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]; exact hasDerivAt_digamma re_half
  have hL : HasDerivAt (fun z ↦ digamma (1 - z)) (D (1 / 2) * -1) (1 / 2 : ℂ) := hψ.comp _ hin
  have hπz : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z) Real.pi (1 / 2 : ℂ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℂ)).const_mul (Real.pi : ℂ)
  have hsin : Complex.sin (Real.pi * (1 / 2)) = 1 := by
    rw [show (Real.pi : ℂ) * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hcos : Complex.cos (Real.pi * (1 / 2)) = 0 := by
    rw [show (Real.pi : ℂ) * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hcot : HasDerivAt (fun z : ℂ ↦ Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z))
      ((-Complex.sin (Real.pi * (1 / 2)) * Real.pi * Complex.sin (Real.pi * (1 / 2)) -
        Complex.cos (Real.pi * (1 / 2)) * (Complex.cos (Real.pi * (1 / 2)) * Real.pi)) /
        Complex.sin (Real.pi * (1 / 2)) ^ 2) (1 / 2 : ℂ) :=
    (hπz.ccos).div (hπz.csin) (by rw [hsin]; norm_num)
  have hR : HasDerivAt
      (fun z ↦ digamma z + Real.pi * (Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z)))
      (D (1 / 2) + Real.pi * ((-Complex.sin (Real.pi * (1 / 2)) * Real.pi *
        Complex.sin (Real.pi * (1 / 2)) - Complex.cos (Real.pi * (1 / 2)) *
        (Complex.cos (Real.pi * (1 / 2)) * Real.pi)) / Complex.sin (Real.pi * (1 / 2)) ^ 2))
      (1 / 2 : ℂ) :=
    (hasDerivAt_digamma re_half).add (hcot.const_mul (Real.pi : ℂ))
  have e := hL.unique (hR.congr_of_eventuallyEq hEq)
  rw [hsin, hcos] at e
  linear_combination (-1 / 2 : ℂ) * e

/-- `ψ'(1) = π²/6`, from the duplication formula at `1/2`. -/
lemma D_one : D 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have hmem : H ∈ 𝓝 (1 / 2 : ℂ) := isOpen_H.mem_nhds re_half
  have hEq : (fun z ↦ digamma (2 * z)) =ᶠ[𝓝 (1 / 2 : ℂ)]
      (fun z ↦ (1 / 2) * (digamma z + digamma (z + 1 / 2)) + Complex.log 2) := by
    filter_upwards [hmem] with z hz
    apply digamma_two_mul
    apply not_neg_nat
    simp only [H, Set.mem_ofPred_eq] at hz
    simp; linarith
  have h2z : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 (1 / 2 : ℂ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℂ)).const_mul (2 : ℂ)
  have hz12 : HasDerivAt (fun z : ℂ ↦ z + 1 / 2) 1 (1 / 2 : ℂ) := by
    simpa using (hasDerivAt_id (1 / 2 : ℂ)).add_const (1 / 2 : ℂ)
  have hψa : HasDerivAt digamma (D 1) (2 * (1 / 2) : ℂ) := by
    rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num]; exact hasDerivAt_digamma re_one
  have hψb : HasDerivAt digamma (D 1) (1 / 2 + 1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num]; exact hasDerivAt_digamma re_one
  have hL : HasDerivAt (fun z ↦ digamma (2 * z)) (D 1 * 2) (1 / 2 : ℂ) := hψa.comp _ h2z
  have hS : HasDerivAt (fun z ↦ digamma (z + 1 / 2)) (D 1 * 1) (1 / 2 : ℂ) := by
    rw [mul_one]; exact hψb.comp_add_const
  have hR : HasDerivAt (fun z ↦ (1 / 2) * (digamma z + digamma (z + 1 / 2)) + Complex.log 2)
      ((1 / 2) * (D (1 / 2) + D 1 * 1)) (1 / 2 : ℂ) :=
    (((hasDerivAt_digamma re_half).add hS).const_mul (1 / 2 : ℂ)).add_const (Complex.log 2)
  have e := hL.unique (hR.congr_of_eventuallyEq hEq)
  rw [D_half] at e
  linear_combination (2 / 3 : ℂ) * e

/-- **`ψ'(2) = π²/6 - 1`**, from the recurrence at `1`. -/
theorem D_two : D 2 = (Real.pi : ℂ) ^ 2 / 6 - 1 := by
  have hmem : H ∈ 𝓝 (1 : ℂ) := isOpen_H.mem_nhds re_one
  have hEq : (fun z ↦ digamma (z + 1)) =ᶠ[𝓝 (1 : ℂ)] (fun z ↦ digamma z + z⁻¹) := by
    filter_upwards [hmem] with z hz
    exact digamma_apply_add_one z (fun m ↦ not_neg_nat hz m)
  have hψ2 : HasDerivAt digamma (D 2) ((1 : ℂ) + 1) := by
    rw [show (1 : ℂ) + 1 = 2 by norm_num]; exact hasDerivAt_digamma re_two
  have hL : HasDerivAt (fun z ↦ digamma (z + 1)) (D 2 * 1) (1 : ℂ) := by
    rw [mul_one]; exact hψ2.comp_add_const
  have hR : HasDerivAt (fun z ↦ digamma z + z⁻¹) (D 1 + -((1 : ℂ) ^ 2)⁻¹) (1 : ℂ) :=
    (hasDerivAt_digamma re_one).add (hasDerivAt_inv (one_ne_zero (α := ℂ)))
  have e := hL.unique (hR.congr_of_eventuallyEq hEq)
  rw [D_one] at e
  linear_combination e

end ZetaLogDerivValues.v1.Trigamma
