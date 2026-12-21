/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
module

public import Mathlib

@[expose] public section

/-!
The logarithmic derivative of the functional equation of `ζ`, which the lab's Mathlib provides
under this name and this one does not:
`ζ'/ζ(s) = -ζ'/ζ(1 - s) + log 2π - ψ(s) + (π/2) tan(πs/2)` for `s` not an integer with
`ζ(s) ≠ 0`. It is the derivative of `ζ(1 - s) = 2 (2π)^(-s) Γ(s) cos(πs/2) ζ(s)`, which holds on
a neighbourhood of `s` since the integers are closed.
-/

open Complex Filter Topology

theorem logDeriv_riemannZeta_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) (hζ : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = -logDeriv riemannZeta (1 - s) + Complex.log (2 * Real.pi) -
      digamma s + Real.pi / 2 * Complex.tan (Real.pi * s / 2) := by
  -- the non-integers form a neighbourhood of `s`
  have hclosed : IsClosed (Set.range (fun n : ℤ => (n : ℂ))) := by
    have h1 : IsClosed (Set.range (fun n : ℤ => (n : ℝ))) :=
      Int.isClosedEmbedding_coe_real.isClosed_range
    have h2 := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ h1
    convert h2 using 1 <;> try with_reducible_and_instances rfl
    ext z; simp
  have hnhds : ∀ᶠ w in 𝓝 s, ∀ n : ℤ, w ≠ (n : ℂ) := by
    have : (Set.range (fun n : ℤ => (n : ℂ)))ᶜ ∈ 𝓝 s :=
      hclosed.isOpen_compl.mem_nhds (by rintro ⟨n, hn⟩; exact hs n hn.symm)
    filter_upwards [this] with w hw n hn
    exact hw ⟨n, hn.symm⟩
  have fe : ∀ w : ℂ, (∀ n : ℤ, w ≠ n) → riemannZeta (1 - w) =
      2 * (2 * Real.pi) ^ (-w) * Gamma w * Complex.cos (Real.pi * w / 2) * riemannZeta w := by
    intro w hw
    have hn : ∀ n : ℕ, w ≠ -n := fun n h => hw (-n) (by rw [h]; push_cast; ring)
    have h1 : w ≠ 1 := fun h => hw 1 (by rw [h]; push_cast; ring)
    rw [riemannZeta_one_sub hn h1]
  have hsn : ∀ n : ℕ, s ≠ -n := fun n h => hs (-n) (by rw [h]; push_cast; ring)
  have hs1 : s ≠ 1 := fun h => hs 1 (by rw [h]; push_cast; ring)
  -- derivatives of the pieces
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  have dA : HasDerivAt (fun w : ℂ => (2 * (Real.pi : ℂ)) ^ (-w))
      ((2 * (Real.pi : ℂ)) ^ (-s) * Complex.log (2 * Real.pi) * (-1)) s := by
    have := (hasDerivAt_neg s).const_cpow (c := 2 * (Real.pi : ℂ)) (Or.inl hpi)
    simpa using this
  have dG : HasDerivAt Gamma (deriv Gamma s) s :=
    (Complex.differentiableAt_Gamma s (fun m h => hsn m h)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w / 2) ((Real.pi : ℂ) * 1 / 2) s :=
    ((hasDerivAt_id' s).const_mul (Real.pi : ℂ)).div_const 2
  have dC := hlin.ccos
  have dZ : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have dF := ((((dA.const_mul (2 : ℂ)).mul dG).mul dC).mul dZ)
  have dL : HasDerivAt (fun w => riemannZeta (1 - w)) (-deriv riemannZeta (1 - s)) s := by
    have h1s : 1 - s ≠ 1 := by intro h; apply hs 0; push_cast; linear_combination -h
    exact (differentiableAt_riemannZeta h1s).hasDerivAt.comp_const_sub 1 s
  have hev : (fun w => riemannZeta (1 - w)) =ᶠ[𝓝 s]
      (fun w => 2 * (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * Complex.cos (Real.pi * w / 2) *
        riemannZeta w) := by
    filter_upwards [hnhds] with w hw using fe w hw
  have hderiv := (dL.congr_of_eventuallyEq hev.symm).unique dF
  -- nonvanishing
  have hA : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hpi h.1
  have hG : Gamma s ≠ 0 := Complex.Gamma_ne_zero hsn
  have hC : Complex.cos (Real.pi * s / 2) ≠ 0 := by
    rw [Ne, Complex.cos_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs (2 * k + 1)
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    push_cast
    field_simp at hk
    linear_combination hk
  have h1 : riemannZeta (1 - s) ≠ 0 := by
    rw [fe s hs]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hG) hC) hζ
  have hψ : digamma s = deriv Gamma s / Gamma s := rfl
  simp only [Pi.mul_apply] at hderiv
  have key : deriv riemannZeta (1 - s) = -(((2 * ((2 * (Real.pi : ℂ)) ^ (-s) *
      Complex.log (2 * Real.pi) * -1) * Gamma s + 2 * (2 * (Real.pi : ℂ)) ^ (-s) * deriv Gamma s) *
        Complex.cos (Real.pi * s / 2) + 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s *
          (-Complex.sin (Real.pi * s / 2) * ((Real.pi : ℂ) * 1 / 2))) * riemannZeta s +
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Gamma s * Complex.cos (Real.pi * s / 2) *
        deriv riemannZeta s) := by
    rw [← hderiv]; ring
  rw [logDeriv_apply, logDeriv_apply, hψ, Complex.tan_eq_sin_div_cos, key, fe s hs]
  field_simp
  ring
