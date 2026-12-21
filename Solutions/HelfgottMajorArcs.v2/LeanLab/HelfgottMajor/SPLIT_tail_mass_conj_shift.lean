module

public import LeanLab.HelfgottMajor.Decomp511b
public import LeanLab.HelfgottMajor.Decomp526a
public import LeanLab.HelfgottMajor.ZeroCount1623

/-!
The symmetry of the two sided Gaussian Mellin mass.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.HelfgottMajor
open LeanLab.HelfgottArcs SplitGaussian123

/-- LEAF. Class EASY. P0014 page 27, proof of Theorem 3.1, and page 41 before
display 4.33. Conjugation changes the character to its inverse and reverses
the shift. It preserves summability and the mass of the two sided tail. -/
theorem tail_mass_conj_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ δ ρ.val) ↔
      Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} => mellinMassTerm χ⁻¹ (-δ) ρ.val)) ∧
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) =
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ⁻¹ (-δ) ρ.val) := by
  let I (ψ : DirichletCharacter ℂ q) :=
    {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}
  have hne (ψ : DirichletCharacter ℂ q) (ρ : I ψ) : ρ.val ≠ 1 := by
    intro h
    have hβ := ρ.property.2.2.1
    simp [h] at hβ
  let reflect (ψ : DirichletCharacter ℂ q) (ρ : I ψ) : I ψ⁻¹ :=
    ⟨starRingEnd ℂ ρ.val, by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [ZeroCount1623.LFunction_inv_conj ψ (hne ψ ρ), ρ.property.1, map_zero]
      · simpa using ρ.property.2.1
      · simpa using ρ.property.2.2.1
      · simpa using ρ.property.2.2.2⟩
  let e : I χ ≃ I χ⁻¹ :=
    { toFun := reflect χ
      invFun := fun ρ => ⟨starRingEnd ℂ ρ.val, by
        simpa only [inv_inv] using (reflect χ⁻¹ ρ).property⟩
      left_inv := fun ρ => Subtype.ext (by simp [reflect])
      right_inv := fun ρ => Subtype.ext (by simp [reflect]) }
  have hf : (fun ρ : I χ => mellinMassTerm χ δ ρ.val) =
      (fun ρ : I χ => mellinMassTerm χ⁻¹ (-δ) (e ρ).val) := by
    funext ρ
    change mellinMassTerm χ δ ρ.val = mellinMassTerm χ⁻¹ (-δ) (starRingEnd ℂ ρ.val)
    have hn := congrArg norm (Decomp511b.twisted_mellin_conjugate δ ρ.val)
    rw [Complex.norm_conj] at hn
    have hm := ZeroCount1623.mult_inv_conj χ (hne χ ρ)
    change (ZeroCount1623.mult χ ρ.val : ℝ) * ‖gaussianMellin δ ρ.val‖ =
      (ZeroCount1623.mult χ⁻¹ (starRingEnd ℂ ρ.val) : ℝ) *
        ‖gaussianMellin (-δ) (starRingEnd ℂ ρ.val)‖
    rw [hm, hn]
  change (Summable (fun ρ : I χ => mellinMassTerm χ δ ρ.val) ↔
    Summable (fun ρ : I χ⁻¹ => mellinMassTerm χ⁻¹ (-δ) ρ.val)) ∧
    (∑' ρ : I χ, mellinMassTerm χ δ ρ.val) =
      (∑' ρ : I χ⁻¹, mellinMassTerm χ⁻¹ (-δ) ρ.val)
  rw [hf]
  let mass (ρ : I χ⁻¹) := mellinMassTerm χ⁻¹ (-δ) ρ.val
  exact ⟨e.summable_iff (f := mass), e.tsum_eq mass⟩

end LeanLab.HelfgottMajor
