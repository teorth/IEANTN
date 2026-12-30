/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import IEANTN.Nodes.RosserYoheSchoenfeld.v1.Conclusions

/-!
# Examples for `RosserYoheSchoenfeld.v1`

Recover the critical-line assertion from the empty upper-right rectangle. The height is
`A` rounded down, not the next integer; no count or simplicity of the zeroes is needed.
-/

namespace RosserYoheSchoenfeld.v1.Examples

open scoped ComplexConjugate

/-- Conjugation gives the same exclusion down to ordinate `-1894438.5122`, inclusive. -/
private lemma re_le_half (h : rh_up_to) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hβ : ρ.re < 1) (hγ : |ρ.im| ≤ 1894438.5122) : ρ.re ≤ 1 / 2 := by
  by_contra! hright
  rcases le_total 0 ρ.im with hp | hn
  · exact h.false ⟨ρ, ⟨hright, hβ⟩, ⟨hp, (le_abs_self _).trans hγ⟩, hz⟩
  · refine h.false ⟨conj ρ, ⟨hright, hβ⟩, ?_, ?_⟩
    · rw [Complex.conj_im]
      exact ⟨neg_nonneg.mpr hn, (neg_le_abs _).trans hγ⟩
    · change riemannZeta (conj ρ) = 0
      rw [riemannZeta_conj, hz, map_zero]

/-- The functional equation then rules out the left half of the strip as well. -/
example (h : rh_up_to) (ρ : ℂ) (hz : riemannZeta ρ = 0) (hβ : ρ.re ∈ Set.Ioo 0 1)
    (hγ : |ρ.im| ≤ 1894438.5122) : ρ.re = 1 / 2 := by
  have hn (n : ℕ) : ρ ≠ -n := by
    intro he
    have hp := hβ.1
    rw [he, Complex.neg_re, Complex.natCast_re] at hp
    exact (neg_nonpos.mpr (Nat.cast_nonneg n)).not_gt hp
  have h1 : ρ ≠ 1 := fun he => hβ.2.ne (by rw [he, Complex.one_re])
  have hz' : riemannZeta (1 - ρ) = 0 := by rw [riemannZeta_one_sub hn h1, hz, mul_zero]
  have hβ' : (1 - ρ).re < 1 := by simpa using hβ.1
  have hγ' : |(1 - ρ).im| ≤ 1894438.5122 := by simpa using hγ
  refine le_antisymm (re_le_half h hz hβ.2 hγ) ?_
  have hleft := re_le_half h hz' hβ' hγ'
  rw [Complex.sub_re, Complex.one_re] at hleft
  linarith

end RosserYoheSchoenfeld.v1.Examples
