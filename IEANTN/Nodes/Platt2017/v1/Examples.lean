/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.KLN.v1.Conclusions
import IEANTN.Nodes.Platt2017.v1.Conclusions

/-!
# Examples for `Platt2017.v1`

Platt's verification and the KLN density estimate meet at `H₀ = 30 610 046 000`.
-/

namespace Platt2017.v1.Examples

open IEANTN

/-- Even at `σ = 1/2` the density count vanishes: the line itself is excluded.
The sum is over the empty type, not merely a `tsum` that evaluates to zero. -/
private lemma density_eq_zero (h : rh_up_to) {σ T : ℝ} (hσ : 1 / 2 ≤ σ)
    (hT : T ≤ 30610046000) : zetaN' σ T = 0 := by
  have : IsEmpty (zetaZeroesIn (Set.Ioo σ 1) (Set.Ioo 0 T)) := by
    constructor
    rintro ⟨ρ, ⟨hβ, hβ'⟩, ⟨hγ, hγ'⟩, hz⟩
    refine h.false ⟨ρ, ⟨hσ.trans_lt hβ, hβ'⟩, ⟨hγ.le, ?_⟩, hz⟩
    norm_num
    exact hγ'.le.trans hT
  exact tsum_empty

/-- The same two constants in KLN work all the way down to `T = 1`, where both
logarithmic factors vanish. -/
example (h : rh_up_to) (hk : KLN.v1.zero_density) (σ : ℝ) (hσ : 0.75 ≤ σ) (hσ' : σ < 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ T : ℝ, 1 ≤ T →
      zetaN' σ T ≤ C₁ * T ^ (8 * (1 - σ) / 3) * Real.log T ^ (5 - 2 * σ) +
        C₂ * Real.log T ^ (2 : ℕ) := by
  obtain ⟨C₁, C₂, h₁, h₂, hb⟩ := hk σ hσ hσ'
  refine ⟨C₁, C₂, h₁, h₂, fun T hT => ?_⟩
  rcases le_or_gt T 30610046000 with hlow | hhigh
  · rw [density_eq_zero h (by linarith) hlow]
    have hlog := Real.log_nonneg hT
    positivity
  · exact hb T (by norm_num; exact hhigh.le)

end Platt2017.v1.Examples
