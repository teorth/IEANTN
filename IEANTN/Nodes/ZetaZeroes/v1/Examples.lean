/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.ZetaZeroes.v1.Conclusions

/-!
# Examples for `ZetaZeroes.v1`
-/

namespace ZetaZeroes.v1.Examples

/-- Compactness controls the zero set of the regularized function away from the pole. -/
example (hfin : finite_zeroes_on_compact) (heq : zeta_eq_zero_iff_zeta1)
    (K : Set ℂ) (hK : IsCompact K) (hp : (1 : ℂ) ∉ K) :
    {s ∈ K | riemannZeta₁ s = 0}.Finite := by
  apply (hfin K hK hp).subset
  intro s hs
  have hne : s ≠ 1 := by
    intro h
    exact hp (h ▸ hs.1)
  exact ⟨hs.1, (heq s hne).mpr hs.2⟩

end ZetaZeroes.v1.Examples
