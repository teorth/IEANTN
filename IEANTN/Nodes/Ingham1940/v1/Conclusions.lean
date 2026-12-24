/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Vocabulary.Zeta

/-!
# Node `Ingham1940.v1`

Ingham's classical zero-density estimate for the Riemann zeta function from A. E. Ingham,
*On the estimation of `N(σ, T)`*, Quart. J. Math. Oxford Ser. **11** (1940), 201–202
(`doi:10.1093/qmath/os-11.1.201`).
-/

namespace Ingham1940.v1

open IEANTN

/-- **Ingham's zero-density theorem (1940).** There exists `C > 0` such that for all
`σ ∈ [1/2, 1)` and `T ≥ 2`,
`zetaN' σ T ≤ C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5`.

In Ingham's paper (and Titchmarsh, *The Theory of the Riemann Zeta-Function*, §9.19), `N(σ, T)`
counts nontrivial zeros `ρ = β + iγ` of `ζ(s)` with `β ≥ σ` and `0 < γ ≤ T` (or `|γ| ≤ T`),
whereas `IEANTN.zetaN' σ T` counts zeros with `Re ρ ∈ (σ, 1)` and `Im ρ ∈ (0, T)` with
multiplicity. Since `zetaN' σ T ≤ N(σ, T)` for all `σ < 1` and `T > 0`, this bound for `zetaN'`
is a direct consequence of Ingham's theorem. -/
def zero_density : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
    zetaN' σ T ≤ C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5

end Ingham1940.v1
