/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Vocabulary.Zeta

/-!
# Node `GuthMaynard2024.v1`

Zero-density estimates for the Riemann zeta function from L. Guth and J. Maynard,
*New large value estimates for Dirichlet polynomials*, arXiv:2405.20552v2 (2026; v1 May 2024):

1. `zero_density`: Theorem 1.2 (`N(σ, T) ≪ T^{15(1 - σ)/(3 + 5σ) + o(1)}`).
2. `zero_density_30_13`: the displayed `30/13` bound directly following Theorem 1.2
   ("Combining this with Ingham's estimate when `σ ≤ 7/10`, we obtain
   `N(σ, T) ≪ T^{30(1 - σ)/13 + o(1)}`", equation `(1.4)` in `arXiv:2405.20552v2` and
   `arXiv:2405.20552v1`, not a numbered theorem).
-/

namespace GuthMaynard2024.v1

open IEANTN

/-- **Guth–Maynard zero-density theorem (Theorem 1.2 of `arXiv:2405.20552v2`).** For every `ε > 0`,
there exists `C > 0` such that for all `σ ∈ [1/2, 1)` and `T ≥ 2`,
`zetaN' σ T ≤ C * T ^ (15 * (1 - σ) / (3 + 5 * σ) + ε)`.

Guth and Maynard's `N(σ, T)` counts zeros `ρ` of `ζ(s)` with `Re ρ ≥ σ` and `|Im ρ| ≤ T`, whereas
`IEANTN.zetaN' σ T` counts zeros with `Re ρ ∈ (σ, 1)` and `Im ρ ∈ (0, T)` with multiplicity.
Since `zetaN' σ T ≤ N(σ, T)` for `σ < 1` and `T > 0`, stating the bound for `zetaN'` is a direct
consequence of Theorem 1.2 in the paper. -/
def zero_density : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
    zetaN' σ T ≤ C * T ^ (15 * (1 - σ) / (3 + 5 * σ) + ε)

/-- **Guth–Maynard `30/13` zero-density bound (`arXiv:2405.20552v2`, display `(1.4)` directly
following Theorem 1.2, not a numbered theorem; identically placed in `arXiv:2405.20552v1`).**
For every `ε > 0`, there exists `C > 0` such that for all `σ ∈ [1/2, 1)` and `T ≥ 2`,
`zetaN' σ T ≤ C * T ^ (30 * (1 - σ) / 13 + ε)`.

Guth and Maynard's `N(σ, T)` counts zeros `ρ` of `ζ(s)` with `Re ρ ≥ σ` and `|Im ρ| ≤ T`, whereas
`IEANTN.zetaN' σ T` counts zeros with `Re ρ ∈ (σ, 1)` and `Im ρ ∈ (0, T)` with multiplicity.
Since `zetaN' σ T ≤ N(σ, T)` for `σ < 1` and `T > 0`, stating the bound for `zetaN'` is a direct
consequence of the paper's displayed estimate ("Combining this with Ingham's estimate when
`σ ≤ 7/10`, we obtain `N(σ, T) ≪ T^{30(1 - σ)/13 + o(1)}`"). -/
def zero_density_30_13 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
    zetaN' σ T ≤ C * T ^ (30 * (1 - σ) / 13 + ε)

end GuthMaynard2024.v1
