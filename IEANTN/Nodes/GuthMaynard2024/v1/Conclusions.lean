/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Vocabulary.Zeta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Node `GuthMaynard2024.v1`

Foundational operator-Gram, continuous Sobolev, and zero-density crossover components from
L. Guth and J. Maynard, *New large value estimates for Dirichlet polynomials*, arXiv:2405.20552
(2024), together with A. E. Ingham, *On the estimation of `N(σ, T)`*, Quart. J. Math. Oxford Ser.
**11** (1940), 201–210:

1. `hollow_gram_decomposition`: exact diagonal-plus-hollow phase-difference Gram expansion of the
   dyadic Dirichlet polynomial square sum `∑_{N < n ≤ 2N} ‖∑_{t ∈ W} f(t) n^{i t}‖²`.
2. `lemma_4_2_centered_cubic_gram`: Guth–Maynard Lemma 4.2 in spectral-theorem-free unit-vector
   operator form, bounding `|W|³ V⁶ / (4 N³)` via the hollow Gram operator `H` without Hermitian
   eigendecomposition.
3. `continuous_gallagher_sobolev`: 1D continuous Gallagher–Sobolev inequality bounding
   `∑_{s ∈ W₀} ‖G(s)‖²` on any `1`-separated finite set `W₀ ⊆ [0, 4 D]`.
4. `zero_density_30_13_crossover`: deduction of the uniform `30/13` zero-density exponent for
   `IEANTN.zetaN'` across `σ ∈ [1/2, 1)` from Ingham's `3(1 - σ)/(2 - σ)` bound (`σ ≤ 7/10`) and
   Guth–Maynard's `15(1 - σ)/(5σ + 3)` bound (`σ > 7/10`).
-/

namespace GuthMaynard2024.v1

open IEANTN MeasureTheory

/-- **Exact dyadic hollow-Gram decomposition.** For every `N ≥ 1`, finite frequency set
`W : Finset ℝ`, and coefficients `f : ℝ → ℂ`, the dyadic frequency energy splits into the exact
diagonal term `N ∑_{t ∈ W} ‖f(t)‖²` and the off-diagonal hollow phase-difference Gram sum. -/
def hollow_gram_decomposition : Prop :=
  ∀ (N : ℕ) (W : Finset ℝ) (f : ℝ → ℂ), 0 < N →
    (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) =
      (N : ℝ) * (∑ t ∈ W, ‖f t‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (star (f t₁) * f t₂ *
            if t₁ = t₂ then 0
            else ∑ n ∈ Finset.Ioc N (2 * N),
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)).re

/-- **Guth–Maynard Lemma 4.2 (centered cubic hollow-Gram inequality).** In unit-vector operator
form (`∑_{t ∈ W} ‖u(t)‖² = 1`), whenever `2 N² < |W| V²` and the dyadic Dirichlet energy is at
least `|W| V² / N`, the hollow Gram image `h(t₁) = ∑_{t₂ ∈ W} H(t₁, t₂) u(t₂)` satisfies
`|W|³ V⁶ / (4 N³) ≤ N ∑ ‖h‖² + ∑ Re(conj(h(t₁)) h(t₂) H(t₁, t₂))`. -/
def lemma_4_2_centered_cubic_gram : Prop :=
  ∀ (N : ℕ) (V : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),
    0 < N → 0 < V →
    2 * (N : ℝ) ^ 2 < (W.card : ℝ) * V ^ 2 →
    (∑ t ∈ W, ‖u t‖ ^ 2) = 1 →
    (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤
      (∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) →
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ ↦
      if t₁ = t₂ then 0
      else ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ ↦ ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    (W.card : ℝ) ^ 3 * V ^ 6 / (4 * (N : ℝ) ^ 3) ≤
      (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re

/-- **1D continuous Gallagher–Sobolev inequality on `1`-separated sets.** For any `D ≥ 0`, any
`1`-separated finite set `W₀ ⊆ [0, 4 D]`, and any differentiable `G : ℝ → ℂ` with continuous
derivative `G'`, the discrete `ℓ²` energy on `W₀` is bounded by the `H¹` integral energy on
`[0, 4 D + 1]`. -/
def continuous_gallagher_sobolev : Prop :=
  ∀ (D : ℝ) (W₀ : Finset ℝ) (G G' : ℝ → ℂ),
    0 ≤ D →
    (∀ s₁ ∈ W₀, ∀ s₂ ∈ W₀, s₁ ≠ s₂ → 1 ≤ dist s₁ s₂) →
    (∀ s ∈ W₀, 0 ≤ s ∧ s ≤ 4 * D) →
    (∀ τ : ℝ, HasDerivAt G (G' τ) τ) →
    Continuous G' →
    (∑ s ∈ W₀, ‖G s‖ ^ 2) ≤
      2 * (∫ τ in (0 : ℝ)..(4 * D + 1), ‖G τ‖ ^ 2) +
        ∫ τ in (0 : ℝ)..(4 * D + 1), ‖G' τ‖ ^ 2

/-- **Guth–Maynard Theorem 1.2 zero-density crossover (`30/13` exponent on `IEANTN.zetaN'`).**
Combining Ingham's `3(1 - σ)/(2 - σ)` bound with Guth–Maynard's `15(1 - σ)/(5σ + 3)` bound at the
crossover abscissa `σ = 7/10` yields the uniform `30/13` zero-density bound on `zetaN' σ T` across
`σ ∈ [1/2, 1)` for all `T ≥ 2`. -/
def zero_density_30_13_crossover : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
      zetaN' σ T ≤ C * T ^ ((3 * (1 - σ)) / (2 - σ) + ε)) →
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
      zetaN' σ T ≤ C * T ^ ((15 * (1 - σ)) / (5 * σ + 3) + ε)) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → σ < 1 → 2 ≤ T →
      zetaN' σ T ≤ C * T ^ ((30 / 13 : ℝ) * (1 - σ) + ε)

end GuthMaynard2024.v1
