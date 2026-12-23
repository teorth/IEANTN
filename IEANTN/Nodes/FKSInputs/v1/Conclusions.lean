/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.Zeta

/-!
# Node `FKSInputs.v1`

Two mesh-independent bounds used by Fiori, Kadiri and Swidinsky (arXiv:2204.02588v3). Neither
asserts a bound of admissible shape. In particular the zero-density input counts actual
zeros, not increments of a smooth upper bound.
-/

namespace FKSInputs.v1
open IEANTN Real

/-- **Positive majorant** for the step from FKS Proposition 3.4 to (3.5), for large `x`.
Apply Cully-Hugill and Johnston (arXiv:2111.10001v5, Theorem 1.2 and Table 4) at `2T/5`.
After taking absolute values, pair conjugates with multiplicity, use `|ρ| ≥ γ` for `γ > 0`
and enlarge the nonnegative sum to the open cutoff. No signed formula at `T` is needed. -/
def perron : Prop :=
  ∀ x T : ℝ, exp 200000 ≤ x → 3 * log x < T → T < √x / 3 →
    Eψ x ≤ 2 * zetaZeroesSum Set.univ (Set.Ioo 0 T)
      (fun z ↦ exp (log x * (z.re - 1)) / z.im) + 2 * log x ^ 2 / T

/-- **FKS Corollary 2.9, (2.17)**, restricted to the last strip at log heights at least
35, with the larger `c₂` from §5. The endpoint argument needs admissible parameters;
the Table 8 instance remains to be justified. Zeros exactly on a cut go to the lower
strip, so the open real-part convention in `zetaN'` suffices. -/
def density_bound : Prop :=
  ∀ σ u : ℝ, 0.99 ≤ σ → σ < 1 → 35 ≤ u →
    zetaN' σ (exp u) ≤ 17.4194 * exp ((8 / 3) * (1 - σ) * u) * u ^ (5 - 2 * σ) +
      2.9089 * u ^ 2

end FKSInputs.v1
