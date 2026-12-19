/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import IEANTN.Vocabulary.Numerics

/-!
# Node `ZetaLogDerivNegOne.v1`

Pipeline formalization of the two real numerical values of `ζ'/ζ` and `(ζ'/ζ)'` at `s = -1`
from `ZetaLogDerivValues.v1`, derived solely from Comparator-verified
`ZetaLogDeriv.v1.logDeriv_functional_equation`:

* `logDeriv_neg_one`: `ζ'/ζ(-1) = 1.985054 ± 10⁻⁶`
* `deriv_logDeriv_neg_one`: `(ζ'/ζ)'(-1) = -0.937985 ± 10⁻⁶`

Both statements are verbatim copies of `ZetaLogDerivValues.v1.logDeriv_neg_one` and
`ZetaLogDerivValues.v1.deriv_logDeriv_neg_one` (identical canonical statement fingerprints),
placed in a standalone node so they can receive a Comparator receipt without touching
`ZetaLogDerivValues.v1`.
-/

namespace ZetaLogDerivNegOne.v1

open IEANTN

/-- **`ζ'/ζ(-1) = 1.9850537244…`**, verbatim match to `ZetaLogDerivValues.v1.logDeriv_neg_one`.

Carries a `margin 0` site — see `IEANTN.margin`. -/
noncomputable def logDeriv_neg_one : Prop :=
  ∃ c : ℝ, |c - 1.985054| ≤ margin 0 * 1e-6 ∧
    deriv riemannZeta (-1) / riemannZeta (-1) = (c : ℂ)

/-- **`(ζ'/ζ)'(-1) = -0.9379851995…`**, verbatim match to
`ZetaLogDerivValues.v1.deriv_logDeriv_neg_one`.

Carries a `margin 0` site — see `IEANTN.margin`. -/
noncomputable def deriv_logDeriv_neg_one : Prop :=
  ∃ c : ℝ, |c - (-0.937985)| ≤ margin 0 * 1e-6 ∧
    deriv (fun s : ℂ ↦ deriv riemannZeta s / riemannZeta s) (-1) = (c : ℂ)

end ZetaLogDerivNegOne.v1
