/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.Zeta

/-!
# Node `RosserSchoenfeld.v3`: Theorem 1 zero-free region from `ZetaZeroLocations.v1` and `MTY.v1`

Proves the exact statement of `RosserSchoenfeld.v1.zero_free_region` from J. Barkley Rosser and
Lowell Schoenfeld, *Sharper bounds for the Chebyshev functions `θ(x)` and `ψ(x)`*, Math. Comp.
**29** (1975), 243–269, Theorem 1, equation (1.27):

`ζ(σ + it) ≠ 0` for all real `σ, t` with `21 ≤ t` and
`1 - 1 / (9.645908801 * log (t / 17)) ≤ σ`.

**Why this is its own node version.** `RosserSchoenfeld.v1` records the paper-faithful statement
under a `literature` citation with no imports, and has a downstream bridge to
`zero_free_region_classical`. This pipeline variant isolates `zero_free_region` verbatim (with
identical canonical statement fingerprint) and proves it in Lean in
`Solutions/RosserSchoenfeld.v3/` across two regimes:
- `21 ≤ t ≤ 1000`: `9.645908801 * log (t / 17) > 2` (since `exp (21/100) < 21/17` and
  `2 / 9.645908801 < 21/100`), forcing `σ > 1/2`, so `ZetaZeroLocations.v1.located_0_1000`
  (already `lean-comparator` verified with no unverified leaves) rules out any zero;
- `t > 1000`: `17 ^ 12 < 1000 ^ 5` implies `5.558691 * log t ≤ 9.645908801 * log (t / 17)`,
  placing `σ + it` inside `MTY.v1.classical_zero_free_region`.
-/

namespace RosserSchoenfeld.v3

open IEANTN

/-- **Theorem 1, equation (1.27).** No zeroes of `ζ(σ + it)` for `t ≥ 21` and
`σ ≥ 1 - 1 / (9.645908801 * log (t / 17))`.

Identical to `RosserSchoenfeld.v1.zero_free_region`, proved in `Solutions/RosserSchoenfeld.v3/`
from `ZetaZeroLocations.v1.located_0_1000` and `MTY.v1.classical_zero_free_region`. -/
def zero_free_region : Prop :=
  ∀ σ t : ℝ, 21 ≤ t → 1 - 1 / (9.645908801 * Real.log (t / 17)) ≤ σ →
    riemannZeta (σ + t * Complex.I) ≠ 0

end RosserSchoenfeld.v3
