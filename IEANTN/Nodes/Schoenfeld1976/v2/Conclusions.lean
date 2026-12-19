/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.Zeta
import Mathlib.NumberTheory.Chebyshev

/-!
# Node `Schoenfeld1976.v2`: Theorem 7*, equations `(5.6a*)` and `(5.6b*)`

Proves the exact statements of `Schoenfeld1976.v1.theta_log_upper_5_6a` and
`Schoenfeld1976.v1.psi_theta_log_5_6b` from Lowell Schoenfeld,
*Sharper bounds for the Chebyshev functions `θ(x)` and `ψ(x)`. II*,
Math. Comp. **30** (1976), 337–360, Theorem 7* (p. 357):

* `(5.6a*)`: `θ(x) − x < 0.0201384 x / log x` for every `x > 1`;
* `(5.6b*)`: `|ψ(x) − x| < 0.0077629 x / log x` and `|θ(x) − x| < 0.0077629 x / log x`
  for every `x ≥ e²²`.

**Why this is its own node version.** `Schoenfeld1976.v1` carries all eight displays of
Theorem 11 and Theorem 7* under `literature` citations with no imports, and IEANTN verifies a node
all at once. This pipeline variant isolates the two Theorem 7* displays `(5.6a*)` and `(5.6b*)`
verbatim (with identical canonical statement fingerprints) and proves both in Lean in
`Solutions/Schoenfeld1976.v2/` from existing network bounds across three regimes:
- `(1, 10¹⁹]` / `[e²², 10¹⁹]`: `Buthe.v1.theorem_2_psi`, `Buthe.v1.theorem_2_theta_lower`, and
  `Buthe.v4.theorem_2_theta`;
- `(10¹⁹, e²⁵⁰⁰⁰]`: `BKLNW.v2.table8_psi_bound_above` (row `b = 40`) and `BKLNW.v2.corollary_5_1`;
- `(e²⁵⁰⁰⁰, ∞)`: `FKS.v3.psi_classical_bound` and `FKS2.v1.corollary_14`.

The explicit `IEANTN.RiemannHypothesisUpTo 1894438.5122` premise is retained verbatim so the
canonical statement fingerprints match `Schoenfeld1976.v1` exactly; the proof discharges the bounds
via the stronger upstream RH verifications imported transitively by `Buthe.v1`/`Buthe.v4` and
`BKLNW.v2`/`FKS.v3`/`FKS2.v1`.
-/

namespace Schoenfeld1976.v2

/-- **Theorem 7*, (5.6a*).** `θ(x) − x < 0.0201384 x / log x` for `x > 1`.

Identical to `Schoenfeld1976.v1.theta_log_upper_5_6a`, proved in `Solutions/Schoenfeld1976.v2/`
from `Buthe.v1.theorem_2_theta_lower`, `BKLNW.v2.table8_psi_bound_above`, and
`FKS2.v1.corollary_14`. -/
def theta_log_upper_5_6a : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 1 < x →
    Chebyshev.theta x - x < 0.0201384 * x / Real.log x

/-- **Theorem 7*, (5.6b*).** `|ψ(x) − x|` and `|θ(x) − x|` are both `< 0.0077629 x / log x` for
`x ≥ e²²`.

Identical to `Schoenfeld1976.v1.psi_theta_log_5_6b`, proved in `Solutions/Schoenfeld1976.v2/` from
`Buthe.v1.{theorem_2_psi, theorem_2_theta_lower}`, `Buthe.v4.theorem_2_theta`,
`BKLNW.v2.{table8_psi_bound_above, corollary_5_1}`, `FKS.v3.psi_classical_bound`, and
`FKS2.v1.corollary_14`. -/
def psi_theta_log_5_6b : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, Real.exp 22 ≤ x →
    |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
      |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x

end Schoenfeld1976.v2
