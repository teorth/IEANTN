/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `BKLNWTable8LastRow.v1`

Pipeline derivation of the final row (`b = 25000`) of Broadbent–Kadiri–Lumley–Ng–Wilk Table 8:
`|ψ(x) − x| ≤ 7.57240 × 10⁻⁵⁰ · x` for every `x ∈ [e²⁵⁰⁰⁰, e²⁶⁰⁰⁰]`.

Matches `BKLNWNumerics.v1.table8_last_row` verbatim (identical canonical statement fingerprint),
derived in Lean 4 from the zero-import computation node `FKSNumerics.v1.psi_classical_mid_range`
on `[e²¹⁰⁰, e²⁰⁰⁰⁰⁰]`. Importing `FKSNumerics.v1.psi_classical_mid_range` directly rather than
`FKS.v3.psi_classical_bound` avoids any dependency cycle with `BKLNW.v1`/`BKLNW.v2` (since
`FKS.v3` imports `BKLNW.v1.table8_psi_bound_above` for `[e⁴⁰, e²¹⁰⁰]`).

At `log x = 25000`, `admissibleBound 121.096 (3/2) 2 5.5666305 (exp 25000) ≈ 2.2538 × 10⁻⁵¹`,
which is strictly decreasing on `[e²⁵⁰⁰⁰, e²⁶⁰⁰⁰]` and sits more than `33.5×` below the target
constant `7.57240 × 10⁻⁵⁰`.
-/

namespace BKLNWTable8LastRow.v1

open IEANTN

/-- **BKLNW Table 8, last row (`b = 25000`)**: `|ψ(x) − x| ≤ 7.57240 × 10⁻⁵⁰ · x` for all
`e^25000 ≤ x ≤ e^26000`.

Matches `BKLNWNumerics.v1.table8_last_row` verbatim, proved in `Solutions/BKLNWTable8LastRow.v1`
from `FKSNumerics.v1.psi_classical_mid_range`. -/
def table8_last_row : Prop :=
  ∀ x : ℝ, Real.exp 25000 ≤ x → x ≤ Real.exp 26000 →
    |Chebyshev.psi x - x| ≤ 7.57240e-50 * x

end BKLNWTable8LastRow.v1
