/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions

/-!
# Node `BKLNW.v3`

Pipeline form of the high branch (`b > 38 log 10`) of Broadbent–Kadiri–Lumley–Ng–Wilk's
Corollary 5.1, complementing `BKLNW.v2` (which proved the low branch `7 ≤ b ≤ 38 log 10` and the
Table 8 tail bound up to `e^25000`).

For each Table 8 row `(β, ε)` with `2β > 38 log 10` and every `x ≥ e^{2β}`,
`ψ(x) − θ(x) < (1 + ε) √x + a₂(2β) x^{1/3}`,
reusing `BKLNW.v1.table8` and `BKLNW.v1.a₂` directly so the statement is definitionally identical to
`BKLNW.v1.corollary_5_1_above`.

The leading term `θ(√x) ≤ (1 + ε) √x` is closed for all `√x ≥ e^β` without gaps by combining:
- `BKLNWNumerics.v1.table8_psi_bound` on `[e^β, e^25000]`,
- `BKLNWNumerics.v1.table8_last_row` (`ε = 7.57240 × 10⁻⁵⁰ ≤ ε(β)`) on `[e^25000, e^26000]`, and
- `PlattTrudgian2021.v1.theorem_1_classical` (row `X = 10000`, antitone above its peak and
  `< 5.32 × 10⁻⁵⁰ < 7.57240 × 10⁻⁵⁰` at `e^26000`) on `[e^26000, ∞)`.
-/

namespace BKLNW.v3

open IEANTN

/-- **Corollary 5.1, high branch (`b = 2β > 38 log 10`)**, as a pipeline node importing the Table 8
computations (`BKLNWNumerics.v1`), Büthe's `(1.7)` (`Buthe.v1`), and the Platt–Trudgian (2021)
classical `ψ` bound (`PlattTrudgian2021.v1`).

Definitionally equal to `BKLNW.v1.corollary_5_1_above`. -/
def corollary_5_1_above : Prop :=
  ∀ p ∈ BKLNW.v1.table8,
    38 * Real.log 10 < (2 : ℝ) * p.1 →
    ∀ x ≥ Real.exp ((2 : ℝ) * p.1),
      Chebyshev.psi x - Chebyshev.theta x <
        (1 + p.2) * x ^ ((1 : ℝ) / 2) + BKLNW.v1.a₂ ((2 : ℝ) * p.1) * x ^ ((1 : ℝ) / 3)

end BKLNW.v3
