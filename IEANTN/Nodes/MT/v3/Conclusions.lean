/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `MT.v3`: Mossinghoff–Trudgian §7 Corollary 1, assembled from network `θ` and `ψ` bounds

Proves the exact statement of `MT.v2.corollary_1` (Mossinghoff and Trudgian,
*Nonnegative trigonometric polynomials and a zero-free region for the Riemann zeta-function*,
J. Number Theory **157** (2015), 329–349, §7 Corollary 1):

`|θ(x) - x| ≤ x · √(8 / (17π)) · (log x / R)^{1/4} · exp(-√(log x / R))`, `R = 6.315`, `x ≥ 149`.

**Why this is its own node version.** `MT.v2.corollary_1` is the paper-faithful node importing
`MT.v1.zero_free_region` and justified by literature citation. This pipeline variant states the
exact same conclusion (identical canonical statement fingerprint) and proves it in Lean in
`Solutions/MT.v3/` across four explicit regimes:
- `[149, 599]`: kernel-checked bit-length bounds on `primorial n` via
  `Chebyshev.theta_eq_log_primorial`;
- `(599, e⁴⁰]`: `Buthe2016.v1.theorem_2_theta` under `PlattTrudgian.v1.rh_up_to`;
- `[e⁴⁰, e⁷²⁹]`: `BKLNW.v2.table8_psi_bound_above` (row `b = 40`) and `BKLNW.v2.corollary_5_1`;
- `[e⁷²⁹, ∞)`: `FKS2.v1.corollary_14`, which decays exponentially faster than `MT.v2.corollary_1`.
-/

namespace MT.v3

open IEANTN Real

/-- **§7, Corollary 1.** For every `x ≥ 149`,

`Eθ x ≤ √(8 / (17π)) · (log x / 6.315)^{1/4} · exp(-√(log x / 6.315))`.

Identical to `MT.v2.corollary_1`, proved in `Solutions/MT.v3/` from `Buthe2016.v1`,
`PlattTrudgian.v1`, `BKLNW.v2`, and `FKS2.v1`. -/
def corollary_1 : Prop :=
  HasClassicalBound Eθ (Real.sqrt (8 / (17 * Real.pi))) (1 / 4 : ℝ) 1 (1263 / 200 : ℝ) 149

end MT.v3
