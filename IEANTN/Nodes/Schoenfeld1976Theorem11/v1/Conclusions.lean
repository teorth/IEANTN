/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Schoenfeld1976.v1.Conclusions
import IEANTN.Vocabulary.Zeta
import Mathlib.NumberTheory.Chebyshev

/-!
# Node `Schoenfeld1976Theorem11.v1`: Schoenfeld (1976) Theorem 11

Proves the exact three displays of Theorem 11 — equations `(7.2)`, `(7.3)`, and the
corrigendum-corrected `(7.4)` — from Lowell Schoenfeld, *Sharper bounds for the Chebyshev
functions θ(x) and ψ(x). II*, Math. Comp. **30** (1976), 337–360 (printed p. 342; corrigendum
Math. Comp. **30** (1976), no. 136, p. 900).

**Why this is its own pipeline node.** `Schoenfeld1976.v1` keeps all eight conclusions of the paper
(Theorem 11 and Theorem 7*) together under `literature` justifications. Since IEANTN verification is
per node and all-or-nothing, isolating Theorem 11 into its own pipeline node lets `(7.2)`, `(7.3)`,
and `(7.4)` receive Comparator receipts together without waiting on the remaining displays of
Theorem 7*. All three definitions reuse `Schoenfeld1976.v1.epsilon0` and keep the explicit premise
`IEANTN.RiemannHypothesisUpTo 1894438.5122`, so their canonical statement fingerprints match
`Schoenfeld1976.v1` identically.

The proof in `Solutions/Schoenfeld1976Theorem11.v1/` combines kernel-checked finite ranges
(`[1, 17)`, `[17, 35)`, and `[101, 1423)`) with `Buthe.v1`, Comparator-verified
`Schoenfeld1976Numerics.v1.psi_error_b23` (which consumes the `RiemannHypothesisUpTo 1894438.5122`
premise), Comparator-verified `BKLNW.v2.corollary_5_1`, and Comparator-verified
`FKS.v3.psi_classical_bound` and `FKS2.v1.corollary_14`.
-/

namespace Schoenfeld1976Theorem11.v1

/-- **Theorem 11, (7.2).** `|ψ(x) − x| < x ε₀(x)` for `x ≥ 17`, assuming RH up to
`1894438.5122`.

Identical to `Schoenfeld1976.v1.psi_theorem_11`, proved in `Solutions/Schoenfeld1976Theorem11.v1/`
from `Buthe.v1.theorem_2_psi`, `Schoenfeld1976Numerics.v1.psi_error_b23`, and
`FKS.v3.psi_classical_bound`. -/
def psi_theorem_11 : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 17 ≤ x →
    |Chebyshev.psi x - x| < x * Schoenfeld1976.v1.epsilon0 x

/-- **Theorem 11, (7.3).** `|θ(x) − x| < x ε₀(x)` for `x ≥ 101`, assuming RH up to
`1894438.5122`.

Identical to `Schoenfeld1976.v1.theta_theorem_11`, proved in `Solutions/Schoenfeld1976Theorem11.v1/`
from `Buthe.v1.theorem_2_theta`, `Buthe.v1.theorem_2_theta_lower`,
`Schoenfeld1976Numerics.v1.psi_error_b23`, `BKLNW.v2.corollary_5_1`, and
`FKS2.v1.corollary_14`. -/
def theta_theorem_11 : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 101 ≤ x →
    |Chebyshev.theta x - x| < x * Schoenfeld1976.v1.epsilon0 x

/-- **Theorem 11, (7.4).** `θ(x) − x ≤ ψ(x) − x < x ε₀(x)` for `x ≥ 1`, assuming RH up to
`1894438.5122`.

Identical to `Schoenfeld1976.v1.psi_upper_theorem_11` (the published corrigendum form,
Math. Comp. **30** (1976), no. 136, p. 900). Proved in `Solutions/Schoenfeld1976Theorem11.v1/` from
`psi_theorem_11` for `x ≥ 17`, Mathlib's `Chebyshev.theta_le_psi`, and the kernel-checked finite
bound `10^n · lcm(1, …, n) < 27^n` (`27/10 < e`) for `1 ≤ n ≤ 16` noted in issue #335. -/
def psi_upper_theorem_11 : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 1 ≤ x →
    Chebyshev.theta x - x ≤ Chebyshev.psi x - x ∧
      Chebyshev.psi x - x < x * Schoenfeld1976.v1.epsilon0 x

end Schoenfeld1976Theorem11.v1
