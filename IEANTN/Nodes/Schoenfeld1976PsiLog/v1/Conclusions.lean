/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.Zeta
import Mathlib.NumberTheory.Chebyshev

/-!
# Node `Schoenfeld1976PsiLog.v1`: Theorem 7*, equations `(5.5a*)` and `(5.5b*)`

Proves the exact verbatim statements of `Schoenfeld1976.v1.psi_log_5_5a` and
`Schoenfeld1976.v1.psi_log_lower_5_5b` from Lowell Schoenfeld,
*Sharper bounds for the Chebyshev functions `θ(x)` and `ψ(x)`. II*,
Math. Comp. **30** (1976), 337–360, Theorem 7* (p. 357):

* `(5.5a*)`: `|ψ(x) − x| < 0.0220646 x / log x` for every `x ≥ 161971`;
* `(5.5b*)`: `−0.0220646 x / log x < ψ(x) − x` for every `x ≥ 89909`.

**Why this is its own node.** `Schoenfeld1976.v1` groups all eight displays of Theorem 11 and
Theorem 7* under `literature` citations with no imports, and IEANTN verifies a node all at once.
This pipeline node isolates the two `ψ(x)` displays `(5.5a*)` and `(5.5b*)` verbatim (with
identical canonical statement fingerprints) and proves both in Lean in
`Solutions/Schoenfeld1976PsiLog.v1/` from three network bounds:

* `[e²⁵⁰⁰⁰, ∞)`: `FKS.v3.psi_classical_bound`;
* `[e²⁰, e²⁵⁰⁰⁰]`: `BKLNW.v2.table8_psi_bound_above` (rows `b = 20` and `b = 40`);
* `[200939, e²⁰]` (lower) / `[195055, e²⁰]` (upper): `ButheNumerics.v1.eq_6_2`;
* `[89909, 200939]` (lower) and `[161971, 195055]` (upper): `ButheNumerics.v1.eq_6_2` anchored at
  `x₀ = 11776` and `x₁ = 211949`, combined with kernel-checked Pocklington primality certificates
  for all primes and prime powers in `(11776, 211949]` (requiring zero compositeness checks since
  `Λ(n) ≥ 0` everywhere).

The explicit `IEANTN.RiemannHypothesisUpTo 1894438.5122` premise is retained verbatim so the
canonical statement fingerprints match `Schoenfeld1976.v1` exactly.
-/

namespace Schoenfeld1976PsiLog.v1

/-- **Theorem 7*, (5.5a*).** `|ψ(x) − x| < 0.0220646 x / log x` for `x ≥ 161971`.

Identical statement (same canonical statement fingerprint) to `Schoenfeld1976.v1.psi_log_5_5a`. -/
def psi_log_5_5a : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 161971 ≤ x →
    |Chebyshev.psi x - x| < 0.0220646 * x / Real.log x

/-- **Theorem 7*, (5.5b*).** `−0.0220646 x / log x < ψ(x) − x` for `x ≥ 89909`.

Identical statement (same canonical statement fingerprint) to
`Schoenfeld1976.v1.psi_log_lower_5_5b`. -/
def psi_log_lower_5_5b : Prop :=
  IEANTN.RiemannHypothesisUpTo 1894438.5122 → ∀ x : ℝ, 89909 ≤ x →
    -(0.0220646 * x / Real.log x) < Chebyshev.psi x - x

end Schoenfeld1976PsiLog.v1
