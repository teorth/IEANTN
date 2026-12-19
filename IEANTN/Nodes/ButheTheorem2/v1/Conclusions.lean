/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `ButheTheorem2.v1`: Büthe (2018) Theorem 2 equations `(1.5)` and `(1.7)`

Proves the exact statements of `Buthe.v1.theorem_2_psi` and `Buthe.v1.theorem_2_theta_lower` from
Jan Büthe, *An analytic method for bounding `ψ(x)`*, Math. Comp. **87** (2018), 1991–2009,
Theorem 2:

* `(1.5)`: `|x - ψ(x)| ≤ 0.94 √x` for every `11 < x ≤ 10¹⁹`;
* `(1.7)`: `0.05 √x < x - θ(x)` for every `1 ≤ x ≤ 10¹⁹`.

**Why this is its own node family.** `Buthe.v1` bundles eight conclusions (including the refuted
`(1.6)` and the algorithmic Table 1 and Table 2 inputs) and IEANTN verifies a node all at once.
This pipeline node isolates `(1.5)` and `(1.7)` verbatim (with identical canonical statement
fingerprints to `Buthe.v1`) and proves both in Lean in `Solutions/ButheTheorem2.v1/` solely from
the two underlying data inputs `ButheNumerics.v1.eq_6_2` (the Eratosthenes-sieve bound on
`[100, 5·10¹⁰]`) and `Buthe.v1.table_1_interval_bounds` (Table 1 on `[10¹⁰, 10¹⁹]`), keeping the
dependency graph completely acyclic:
- `(1.5)` combines kernel-verified prime-log bounds on `(11, 100)`, `eq_6_2` on `[100, 5·10¹⁰]`,
  and all 31 dyadic rows of `table_1` covering `[10¹⁰, 10¹⁹]`;
- `(1.7)` combines kernel-verified prime-log bounds on `[1, 1600)` with Mathlib's
  `Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi` (`ψ(√x) ≤ ψ(x) - θ(x)`), applying `(1.5)` at
  `√x` alongside `eq_6_2` on `[1600, 5·10¹⁰]` and `(1.5)` on `[10¹⁰, 10¹⁹]`.
-/

namespace ButheTheorem2.v1

open IEANTN
open scoped Chebyshev

/-- **Theorem 2, equation (1.5).** `|x − ψ(x)| ≤ 0.94 √x` for `11 < x ≤ 10¹⁹`.

Identical to `Buthe.v1.theorem_2_psi`, proved in `Solutions/ButheTheorem2.v1/` from
`ButheNumerics.v1.eq_6_2` and `Buthe.v1.table_1_interval_bounds`. -/
def theorem_2_psi : Prop :=
  ∀ x : ℝ, 11 < x → x ≤ 10 ^ (19 : ℕ) → |x - Chebyshev.psi x| ≤ 0.94 * Real.sqrt x

/-- **Theorem 2, equation (1.7).** `x − θ(x) > 0.05 √x` for `1 ≤ x ≤ 10¹⁹`.

Identical to `Buthe.v1.theorem_2_theta_lower`, proved in `Solutions/ButheTheorem2.v1/` from
`ButheNumerics.v1.eq_6_2` and `Buthe.v1.table_1_interval_bounds`. -/
def theorem_2_theta_lower : Prop :=
  ∀ x : ℝ, 1 ≤ x → x ≤ 10 ^ (19 : ℕ) → 0.05 * Real.sqrt x < x - Chebyshev.theta x

end ButheTheorem2.v1
