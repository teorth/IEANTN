/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Node `HelfgottTernary.v1`: a one-sided zero count for Dirichlet `L`-functions

H. A. Helfgott, *The ternary Goldbach problem*, book manuscript, Part I, version of 15 December
2019, display (3.95) on page 86. Only that display is recorded here.

The count is **one-sided**: it runs over zeros with `0 ≤ Im ρ ≤ T`, where the literature the book
cites counts `|Im ρ| ≤ T`. The factor `1/2` this introduces in every term is the easiest thing to
get wrong.
-/

namespace HelfgottTernary.v1

open Real

/-- `N(T, χ)` as the book defines it in §3.7.3.3, page 85: the number of zeros `ρ` of `L(s, χ)` with
`0 < Re ρ < 1` and `0 ≤ Im ρ ≤ T`, counted with multiplicity, a zero with `Im ρ = 0` or `Im ρ = T`
having weight `1/2`.

`∑ᶠ` is `0` when infinitely many terms are nonzero. That does not happen here: the zeros of
`L(s, χ)` in a bounded region are finite in number. -/
noncomputable def zeroCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      0 ≤ ρ.im ∧ ρ.im ≤ T},
    (if ρ.im = 0 ∨ ρ.im = T then 1 / 2 else 1 : ℝ) *
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)

/-- **Display (3.95)**, page 86. For `χ` primitive modulo `q` and `T ≥ 1`,
`N(T, χ) = (T/2π) log(qT/2πe) + O*(0.15 log(qT) + 3.389)`.

The book states this for `χ` non-trivial and adds that it holds for the trivial character as well,
so `q = 1` is included. -/
def zero_count_3_95 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ T : ℝ, 1 ≤ T →
    |zeroCount χ T - T / (2 * π) * log (q * T / (2 * π * exp 1))| ≤ 0.15 * log (q * T) + 3.389

end HelfgottTernary.v1
