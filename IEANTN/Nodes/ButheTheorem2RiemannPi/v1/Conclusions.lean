/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `ButheTheorem2RiemannPi.v1`

Pipeline proof of Jan Büthe's Theorem 2 equation (1.8) (*An analytic method for bounding `ψ(x)`*,
Math. Comp. **87** (2018), 1991–2009):

`|li(x) − π*(x)| < √x / log x` for every `2 ≤ x ≤ 10¹⁹`.

Matches `Buthe.v1.theorem_2_li_minus_riemann_pi` verbatim (identical canonical statement
fingerprint), using three non-refuted inputs:
* `ButheNumerics.v1.li_minus_riemann_pi_below_1e7` on `[2, 10⁷]`,
* `ButheNumerics.v1.eq_6_2` on `[100, 5 · 10¹⁰]`,
* `Buthe.v1.table_1_interval_bounds` on `[10¹⁰, 10¹⁹]`.

On `[10⁷, 10¹⁹]`, the proof applies Stieltjes partial summation relating
`π*(x) = ∑_{n ≤ x} Λ(n)/log n` to `ψ(x)` together with integration by parts for `li(x)` at
basepoint `a = 100`, an explicit certified evaluation
`|li(100) − π*(100) − (100 − ψ(100))/log 100| ≤ 1`, and the elementary antiderivative
`G₃(t) = (2√t / log² t)(1 + 4/log t + 48/log² t)` for `t ≥ e¹⁶`, closing in five piecewise regimes
across `eq_6_2` and `Buthe.v1.table_1`.
-/

namespace ButheTheorem2RiemannPi.v1

open IEANTN

/-- **Büthe Theorem 2, equation (1.8).** `|li(x) − π*(x)| < √x / log x` for `2 ≤ x ≤ 10¹⁹`.

Matches `Buthe.v1.theorem_2_li_minus_riemann_pi` verbatim, proved in
`Solutions/ButheTheorem2RiemannPi.v1` from `ButheNumerics.v1.li_minus_riemann_pi_below_1e7`,
`ButheNumerics.v1.eq_6_2`, and `Buthe.v1.table_1_interval_bounds`. -/
def theorem_2_li_minus_riemann_pi : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 10 ^ (19 : ℕ) →
    |li x - riemannPrimeCounting x| < Real.sqrt x / Real.log x

end ButheTheorem2RiemannPi.v1
