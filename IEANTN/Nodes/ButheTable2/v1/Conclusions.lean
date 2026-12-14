/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.Buthe.v1.Tables

/-!
# Node `ButheTable2.v1`

Pipeline proof of all 31 dyadic rows (62 upper and lower bounds) of Jan Büthe's Table 2
(*An analytic method for bounding `ψ(x)`*, Math. Comp. **87** (2018), 1991–2009):

For every row `(x, M⁻, M⁺)` of `Buthe.v1.table_2` and every `t ∈ [x, 2x]`,
`M⁻ ≤ (li(t) − π*(t)) · (log t) / √t ≤ M⁺`.

Matches `Buthe.v1.table_2_interval_bounds` verbatim (identical canonical statement fingerprint),
proved in `Solutions/ButheTable2.v1` solely from `ButheNumerics.v1.eq_6_2` and
`Buthe.v1.table_1_interval_bounds` without relying on the paper's false integral bound (6.14).

The proof uses Stieltjes partial summation relating `π*(t) = ∑_{n ≤ t} Λ(n) / log n` to `ψ(t)`
together with integration by parts for `li(t)` at basepoint `a = 100`, the certified basepoint
bound `|li(100) − π*(100) − (100 − ψ(100)) / log 100| ≤ 1`, the elementary antiderivative
`G₃(t) = (2√t / log² t)(1 + 4/log t + 48/log² t)` for `t ≥ e¹⁶`, cumulative piecewise bounds
across all 31 Table 1 intervals, and exact endpoint monotonicity on each `[x, 2x]`.
-/

namespace ButheTable2.v1

open IEANTN

/-- **Büthe Table 2.** If `(x, M⁻, M⁺)` is a row of `Buthe.v1.table_2`, then
`M⁻ ≤ (li(t) − π*(t)) · (log t) / √t ≤ M⁺` for every `t ∈ [x, 2x]`.

Matches `Buthe.v1.table_2_interval_bounds` verbatim, proved in `Solutions/ButheTable2.v1` from
`ButheNumerics.v1.eq_6_2` and `Buthe.v1.table_1_interval_bounds`. -/
def table_2_interval_bounds : Prop :=
  ∀ p ∈ Buthe.v1.table_2, ∀ t : ℝ,
    p.1 ≤ t → t ≤ 2 * p.1 →
      p.2.1 ≤ (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t ∧
        (li t - riemannPrimeCounting t) * Real.log t / Real.sqrt t ≤ p.2.2

end ButheTable2.v1
