/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Nodes.JohnstonYang.v1.Tables

/-!
# Node `JohnstonYang.v3`

Corollary 1.2 of Johnston and Yang, *Some explicit estimates for the error term in the prime number
theorem*, J. Math. Anal. Appl. **527** (2023) 127460, restated from `JohnstonYang.v1` with
different imports.

The paper proves it from Theorem 1.1 with a direct computation below `599`, Büthe's `θ` bound up
to `e^58` and BKLNW's Corollary 5.1 above. None of that is needed. Below `e^36` the `x − θ(x)` side
is at most `x`, which the first row's bound already exceeds, and the `θ(x) − x` side is at most
`ψ(x) − x`. From `e^36` up, Rosser and Schoenfeld's `ψ(x) − θ(x) < 1.42620 √x` is far below
`0.01 x (log x)^B exp(−C √(log x))` for every row. So this version imports Table 1 of Theorem 1.1
and (3.36) of Rosser and Schoenfeld, and nothing else.
-/

namespace JohnstonYang.v3

open IEANTN

/-- **Corollary 1.2.** For each row `(X, A, B, C, ε₀)` of Table 1,
`|θ(x) − x| ≤ (A + 0.01) x (log x)^B exp(−C √(log x))` for every `x` with `log x ≥ X`.

Identical to `JohnstonYang.v1.corollary_1_2`. -/
def corollary_1_2 : Prop :=
  ∀ X A B C ε : ℝ, (X, A, B, C, ε) ∈ JohnstonYang.v1.table1 →
    HasClassicalBound Eθ (A + 0.01) B C 1 (Real.exp X)

end JohnstonYang.v3
