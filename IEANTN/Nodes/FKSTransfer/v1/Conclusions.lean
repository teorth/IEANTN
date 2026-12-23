/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.Numerics

/-!
# Node `FKSTransfer.v1`: the FKS upper tail from cumulative zero counts

Proves the exact statement of `FKSNumerics.v1.psi_classical_above_e200000` (the row
`log x₀ = 200000`, `A = 121.0360`, of the table of Theorem 1.2 in Fiori, Kadiri and Swidinsky,
arXiv:2204.02588v3) from a Perron majorant and a zero-density estimate (`FKSInputs.v1`), the
zero-free region (`MT.v1`), the strip and the first ordinate (`ZetaZeroes.v1`, `LowZeroes.v1`)
and the error in the zero count (`ZeroCountOpen.v1`).

**Why this is its own node.** `FKSNumerics.v1` cites the row, whose proof evaluates (5.2). This
node states it verbatim (same canonical statement fingerprint) and proves it without (5.2): the
solution counts zeros above nine thresholds of the weight `exp((β - 1) log x) / γ`, charges each
layer to one rectangle of the density estimate, and gets the coefficient `80` for every
`x ≥ e²⁰⁰⁰⁰⁰`, which it then weakens to `121.0360`. `IEANTN.Bridges.FKSNumerics.FromTransfer` is
the identity bridge back.
-/

namespace FKSTransfer.v1

open IEANTN

/-- **The range above `e²⁰⁰⁰⁰⁰`**: for every `x ≥ e²⁰⁰⁰⁰⁰`,
`Eψ(x) ≤ 121.0360 (log x / R)^{3/2} exp(−2 √(log x / R))`, with `R = 5.5666305`.

Identical to `FKSNumerics.v1.psi_classical_above_e200000`, proved in `Solutions/FKSTransfer.v1/`
from the six imports listed in `formalization.yaml`. -/
def psi_classical_above_e200000 : Prop :=
  ∀ x ≥ Real.exp 200000, Eψ x ≤ margin 0 * admissibleBound 121.0360 (3 / 2) 2 5.5666305 x

end FKSTransfer.v1
