/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.Numerics

/-!
# Node `FKS2Cor23Mid.v1`: mid-range bound behind FKS2 Corollary 23

Proves the exact verbatim statement of `FKS2Numerics.v1.corollary_23_mid_range` from
Andrew Fiori, Habiba Kadiri, and Joshua Swidinsky, *Sharper bounds for the error term in the
Prime Number Theorem*, Res. Number Theory **9** (2023), Paper No. 63 (Table 6, row 2):

for every real `x ∈ [e⁶, e²⁰⁰⁰⁰]`,
`Eπ(x) ≤ margin 0 * admissibleBound 0.826 0.25 1 5.5666305 x`.

**Why this is its own pipeline node.** `FKS2Numerics.v1` carries the paper's numerical checks as
unproved `numerical` assertions with empty imports. This pipeline node isolates
`corollary_23_mid_range` verbatim (with the identical canonical statement fingerprint) and proves
it in `Solutions/FKS2Cor23Mid.v1/` from four Comparator-verified conclusions
(`FKS2.v1.corollary_14`, `FKS2.v2.theorem_3`, `CH2.v1.corollary_1_3_psi`, `BKLNW.v2.corollary_5_1`)
together with `Buthe.v1.theorem_2_psi`, eliminating the numerical assumption across `[e⁶, e²⁰⁰⁰⁰]`
without introducing any dependency cycle.
-/

namespace FKS2Cor23Mid.v1

open IEANTN

/-- **The mid-range behind Corollary 23**: Table 6's row 2 holds on `[e⁶, e²⁰⁰⁰⁰]`.

Identical statement (same canonical statement fingerprint) to
`FKS2Numerics.v1.corollary_23_mid_range`, proved in `Solutions/FKS2Cor23Mid.v1/` from
`FKS2.v1.corollary_14`, `FKS2.v2.theorem_3`, `CH2.v1.corollary_1_3_psi`, `BKLNW.v2.corollary_5_1`,
and `Buthe.v1.theorem_2_psi`. -/
def corollary_23_mid_range : Prop :=
  ∀ x ∈ Set.Icc (Real.exp 6) (Real.exp 20000),
    Eπ x ≤ margin 0 * admissibleBound 0.826 0.25 1 5.5666305 x

end FKS2Cor23Mid.v1
