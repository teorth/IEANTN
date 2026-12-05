/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andres Helfgott
-/
import IEANTN.Nodes.ZetaHadamard.v1.Conclusions
import WeilExplicitFormula.NumberTheory.WeilExplicitFormula.PartialFractions

/-!
# Solution: `ZetaHadamard.v1`

Proves the same declaration `Challenge.lean` states. Do **not** import the challenge module --
Comparator compares two modules declaring the same names, so importing it would collide.

The proof is `WeilExplicitFormula.logDeriv_partial_fractions` of `Garald1/WeilExplicitFormula`,
pinned in `lakefile.toml`: the partial-fraction expansion of `ζ'/ζ` in paired form, proved without
the Hadamard product of `ξ`. Its statement `LogDerivPartialFractions` is this node's conclusion
verbatim, with the library's own copies of `zetaZeroesIn` and `zetaOrder`, so it applies as is.
The node imports nothing, and the theorem has no hypotheses.
-/

theorem ZetaHadamard.v1.challenge_logDeriv_partial_fractions :
    ZetaHadamard.v1.logDeriv_partial_fractions :=
  WeilExplicitFormula.logDeriv_partial_fractions
