/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.PrimeGaps

/-!
# Node `Dusart2018Prop54.v1`

Pipeline proof of Pierre Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. **45** (2018), 227–251, **Proposition 5.4**:

For every real `x ≥ 89693`, there exists a prime `p` with `x < p ≤ x + x / (log x)³`.

This node exports the exact verbatim statement of `Dusart2018.v1.proposition_5_4`
(identical canonical statement fingerprint), proved conditionally from three network
conclusions (`ButheNumerics.v1.eq_6_2`, `BKLNW.v2.table8_psi_bound_above`, and
`FKS.v3.psi_classical_bound`) together with a kernel-verified smooth-predecessor
Pocklington prime ladder on `[89693, 1.1 × 10⁸]`.
-/

namespace Dusart2018Prop54.v1

/-- **Proposition 5.4.** For every real `x ≥ 89693` there is a prime `p` with
`x < p ≤ x + x / (log x)³`.

Matches `Dusart2018.v1.proposition_5_4` verbatim. -/
def proposition_5_4 : Prop := IEANTN.HasPrimeInInterval.logPower 89693 3

end Dusart2018Prop54.v1
