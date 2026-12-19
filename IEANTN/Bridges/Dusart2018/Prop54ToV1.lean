/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Nodes.Dusart2018.v1.Conclusions
import IEANTN.Nodes.Dusart2018Prop54.v1.Conclusions

/-!
# Bridge: `Dusart2018Prop54.v1` to `Dusart2018.v1`

`Dusart2018Prop54.v1.proposition_5_4` restates Dusart's Proposition 5.4 verbatim: both conclusions
are `IEANTN.HasPrimeInInterval.logPower 89693 3`, and their fingerprints agree. The bridge is
therefore the identity.

The two grounds really are different. `Dusart2018.v1` cites the paper, whose proof rests on
Gourdon's unpublished verification of the Riemann hypothesis, the Faber–Kadiri explicit formula,
`MT.v1.zero_free_region`, maximal prime gap tables and an unshown computer check of the bottom of
the range. `Dusart2018Prop54.v1` holds a Comparator receipt for a Lean proof resting on
`ButheNumerics.v1.eq_6_2`, `BKLNW.v2.table8_psi_bound_above` and `FKS.v3.psi_classical_bound`,
with a kernel-checked prime ladder on `[89693, 1.1e8]`.
-/

namespace Dusart2018

/-- **The bridge.** The pipeline proof of Proposition 5.4 is the paper's Proposition 5.4. -/
theorem bridge_prop54_to_v1 (h : Dusart2018Prop54.v1.proposition_5_4) :
    Dusart2018.v1.proposition_5_4 :=
  h

end Dusart2018
