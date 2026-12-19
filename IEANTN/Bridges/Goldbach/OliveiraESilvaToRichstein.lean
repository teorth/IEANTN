/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.OliveiraESilva2014.v1.Conclusions
import IEANTN.Nodes.Richstein2001.v1.Conclusions

/-!
# Bridge: `OliveiraESilva2014.v1` → `Richstein2001.v1`

`OliveiraESilva2014.v1` verifies the even Goldbach conjecture up to `4 · 10¹⁸`;
`Richstein2001.v1` verifies it up to `4 · 10¹⁴`. Because `GoldbachEvenUpTo` is antitone in its
height, the later verification implies Richstein's bound directly.

Recorded as a spare (non-designated) `bridged` justification on `Richstein2001.v1` so that
Richstein's historical provenance stays intact for downstream consumers while the implication is
checked on every core build.
-/

namespace IEANTN.Bridges.Goldbach

open IEANTN

/-- `GoldbachEvenUpTo` is antitone: verifying even Goldbach to a larger height covers every smaller
height. -/
theorem goldbachEvenUpTo_mono {H H' : ℕ} (h : H' ≤ H) (hH : GoldbachEvenUpTo H) :
    GoldbachEvenUpTo H' :=
  fun n hn he => hH n (Finset.Icc_subset_Icc_right h hn) he

/-- Even Goldbach verified to `4 · 10¹⁸` implies even Goldbach to `4 · 10¹⁴`. -/
theorem bridge_oliveiraesilva2014_to_richstein2001 (h : OliveiraESilva2014.v1.even_up_to_4e18) :
    Richstein2001.v1.even_up_to_4e14 :=
  goldbachEvenUpTo_mono (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) (by decide))) h

end IEANTN.Bridges.Goldbach
