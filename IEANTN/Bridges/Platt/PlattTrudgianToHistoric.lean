/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Nodes.Platt2015.v1.Conclusions
import IEANTN.Nodes.Wedeniwski.v1.Conclusions
import IEANTN.Nodes.RosserYoheSchoenfeld.v1.Conclusions
import IEANTN.Bridges.Platt.P2017ToP2015

/-!
# Bridge: `PlattTrudgian.v1` → `Platt2015.v1`, `Wedeniwski.v1`, `RosserYoheSchoenfeld.v1`

`PlattTrudgian.v1.rh_up_to` establishes the Riemann hypothesis up to height `3 · 10¹²` with no
imported premises in the network. Because `RiemannHypothesisUpTo` is antitone in its height
(`riemannHypothesisUpTo_mono`), it directly implies three earlier verification heights:

* `Platt2015.v1.rh_up_to` (`3.06 · 10¹⁰`);
* `Wedeniwski.v1.rh_up_to` (`3 330 657 430.697`);
* `RosserYoheSchoenfeld.v1.rh_up_to` (`1 894 438.5122`).

All three bridges are registered as spare (non-designated) justifications on their target nodes so
historical provenance and downstream leaf sets remain unchanged, while providing a direct
core-compiled path from `PlattTrudgian.v1` that does not route through `Platt2017.v1`'s
`Trudgian2011.v1.integral_S_bound` import.
-/

namespace IEANTN.Bridges.Platt

/-- The verification to `3 · 10¹²` directly implies Platt (2015)'s `3.06 · 10¹⁰`. -/
theorem bridge_platttrudgian_to_platt2015 (h : PlattTrudgian.v1.rh_up_to) :
    Platt2015.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

/-- The verification to `3 · 10¹²` directly implies Wedeniwski's ZetaGrid height. -/
theorem bridge_platttrudgian_to_wedeniwski (h : PlattTrudgian.v1.rh_up_to) :
    Wedeniwski.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

/-- The verification to `3 · 10¹²` directly implies Rosser–Yohe–Schoenfeld's height. -/
theorem bridge_platttrudgian_to_rosseryoheschoenfeld (h : PlattTrudgian.v1.rh_up_to) :
    RosserYoheSchoenfeld.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

end IEANTN.Bridges.Platt
