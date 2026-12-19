/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard (AI-assisted)
-/
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Nodes.FKBJ.v1.Conclusions
import IEANTN.Nodes.Platt2017.v1.Conclusions
-- for `riemannHypothesisUpTo_mono`; the closure rule permits a bridge to import another
import IEANTN.Bridges.Platt.P2017ToP2015

/-!
# Bridge: `PlattTrudgian.v1` → `FKBJ.v1` → `Platt2017.v1`

Completes the upper half of the network's `RiemannHypothesisUpTo` verification hierarchy:

* `PlattTrudgian.v1` (2021) verifies the Riemann hypothesis to height `3 · 10¹²`.
* `FKBJ.v1` (2017) verifies it to height `10¹¹`.
* `Platt2017.v1` (2017) verifies it to height `3.0610046 · 10¹⁰`, which existing bridges in
  `IEANTN/Bridges/Platt/` already connect down to `Platt2015.v1` (`3.06 · 10¹⁰`),
  `Wedeniwski.v1` (`3.33 · 10⁹`), and `RosserYoheSchoenfeld.v1` (`1.894 · 10⁶`).

Because `RiemannHypothesisUpTo` is antitone in its height (`riemannHypothesisUpTo_mono`), each
higher independent computation implies every lower one.

## Why these are spare justifications rather than designated grounds

Each node records an independent paper and computation whose evidence can evolve separately —
in particular, `Buthe.v1` relied historically on `FKBJ.v1`'s tabulated zeros and `KLN.v1` relied on
`Platt2017.v1`, so designating a later verification would rewrite that provenance. Keeping these
bridges as spare `bridged` justifications (matching `P2017ToP2015`, `P2017ToWedeniwski`, and
`P2015ToRosserYoheSchoenfeld`) keeps the full RH verification ladder checked in the core build on
every push while preserving historical provenance and downstream leaf sets.
-/

namespace IEANTN.Bridges.Platt

open IEANTN

/-- The verification to `3 · 10¹²` (`PlattTrudgian.v1`) implies the `FKBJ.v1` height `10¹¹`. -/
theorem bridge_plattTrudgian_to_fkbj (h : PlattTrudgian.v1.rh_up_to) :
    FKBJ.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

/-- The verification to `3 · 10¹²` (`PlattTrudgian.v1`) implies the `Platt2017.v1` height
`3.0610046 · 10¹⁰`. -/
theorem bridge_plattTrudgian_to_platt2017 (h : PlattTrudgian.v1.rh_up_to) :
    Platt2017.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

/-- The verification to `10¹¹` (`FKBJ.v1`) implies the `Platt2017.v1` height `3.0610046 · 10¹⁰`. -/
theorem bridge_fkbj_to_platt2017 (h : FKBJ.v1.rh_up_to) :
    Platt2017.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

end IEANTN.Bridges.Platt
