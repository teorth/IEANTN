/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.PlattTrudgian.v1.Conclusions
import IEANTN.Bridges.Platt.P2017ToP2015

/-!
# Bridge: `PlattTrudgian.v1.rh_up_to_exact` → `PlattTrudgian.v1.rh_up_to`

Platt and Trudgian's Theorem 1 establishes the Riemann hypothesis up to the exact height
`3 000 175 332 800` (`PlattTrudgian.v1.rh_up_to_exact`), while the abstract and downstream
literature quote the rounded height `3 · 10¹²` (`PlattTrudgian.v1.rh_up_to`). Because
`RiemannHypothesisUpTo` is antitone in its height (`riemannHypothesisUpTo_mono`), the exact height
implies the rounded one directly.

Recorded as a spare (non-designated) `bridged` justification on `PlattTrudgian.v1.rh_up_to` so that
the relationship is kernel-checked on every core build while preserving the historical citation to
the paper's abstract.
-/

namespace IEANTN.Bridges.Platt

open IEANTN

/-- The exact Platt–Trudgian verification height `3 000 175 332 800` implies the rounded height
`3 · 10¹²`. -/
theorem bridge_platttrudgian_exact_to_rounded (h : PlattTrudgian.v1.rh_up_to_exact) :
    PlattTrudgian.v1.rh_up_to :=
  riemannHypothesisUpTo_mono (by norm_num) h

end IEANTN.Bridges.Platt
