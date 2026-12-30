/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
import IEANTN.Nodes.Alpoge2026RH.v1.Conclusions
import CompactRH

/-- Close the generated RH challenge with the actual unconditional compact root. -/
theorem Alpoge2026RH.v1.challenge_riemann_hypothesis :
    Alpoge2026RH.v1.riemann_hypothesis := by
  exact _root_.riemannHypothesis
