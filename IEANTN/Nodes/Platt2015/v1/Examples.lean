/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Platt2015.v1.Conclusions

/-!
# Examples: `Platt2015.v1`

Consequences of `rh_up_to`, taken as a hypothesis: `RiemannHypothesisUpTo 3.06e10`.
-/

namespace Platt2015.v1.Examples

open IEANTN

/-- Direct unfolding of `rh_up_to`. -/
example (h : Platt2015.v1.rh_up_to) :
    RiemannHypothesisUpTo 3.06e10 :=
  h

end Platt2015.v1.Examples
