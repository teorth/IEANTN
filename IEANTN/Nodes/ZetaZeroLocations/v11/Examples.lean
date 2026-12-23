/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.ZetaZeroLocations.v11.Conclusions

/-!
# Examples: `ZetaZeroLocations.v11`

Consequences of `on_line_and_simple_0_10000` and `count_0_10000`, taken as hypotheses.
-/

namespace ZetaZeroLocations.v11.Examples

open IEANTN

/-- Every zero in `(0, 10000]` lies on the critical line `Re s = 1 / 2`. -/
example (h : ZetaZeroLocations.v11.on_line_and_simple_0_10000)
    (s : ℂ) (hs : s ∈ zetaZeroesIn Set.univ (Set.Ioc 0 10000)) :
    s.re = 1 / 2 :=
  (h s hs).1

/-- Every zero in `(0, 10000]` is simple. -/
example (h : ZetaZeroLocations.v11.on_line_and_simple_0_10000)
    (s : ℂ) (hs : s ∈ zetaZeroesIn Set.univ (Set.Ioc 0 10000)) :
    zetaOrder s = 1 :=
  (h s hs).2

/-- Direct unfolding of the zero count up to height `10000`. -/
example (h : ZetaZeroLocations.v11.count_0_10000) :
    (zetaZeroesIn Set.univ (Set.Ioc 0 10000)).ncard = 10142 :=
  h

end ZetaZeroLocations.v11.Examples
