/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Shultsev
-/
import IEANTN.Nodes.RosserSchoenfeld.v1.Conclusions
import IEANTN.Nodes.RosserSchoenfeld.v3.Conclusions

/-!
# Bridge: `RosserSchoenfeld.v3` to `RosserSchoenfeld.v1`

`RosserSchoenfeld.v3.zero_free_region` states Theorem 1, equation (1.27) of Rosser and Schoenfeld
(1975) verbatim in the same terms as `RosserSchoenfeld.v1.zero_free_region`, so the bridge is the
identity. `RosserSchoenfeld.v3` carries a `lean-comparator` receipt (run `50516293746`) deriving
the bound from `ZetaZeroLocations.v1.located_0_1000` on `[21, 1000]` and
`MTY.v1.classical_zero_free_region` above `1000`.
-/

namespace IEANTN.Bridges.RosserSchoenfeld

/-- `RosserSchoenfeld.v3.zero_free_region` implies `RosserSchoenfeld.v1.zero_free_region`. -/
theorem zero_free_region_of_v3 (h : RosserSchoenfeld.v3.zero_free_region) :
    RosserSchoenfeld.v1.zero_free_region :=
  h

end IEANTN.Bridges.RosserSchoenfeld
