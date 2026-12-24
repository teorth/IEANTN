/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ZeroCount.v1.Conclusions
import IEANTN.Nodes.ZeroCount.v2.Conclusions

/-!
# Bridge: `ZeroCount.v2` to `ZeroCount.v1`

`ZeroCount.v2.rvm_error_small` is `ZeroCount.v1.rvm_error_small` restated over `v1`'s own
`zetaNClosed` and `rvmMain`, so the two propositions are the same term and the bridge is the
identity. `ZeroCount.v2` is proved from `ZetaZeroLocations.v1.located_0_1000` and
`ZetaZeroLocations.v1.unique_0_1000`, both verified, so designating this bridge leaves
`ZeroCount.v1.rvm_error_small` with no unverified leaf.
-/

namespace IEANTN.Bridges.ZeroCount

/-- `ZeroCount.v2.rvm_error_small` implies `ZeroCount.v1.rvm_error_small`. -/
theorem rvm_error_small_of_v2 (h : ZeroCount.v2.rvm_error_small) :
    ZeroCount.v1.rvm_error_small :=
  h

end IEANTN.Bridges.ZeroCount
