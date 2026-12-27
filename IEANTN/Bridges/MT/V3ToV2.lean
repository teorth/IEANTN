/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.MT.v2.Conclusions
import IEANTN.Nodes.MT.v3.Conclusions

/-!
# Bridge: `MT.v3` → `MT.v2`

`MT.v3.corollary_1` states Mossinghoff and Trudgian's §7 Corollary 1 in the same terms as
`MT.v2.corollary_1`, so the bridge is the identity. `MT.v3` carries a `lean-comparator` receipt
(run `50516293746`), proving the bound from `Buthe2016.v1`, `PlattTrudgian.v1`, `BKLNW.v2` and
`FKS2.v1` rather than through Corollary 1's zero-free-region-to-θ conversion.
-/

namespace IEANTN.Bridges.MT

/-- `MT.v3.corollary_1` implies `MT.v2.corollary_1`. -/
theorem corollary_1_of_v3 (h : MT.v3.corollary_1) : MT.v2.corollary_1 :=
  h

end IEANTN.Bridges.MT
