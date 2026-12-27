/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.BKLNW.v3.Conclusions

/-!
# Bridge: `BKLNW.v3.corollary_5_1_above` gives the v1 conclusion

The two are the same proposition (identical statement fingerprint). Not designated on `BKLNW.v1`:
`BKLNW.v3` imports Table 8 and its last row from `BKLNWNumerics.v1`, which would grow the leaf set.
-/

namespace IEANTN.Bridges.BKLNW

theorem corollary_5_1_above_of_v3 (h : BKLNW.v3.corollary_5_1_above) :
    BKLNW.v1.corollary_5_1_above :=
  h

end IEANTN.Bridges.BKLNW
