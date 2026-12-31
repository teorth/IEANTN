/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.BKLNW.v1.Conclusions
import IEANTN.Nodes.BKLNW.v5.Conclusions

/-! # Spare bridge for the above-threshold reading of Table 8 -/

namespace IEANTN.Bridges.BKLNW

/-- The same table and the same upper endpoint. -/
theorem table8_above_of_v5 (h : BKLNW.v5.table8_psi_bound_above) :
    BKLNW.v1.table8_psi_bound_above := h

end IEANTN.Bridges.BKLNW
