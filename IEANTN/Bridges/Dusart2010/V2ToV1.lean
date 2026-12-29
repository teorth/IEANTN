/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Dusart2010.v1.Conclusions
import IEANTN.Nodes.Dusart2010.v2.Conclusions

/-! # Identity bridge from the Dusart pipeline to the original paper statement -/

namespace IEANTN.Bridges.Dusart2010

/-- The pipeline and paper nodes state the same strict inequality. -/
theorem theorem_5_2_k2_005_of_v2 (h : Dusart2010.v2.theorem_5_2_k2_005) :
    Dusart2010.v1.theorem_5_2_k2_005 := h

end IEANTN.Bridges.Dusart2010
