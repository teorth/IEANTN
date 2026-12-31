/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.KadiriLumley.v1.Conclusions
import IEANTN.Nodes.KadiriLumley.v3.Conclusions

/-! # Transport the full table to its original node -/

namespace KadiriLumley

/-- Same thresholds, denominators and open intervals. Only the imports differ. -/
theorem table_2_v3_to_v1 (h : KadiriLumley.v3.table_2) : KadiriLumley.v1.table_2 := h

end KadiriLumley
