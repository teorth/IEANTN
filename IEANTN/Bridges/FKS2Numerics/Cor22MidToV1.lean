/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKS2Cor22Mid.v1.Conclusions
import IEANTN.Nodes.FKS2Numerics.v1.Conclusions

namespace IEANTN.Bridges.FKS2Numerics

/-- The partial summation route gives the same closed interval, including margin 0. -/
theorem corollary_22_mid_range_of_pipeline (h : FKS2Cor22Mid.v1.corollary_22_mid_range) :
    FKS2Numerics.v1.corollary_22_mid_range := h

end IEANTN.Bridges.FKS2Numerics
