/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.Hiary2016.v1.Conclusions
import IEANTN.Nodes.KLN.v1.Conclusions

/-!
# Bridge: `Hiary2016.v1` → `KLN.v1` (`subconvexity_bound`)

`KLN.v1.subconvexity_bound` (Kadiri, Lumley and Ng, Lemma 3.2, eq. (3.2), with the FKS-corrected
constant `0.77`) is a direct quotation of `Hiary2016.v1.zeta_half_line_bound`, which `KLN.v1`
already imports. The two statements are definitionally identical, so this bridge discharges the
literature step in `KLN.v1` without adding any new assumption to the five conclusions that depend
on it.
-/

namespace IEANTN.Bridges.KLN

/-- `Hiary2016.v1.zeta_half_line_bound` implies `KLN.v1.subconvexity_bound` directly. -/
theorem bridge_hiary2016_to_kln (h : Hiary2016.v1.zeta_half_line_bound) :
    KLN.v1.subconvexity_bound := h

end IEANTN.Bridges.KLN
