/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.HelfgottMajorArcs.v1.Conclusions
import IEANTN.Nodes.HelfgottMajorArcs.v2.Conclusions

/-!
# Bridge: `HelfgottMajorArcs.v2.theorem_1_1` gives the v1 conclusion

The two are the same proposition; v2 copies the definitions and the statement of v1 unchanged. Not
designated on `HelfgottMajorArcs.v1` until `HelfgottMajorArcs.v2` has a receipt.
-/

namespace HelfgottMajorArcs

theorem theorem_1_1_v2_to_v1 (h : HelfgottMajorArcs.v2.theorem_1_1) :
    HelfgottMajorArcs.v1.theorem_1_1 :=
  h

end HelfgottMajorArcs
