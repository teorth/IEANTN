/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.HelfgottPlatt2013.v1.Conclusions
import IEANTN.Nodes.HelfgottPlatt2013.v2.Conclusions

/-!
# Bridge: `HelfgottPlatt2013.v2.odd_up_to_8_875e30` gives the v1 conclusion

The two are the same proposition, with the same imports. Not designated on `HelfgottPlatt2013.v1`
until `HelfgottPlatt2013.v2` has a receipt: designating it sooner would replace a literature
citation with an unverified proof.
-/

namespace HelfgottPlatt2013

theorem odd_up_to_8_875e30_v2_to_v1 (h : HelfgottPlatt2013.v2.odd_up_to_8_875e30) :
    HelfgottPlatt2013.v1.odd_up_to_8_875e30 :=
  h

end HelfgottPlatt2013
