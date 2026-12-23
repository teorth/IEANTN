/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.KadiriLumley.v1.Conclusions
import IEANTN.Nodes.KadiriLumley60.v2.Conclusions

/-!
# Bridge: `KadiriLumley60.v2.prime_in_interval_above_exp_60` gives the v1 conclusion

The two are the same proposition; KadiriLumley60.v2 copies the statement of the exp(60) row
unchanged and differs only in its imports. Not designated on `KadiriLumley.v1` until
`KadiriLumley60.v2` has a receipt: designating it sooner would replace a literature citation with
an unverified proof.
-/

namespace KadiriLumley

theorem prime_in_interval_above_exp_60_row60_v2_to_v1
    (h : KadiriLumley60.v2.prime_in_interval_above_exp_60) :
    KadiriLumley.v1.prime_in_interval_above_exp_60 :=
  h

end KadiriLumley
