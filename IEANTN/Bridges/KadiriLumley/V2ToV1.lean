/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Nodes.KadiriLumley.v1.Conclusions
import IEANTN.Nodes.KadiriLumley.v2.Conclusions

/-!
# Bridge: `KadiriLumley.v2.prime_in_interval_above_exp_59` gives the v1 conclusion

The two are the same proposition; v2 copies the statement of v1 unchanged and differs only in its
imports. Not designated on `KadiriLumley.v1` until `KadiriLumley.v2` has a receipt: designating it
sooner would replace a literature citation with an unverified proof.
-/

namespace KadiriLumley

theorem prime_in_interval_above_exp_59_v2_to_v1
    (h : KadiriLumley.v2.prime_in_interval_above_exp_59) :
    KadiriLumley.v1.prime_in_interval_above_exp_59 :=
  h

end KadiriLumley
