/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe.v2.Conclusions
import IEANTN.Nodes.Buthe.v6.Conclusions

/-!
# Bridge: `Buthe.v6` to `Buthe.v2`

`Buthe.v6.lemma_3_positivity` states the positivity clause of Büthe's Lemma 3 in the same words
as `Buthe.v2.lemma_3_positivity`, so the bridge is the identity. `Buthe.v6` imports nothing and is
verified, which is what `IEANTN/Bridges/Buthe/Theorem2LiGtPi.lean` was waiting for.
-/

namespace IEANTN.Bridges.Buthe

/-- `Buthe.v6.lemma_3_positivity` implies `Buthe.v2.lemma_3_positivity`. -/
theorem lemma_3_positivity_of_v6 (h : Buthe.v6.lemma_3_positivity) :
    Buthe.v2.lemma_3_positivity :=
  h

end IEANTN.Bridges.Buthe
