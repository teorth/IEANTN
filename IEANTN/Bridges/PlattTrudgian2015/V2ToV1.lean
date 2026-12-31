/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.PlattTrudgian2015.v1.Conclusions
import IEANTN.Nodes.PlattTrudgian2015.v2.Conclusions

/-! # Platt and Trudgian, Lemma 4 -/

namespace IEANTN.Bridges.PlattTrudgian2015

/-- The same strict bound on the same closed interval. -/
theorem small_t_of_v2 (h : PlattTrudgian2015.v2.lemma_small_t) :
    PlattTrudgian2015.v1.lemma_small_t := h

end IEANTN.Bridges.PlattTrudgian2015
