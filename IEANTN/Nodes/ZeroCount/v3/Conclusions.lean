/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.ZeroCount.v1.Conclusions

/-!
# ZeroCount.v3: the global bound in Chirre and Helfgott, Lemma B.1

The statement and the closed endpoint convention are `ZeroCount.v1`'s. This
version separates the location data through 6000 from Rosser's bound above
6000, so both inputs appear in the graph.
-/

namespace ZeroCount.v3

open Real ZeroCount.v1

/-- Chirre and Helfgott, Lemma B.1, second bound. -/
def rvm_error_bound : Prop :=
  ∀ t : ℝ, 1 ≤ t → |zetaNClosed t - rvmMain t| ≤ (1 / 5) * log t + 2

end ZeroCount.v3
