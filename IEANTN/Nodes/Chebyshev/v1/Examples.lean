/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taksh Kothari
-/
import IEANTN.Nodes.Chebyshev.v1.Conclusions

/-!
# Examples: `Chebyshev.v1`

Consequences of Chebyshev's elementary bounds, taken as hypotheses. The
threshold `x = 30` is included, and the clean `1.11 x` bound has no threshold.
-/

namespace Chebyshev.v1.Examples

open Real

/-- The constant `a` is pinned to `[0.92129, 0.92130]`. -/
example (h : Chebyshev.v1.constant_bounds) :
    0.92129 ≤ Chebyshev.v1.a ∧ Chebyshev.v1.a ≤ 0.92130 :=
  h

/-- The lower bound at the threshold `x = 30`. -/
example (h : Chebyshev.v1.psi_lower) :
    Chebyshev.v1.a * 30 - 5 * log 30 + 5 ≤ Chebyshev.psi 30 :=
  h 30 le_rfl

/-- The upper bound at the same threshold. -/
example (h : Chebyshev.v1.psi_upper) :
    Chebyshev.psi 30 ≤
      6 * Chebyshev.v1.a * 30 / 5 + (log (30 / 5) / log 6) * (5 * log 30 - 5) :=
  h 30 le_rfl

/-- The small-range bound at the extremal integer `19`. -/
example (h : Chebyshev.v1.psi_le_small) :
    Chebyshev.psi 19 ≤ 1.015 * 19 :=
  h 19 (by norm_num) (by norm_num)

/-- The clean bound `ψ(x) ≤ 1.11 x` at `x = 1`. -/
example (h : Chebyshev.v1.psi_upper_clean) :
    Chebyshev.psi 1 ≤ 1.11 * 1 :=
  h 1 (by norm_num)

end Chebyshev.v1.Examples
