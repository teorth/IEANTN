/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import Mathlib.NumberTheory.Chebyshev

/-!
# Node `Dusart2010Numerics.v1`

The finite part of the reduction in `Dusart2010.v2`. At a prime `p` use the left limit
`θ(p - 1)`, not `θ(p)`. The bound can be weak here: the reduction applies it to the next
prime strictly above the real argument. See `README.md` for the integer interval check.
-/

namespace Dusart2010Numerics.v1

open Real

/-- One-sided bound just before each prime in `(122568683, 201182287]`. -/
def endpoints : Prop :=
  ∀ p : ℕ, p.Prime → 122568683 < p → p ≤ 201182287 →
    (p : ℝ) - Chebyshev.theta (↑(p - 1 : ℕ)) ≤ 0.05 * p / log p ^ 2

end Dusart2010Numerics.v1
