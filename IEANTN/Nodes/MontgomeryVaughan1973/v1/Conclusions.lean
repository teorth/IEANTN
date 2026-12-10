/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `MontgomeryVaughan1973.v1`

H. L. Montgomery and R. C. Vaughan, *The large sieve*, Mathematika **20** (1973), 119-134.
Theorem 2, display (1.10) on page 121, taken with `k = l = 1`, is the Brun-Titchmarsh inequality
with constant `2`:

`π(x + y) - π(x) < 2y / log y` for real `x > 0` and `y > 1`.

Kadiri and Lumley use it on page 3 of arXiv:1407.7902v1, for display (2.6), "use a
Brun-Titchmarsh inequality to control the primes on the extremities (0, a) and (1 − a, 1) of the
interval (see [16, page 16, line -5] or [13, Theorem 2])", where [13] is this paper.

`π` is `IEANTN.primeCounting`, the real-variable prime count, so the left side is the number of
primes in `(x, x + y]`.
-/

namespace MontgomeryVaughan1973.v1

open Real IEANTN

/-- **Theorem 2.** For real `x > 0` and `y > 1`, `π(x + y) - π(x) < 2y / log y`.

Montgomery and Vaughan 1973, Theorem 2, the case `k = l = 1` of display (1.10), page 121, as
cited by Kadiri and Lumley, arXiv:1407.7902v1, page 3, for display (2.6). The left side counts
the primes in `(x, x + y]`. -/
def theorem_2 : Prop :=
  ∀ x y : ℝ, 0 < x → 1 < y →
    primeCounting (x + y) - primeCounting x < 2 * y / log y

end MontgomeryVaughan1973.v1
