/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Vocabulary.Goldbach

/-!
# Node `HelfgottPlatt2013.v2`

`HelfgottPlatt2013.v1.odd_up_to_8_875e30`, split out so that it can be proved on its own. A node
is verified all at once, and the other conclusion of `HelfgottPlatt2013.v1`, `proth_ladders`, is
the paper's computation over `492 700` ranges that stays numerical there, so a proof of this one
could not be a receipt on `HelfgottPlatt2013.v1`.

The statement is copied unchanged, and so are its imports: the ladders,
`HelfgottPlatt2013.v1.proth_ladders`, and the even verification
`OliveiraESilva2014.v1.even_up_to_4e18`. The challenge carries both as hypotheses, so what is proved
here is the paper's implication from the ladders and the even input to the odd range.
`HelfgottPlatt2013.v1`'s module docstring explains the ladders and the argument.
-/

namespace HelfgottPlatt2013.v2

open IEANTN

/-- **Theorem 4.1, the odd Goldbach conjecture up to `8.875·10³⁰`**, copied from
`HelfgottPlatt2013.v1.odd_up_to_8_875e30`. Every odd `n` with `7 ≤ n ≤ T`,
`T = 8 875 694 145 621 773 516 800 000 000 000`, is a sum of three primes.

Page 4 of arXiv:1305.3062v2, here imported against the ladders of §4 and the even verification
to `4·10¹⁸`. -/
def odd_up_to_8_875e30 : Prop :=
  GoldbachOddUpTo 8875694145621773516800000000000

end HelfgottPlatt2013.v2
