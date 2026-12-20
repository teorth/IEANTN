/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Vocabulary.Goldbach

/-!
# `Goldbach.v2`: the full range of Kadiri and Lumley's Corollary 1.2

Write `H = 4 · 10¹⁸` and `D = 1 966 196 911`. The reduction in `Goldbach.v1` allows a
prime at the right endpoint. It uses `x = n - 4` and reaches `(H - 4)D + 4`.

Table 2 gives a prime *strictly below* `x`. Take `x = n - 2` instead. Whenever the interval
has length at most `H`, the even remainder lies strictly between `2` and `H + 2`, hence
between `4` and `H` inclusive. No verification beyond `H` is needed.
-/

namespace Goldbach.v2

/-- Every odd integer from `7` up to `H D` is a sum of three primes. The upper endpoint
is even, so including it does not change the range of odd integers in Corollary 1.2. -/
def odd_up_to_kadiri_lumley : Prop :=
  IEANTN.GoldbachOddUpTo (4 * 10 ^ 18 * 1966196911)

end Goldbach.v2
