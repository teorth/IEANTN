/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard
-/
import IEANTN.Vocabulary.PrimeGaps

/-!
# Node `RamareSaouter2003.v2`

`RamareSaouter2003.v1.prime_in_short_interval`, with its statement copied unchanged and drawn from
two other published results.

* From `4·10¹⁸` up, the first row of Table 2 of Kadiri and Lumley, `KadiriLumley.v1.table_2`, has
  `Δ = 36 082 898`, which is larger than `28 314 000`.
* Below `4·10¹⁸`, the maximal prime gaps of Oliveira e Silva, Herzog and Pardi,
  `OliveiraESilva2014.v1.maximal_prime_gaps`, are short enough at every `x` from
  `382 · 28 314 000 = 10 815 948 000` up.

The table of maximal gaps does not decide the range from `10 726 905 041` to `10 815 948 000`. Its
row at `10 726 904 659` has gap `382`, and the claim there needs every gap to be at most `378`. The
solution covers that range with a chain of primes checked by the Lean kernel, so it is not an input.

The threshold is the prime that ends the gap of `382`. The paper says on page 13 that it is optimal.
-/

namespace RamareSaouter2003.v2

open IEANTN

/-- **A prime in `(x(1 − 1/Δ), x]` for `x > 10 726 905 041`**, with `Δ = 28 314 000`, copied from
`RamareSaouter2003.v1.prime_in_short_interval`.

Theorem 3, page 13, of Ramaré and Saouter. -/
def prime_in_short_interval : Prop :=
  ∀ x : ℝ, 10726905041 < x →
    HasPrimeInInterval (x * (1 - 1 / 28314000)) (x / 28314000)

end RamareSaouter2003.v2
