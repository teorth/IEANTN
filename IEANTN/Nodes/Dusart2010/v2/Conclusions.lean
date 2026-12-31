/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Hubbard, Teddy Tennant
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `Dusart2010.v2`

Same statement as `Dusart2010.v1`, here derived from five network inputs.

P. Dusart, *Estimates of some functions over primes without R.H.*, arXiv:1002.0442v1 (2010).
Theorem 5.2 on page 4 reads

"We have `|ϑ(x) − x| < η_k x / ln^k x` for `x ⩾ x_k`"

with a table of twelve pairs `(η_k, x_k)` for `k = 0, …, 4`. The column used here is
`k = 2`, `η_2 = 0.05`, `x_2 = 122 568 683`.

## One column rather than the table

The column `k = 0`, `η_0 = 1`, `x_0 = 1` is false as printed: for `1 ≤ x < 2`, `ϑ(x) = 0`,
so `|ϑ(x) − x| = x`, which is not `< x`. Stating the whole table would put a false claim in the
node. The paper itself quotes Theorem 5.2 with `⩽` in the proof of Theorem 6.10 on page 10, and
under `⩽` that column holds. Only the column consumed downstream is stated. Applied at `√x`,
it gives Costa Pereira's bounds on `ψ(x) - θ(x)`, which Kadiri and Lumley cite as Lemma 2.1 on
page 3 of arXiv:1407.7902v1.
-/

namespace Dusart2010.v2

open Real

/-- **Theorem 5.2, the column `k = 2`, `η_2 = 0.05`, `x_2 = 122 568 683`.** For every
`x ≥ 122 568 683`, `|θ(x) - x| < 0.05 x / (log x)²`.

Page 4 of arXiv:1002.0442v1. The inequality is strict, as printed. -/
def theorem_5_2_k2_005 : Prop :=
  ∀ x : ℝ, 122568683 ≤ x → |Chebyshev.theta x - x| < 0.05 * x / log x ^ 2

end Dusart2010.v2
