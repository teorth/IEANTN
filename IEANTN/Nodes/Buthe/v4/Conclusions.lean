/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Vocabulary.ErrorTerms

/-!
# Node `Buthe.v4` — Büthe's (1.6) as the preprint printed it

**The corrected form of `Buthe.v1.theorem_2_theta`, which is refuted.** See issue #283. That
conclusion is `x − θ(x) ≤ 1.95 √x` on `[1423, 10¹⁹]`, which is (1.6) exactly as the Math. Comp.
version prints it, and it is false: on all of `(1426.4716, 1427)` the ratio `(x − θ(x))/√x` climbs
to `1.9636`, because `x − θ(x)` gains `4` across `[1423, 1427)` while `1.95 √x` barely moves. It
holds at `1423` and at every integer; only non-integer `x` breaks it.

**The repair is published.** `arXiv:1511.02032v1` printed the same estimate as

`x − θ(x) ≤ 1.94 √x` for `1427 < x ≤ 10¹⁹`,

and v2 and the journal version changed it to `1.95` and `1423 ≤ x`. So this node is not an
invention: it cites the preprint for a statement the preprint makes, which is why it can designate
`literature` where a hand-repaired threshold could not.

`Buthe.v1` stays, as refuted statements always do — a published estimate that is false as printed
is a fact about the literature, and deleting it would make the graph disagree with the paper.

## The margin is thin, and that is worth knowing before anyone proves it

Checked directly at every prime gap, the supremum of `(x − θ(x))/√x` on `(1427, 10⁷]` is
`1.937221`, approached as `x → 19373⁻`. So the published `1.94` clears the truth by `0.002779` —
about a seventh of a percent. A proof cannot afford a crude bound anywhere near `19373`, and any
later attempt to sharpen the constant below `1.9373` is attacking a statement that is false.

For comparison, the refuted `1.95` form clears the same supremum by `0.012779`; its failure is
local to the one window just below `1427`, not a shortage of room further out.

## Conventions

`θ` is the first Chebyshev function and the estimate is one-sided, as the paper's is. The matching
lower bound `x − θ(x) > 0.05 √x` on `[1, 10¹⁹]` is (1.7), which is **not** refuted and stays on
`Buthe.v1.theorem_2_theta_lower`; a two-sided estimate needs both, and the two have different
ranges.
-/

namespace Buthe.v4

open IEANTN
open scoped Chebyshev

/-- **Equation (1.6), as `arXiv:1511.02032v1` prints it.** `x − θ(x) ≤ 1.94 √x` for
`1427 < x ≤ 10¹⁹`.

Two differences from the refuted `Buthe.v1.theorem_2_theta`, and both matter. The constant is
`1.94` rather than `1.95`, and the threshold is `1427` **strictly** rather than `1423 ≤ x` — the
strictness is the preprint's own and it is what steps over the failure window
`(1426.4716, 1427)`, since `1427` is prime and `θ` jumps there.

The supremum of `(x − θ(x))/√x` above the threshold is `1.937221`, approached as `x → 19373⁻`, so
this is true with `0.002779` to spare on the range checked. -/
def theorem_2_theta : Prop :=
  ∀ x : ℝ, 1427 < x → x ≤ 10 ^ (19 : ℕ) → x - Chebyshev.theta x ≤ 1.94 * Real.sqrt x

end Buthe.v4
