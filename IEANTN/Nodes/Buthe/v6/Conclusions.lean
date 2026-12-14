/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.PrimeCounting

/-!
# Node `Buthe.v6`: Büthe's Lemma 3, positivity clause

The positivity half of Lemma 3 in Jan Büthe, *An analytic method for bounding `ψ(x)`*,
Math. Comp. **87** (2018), 1991–2009: if `t − θ(t) > 0` throughout `[2, T]`, then
`li(t) − π(t) > 0` throughout `[2, T]`.

**Why this is its own node version.** `Buthe.v2` carries both halves of Lemma 3: its two-sided
estimate `Buthe.v2.lemma_3_bounds` is refuted (#268), while its positivity clause
`Buthe.v2.lemma_3_positivity` is true and unproved. Because IEANTN verifies a node all at once,
`Buthe.v2` cannot receive a Comparator receipt. `Buthe.v5` split off the corrected two-sided
estimate; this node splits off the positivity clause verbatim, with identical canonical statement
fingerprint and no imports, so it can be independently verified by Comparator and then bridged
back to `Buthe.v2.lemma_3_positivity` (and downstream to `Buthe.v1.theorem_2_li_gt_pi`).

## Conventions

`li` is the **un-offset** logarithmic integral and `π` the ordinary prime-counting function,
matching `Buthe.v1` and `Buthe.v2`.
-/

namespace Buthe.v6

open IEANTN

/-- **Lemma 3, the positivity clause.** For every `T`, if `t − θ(t) > 0` throughout `[2, T]` then
`li(t) − π(t) > 0` throughout `[2, T]`.

Identical to `Buthe.v2.lemma_3_positivity`, stated in its own node so that `Solutions/Buthe.v6`
can be verified independently of the refuted `Buthe.v2.lemma_3_bounds`. It imports nothing, since
every input arrives as a hypothesis. -/
def lemma_3_positivity : Prop :=
  ∀ T : ℝ, (∀ t : ℝ, 2 ≤ t → t ≤ T → 0 < t - Chebyshev.theta t) →
    ∀ t : ℝ, 2 ≤ t → t ≤ T → 0 < li t - primeCounting t

end Buthe.v6
