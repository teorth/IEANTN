/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Nodes.ZeroCount.v1.Conclusions

/-!
# Node `ZeroCount.v2`: Riemann–von Mangoldt `|Q(t)| < 1` on `(0, 280]` from `ZetaZeroLocations.v1`

Proves the exact statement of `ZeroCount.v1.rvm_error_small` (Chirre–Helfgott, arXiv:2512.15709,
Lemma B.1, first bound, restating Rosser 1941):

`|N(t) - ((t / 2π) log(t / 2π) - t / 2π + 7 / 8)| < 1` for every `0 < t ≤ 280`,

where `N(t) = ZeroCount.v1.zetaNClosed t` counts the zeroes of `ζ` with `0 < Im ρ ≤ t` with
multiplicity.

**Why this is its own node version.** `ZeroCount.v1` bundles both `rvm_error_bound` (for all
`t ≥ 1`) and `rvm_error_small` (for `0 < t ≤ 280`) under `literature` citations with no imports,
and IEANTN verifies a node all at once. This pipeline variant isolates `rvm_error_small` verbatim
(with identical canonical statement fingerprint) and proves it in Lean in
`Solutions/ZeroCount.v2/` solely from the already `lean-comparator`-verified conclusions
`ZetaZeroLocations.v1.located_0_1000` and `ZetaZeroLocations.v1.unique_0_1000` — leaving zero
unverified leaves in its dependency cone.
-/

namespace ZeroCount.v2

open ZeroCount.v1

/-- **Lemma B.1, first half.** `|Q(t)| < 1` for `0 < t ≤ 280`.

Identical to `ZeroCount.v1.rvm_error_small`, proved in `Solutions/ZeroCount.v2/` purely from
`ZetaZeroLocations.v1.located_0_1000` and `ZetaZeroLocations.v1.unique_0_1000`. -/
def rvm_error_small : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 280 → |zetaNClosed t - rvmMain t| < 1

end ZeroCount.v2
