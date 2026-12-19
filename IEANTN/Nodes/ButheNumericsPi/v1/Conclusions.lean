/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Pinckard
-/
import IEANTN.Vocabulary.ErrorTerms
import IEANTN.Vocabulary.PrimeCounting
import IEANTN.Vocabulary.Numerics

/-!
# Node `ButheNumericsPi.v1`

Proves the exact verbatim statement of `ButheNumerics.v1.li_minus_pi_below_1e7`:

`li(x) − π(x) ≤ margin 0 * (√x / log x * (1.95 + 3.9 / log x + 19.5 / (log x)²))`

for `2 ≤ x ≤ 10⁷`, importing solely `ButheNumerics.v1.eq_6_2` (Büthe's sieve bound
`-0.8 ≤ (t - ψ(t)) / √t ≤ 0.81` on `[100, 5 · 10¹⁰]`).

This is the exact twin of `ButheNumericsRiemannPi.v1` (which proves `li_minus_riemann_pi_below_1e7`)
for Büthe's Theorem 2 equation (1.9) on `[2, 10⁷]`. `ButheNumerics.v1` itself is left untouched;
once Comparator verifies `ButheNumericsPi.v1`, `ButheNumerics.v1.li_minus_pi_below_1e7` can record
a cycle-free bridge from this node.
-/

namespace ButheNumericsPi.v1

open IEANTN

/-- **Theorem 2's equation (1.9), on `[2, 10⁷]`.**

`li(x) − π(x) ≤ (√x / log x) (1.95 + 3.9 / log x + 19.5 / (log x)²)` for `2 ≤ x ≤ 10⁷`.

Verbatim match of `ButheNumerics.v1.li_minus_pi_below_1e7` (identical canonical statement
fingerprint). Proved in `Solutions/ButheNumericsPi.v1/` solely from `ButheNumerics.v1.eq_6_2`. -/
noncomputable def li_minus_pi_below_1e7 : Prop :=
  ∀ x : ℝ, 2 ≤ x → x ≤ 10 ^ (7 : ℕ) →
    li x - primeCounting x ≤
      margin 0 * (Real.sqrt x / Real.log x *
        (1.95 + 3.9 / Real.log x + 19.5 / (Real.log x) ^ (2 : ℕ)))

end ButheNumericsPi.v1
