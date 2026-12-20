/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v2.Conclusions
import IEANTN.Nodes.Buthe2016Psi.v1.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions

/-!
# The cutoff in `Buthe2016.v2`

Issue #284 reports a failure window just below 97 and gives the example `x = 96.9`.
`exception` locates that window on `[59, 5000]` and `refutation` uses the example to
negate the quantified v1 statement. `optimal` rules out lowering the v2 threshold;
`repaired` is the v2 statement itself, with a different route to its justification.

The repository counts prime powers fully at equality, whereas Büthe uses half weight
(§§2, 7). The two conventions agree on the entire exceptional interval, which contains
no integers. All statements here use the repository convention.

The interval ends at the jump of π* at 97, not at a second crossing. Both endpoints
satisfy the bound. The finite result uses neither partial RH nor the paper's ψ estimate.
-/

namespace Buthe2016Repair.v1
open IEANTN Real

/-- The entire failure set on `[59, 5000]`, including the nonintegral arguments. -/
def exception : Prop :=
  ∃ ξ : ℝ, 96 < ξ ∧ ξ < 96.9 ∧
    li ξ - riemannPrimeCounting ξ = √ξ * log ξ / (8 * π) ∧
    ∀ x : ℝ, 59 ≤ x → x ≤ 5000 →
      (√x * log x / (8 * π) < |riemannPrimeCounting x - li x| ↔ ξ < x ∧ x < 97)

/-- Any real threshold below that of `Buthe2016.v2` fails, even with a strict lower cutoff. -/
def optimal : Prop :=
  ∀ a : ℝ, a < 97 → ∃ x : ℝ, a < x ∧ x < 97 ∧ Buthe2016.v1.withinRange 1000 x ∧
    √x * log x / (8 * π) < |riemannPrimeCounting x - li x|

/-- The refutation in #284, including the height hypothesis in `Buthe2016.v1`. -/
def refutation : Prop := ¬ Buthe2016.v1.theorem_2_li_minus_riemann_pi

/-- Exactly the existing correction, with the same range and constant. -/
def repaired : Prop := Buthe2016.v2.theorem_2_li_minus_riemann_pi

end Buthe2016Repair.v1
