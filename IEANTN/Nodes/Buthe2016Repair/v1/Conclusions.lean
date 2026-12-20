/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.Buthe2016.v2.Conclusions
import IEANTN.Nodes.Buthe2016Psi.v1.Conclusions
import IEANTN.Nodes.ZetaZeroLocations.v1.Conclusions

/-!
# The exceptional interval in Büthe (7.1)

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

/-- The least multiplier of the (7.1) allowance is the left limit of the error ratio
at 97. It works strictly everywhere, and including 59 does not change it. -/
def multiplier : Prop :=
  let C := (li 97 - riemannPrimeCounting 96) / (√97 * log 97 / (8 * π))
  (1.078 < C ∧ C < 1.089) ∧
  (∀ x : ℝ, 59 ≤ x → x ≤ 5000 →
    |riemannPrimeCounting x - li x| < C * (√x * log x / (8 * π))) ∧
  (∀ c : ℝ, (∀ x : ℝ, 59 < x → x ≤ 5000 →
    |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) ↔ C ≤ c) ∧
  (∀ c : ℝ, (∀ x : ℝ, 59 ≤ x → x ≤ 5000 →
    |riemannPrimeCounting x - li x| ≤ c * (√x * log x / (8 * π))) ↔ C ≤ c)

/-- Any smaller real threshold fails, even with a strict lower cutoff. -/
def optimal : Prop :=
  ∀ a : ℝ, a < 97 → ∃ x : ℝ, a < x ∧ x < 97 ∧ Buthe2016.v1.withinRange 1000 x ∧
    √x * log x / (8 * π) < |riemannPrimeCounting x - li x|

/-- Negation of the original quantified statement, not just failure of the inequality. -/
def refutation : Prop := ¬ Buthe2016.v1.theorem_2_li_minus_riemann_pi

/-- A stronger estimate above the certified initial range. -/
def improved : Prop :=
  ∀ T : ℝ, RiemannHypothesisUpTo T → ∀ x : ℝ, 3000 ≤ x → Buthe2016.v1.withinRange T x →
    |riemannPrimeCounting x - li x| ≤ √x * (log x - 1 - 6 / (log x - 2)) / (8 * π)

/-- Exactly the existing correction, with the same range and constant. -/
def repaired : Prop := Buthe2016.v2.theorem_2_li_minus_riemann_pi

end Buthe2016Repair.v1
