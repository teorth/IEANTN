/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import Solution

/-!
# Audit

Four things worth checking mechanically rather than asserting in prose: that the compared theorems
rest on nothing but the three permitted axioms, that the checker rejects tolerances it should
reject, and that the half-open range and the isolated point leave no gap between them.
-/

open LeanCert.Engine.Chebyshev.Theta

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! ### The checker rejects what it should reject

If these returned `true` the positive checks in `Checks.lean` would mean nothing. The first
tolerance is below the true supremum of `Eθ` on `[3, 20)`, which is `0.64165…` as `x → 5⁻`; the
second is far below anything true at `599`. -/

example : checkAllThetaRelErrorReal 3 20 (6 / 10) 20 = false := by decide +kernel

example : checkThetaRelErrorReal 599 (1 / 1000) 20 = false := by decide +kernel

/-! ### The two conclusions meet at `599` with no gap

The node splits `[3, 599]` into a half-open range and its right endpoint because the endpoint is
checked at a tighter tolerance. A consumer wanting the coarser bound on the closed interval should
get it from the two conclusions alone, and does. -/

example : ∀ x : ℝ, 3 ≤ x → x ≤ 599 → IEANTN.Eθ x ≤ 0.768 := by
  intro x h3 h599
  rcases lt_or_eq_of_le h599 with h | h
  · exact LeanCertTheta.v1.challenge_theta_rel_error_below_599 x h3 h
  · have h065 := LeanCertTheta.v1.challenge_theta_rel_error_at_599
    rw [h]
    exact le_trans h065 (by norm_num)

/-! ### Axioms

`native_decide` would add `Lean.ofReduceBool` here, and an incomplete proof `sorryAx`. Neither
appears; the point of the node's solution is precisely that it does not. -/

/-- info: 'LeanCertTheta.v1.challenge_theta_rel_error_below_599' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCertTheta.v1.challenge_theta_rel_error_below_599

/-- info: 'LeanCertTheta.v1.challenge_theta_rel_error_at_599' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCertTheta.v1.challenge_theta_rel_error_at_599
