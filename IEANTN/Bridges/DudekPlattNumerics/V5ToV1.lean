/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rahim Iqbal (AI-assisted)
-/
import IEANTN.Nodes.DudekPlattNumerics.v1.Conclusions
import IEANTN.Nodes.DudekPlattNumerics.v5.Conclusions

/-!
# Bridge: `DudekPlattNumerics.v5` (Route A) to `.v1`

`DudekPlattNumerics.v5.pi_two_sided_route_a` proves `mₐ = −3101` and `Mₐ = 3341` for all
`x > exp(9656.8)` from `Trudgian2016.v1.theorem_1_theta` (`R = 6.455`). Since `3101 < 3103.33`
and `3341 < 3343.48` and `x / (log x)⁶ > 0` for `x > exp(9656.8)`, this strictly implies
`DudekPlattNumerics.v1.pi_two_sided_paper` (`mₐ = −3103.33`, `Mₐ = 3343.48`).

**This bridge imports only `Conclusions.lean` files — no `Challenge`, no `Solution`, no `sorry`.**
Registered as a non-designated `bridged` justification on `DudekPlattNumerics.v1`. -/

/-- Route A's tighter constants (`−3101`, `3341`) strictly imply `DudekPlattNumerics.v1`'s
printed constants (`−3103.33`, `3343.48`) above `exp(9656.8)`. -/
theorem DudekPlattNumerics.v5.pi_two_sided_route_a_to_v1
    (h : DudekPlattNumerics.v5.pi_two_sided_route_a) :
    DudekPlattNumerics.v1.pi_two_sided_paper := by
  intro x hx
  have hxpos : 0 < x := lt_trans (Real.exp_pos _) hx
  have hlogpos : 0 < Real.log x := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hx
    rw [Real.log_exp] at h1
    linarith
  have hq : 0 < x / Real.log x ^ (6 : ℕ) := div_pos hxpos (pow_pos hlogpos 6)
  have h5 := h x hx
  simp only [IEANTN.margin, pow_zero, one_mul] at h5 ⊢
  change DudekPlattNumerics.v5.mainTerm x - 3103.33 * (x / Real.log x ^ (6 : ℕ)) <
      IEANTN.primeCounting x ∧
    IEANTN.primeCounting x <
      DudekPlattNumerics.v5.mainTerm x + 3343.48 * (x / Real.log x ^ (6 : ℕ))
  constructor <;> linarith [h5.1, h5.2]
