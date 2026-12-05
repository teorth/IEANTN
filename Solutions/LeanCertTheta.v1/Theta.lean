/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import Checks
import IEANTN.Nodes.LeanCertTheta.v1.Conclusions

/-!
# From the checked integers to the node's two statements

The checker certifies a bound at each *integer*; the conclusions are about every *real* `x`. The
carrying lemma is LeanCert's `abs_theta_sub_le_mul_of_checkThetaRelErrorReal`, which turns a check
at `n` into `|θ x - x| ≤ c * x` for every `x ∈ [n, n+1)` — sound because `θ` is constant on that
cell while `x` grows, so the worst case is the right endpoint, which is what the checker's margin
accounts for.

Two small gaps between that lemma's shape and the conclusions' are closed here.

* `Eθ` is `|θ x - x| / x`, so each bound is divided through by `x`, positive on both ranges.
* The hypotheses are about real `x`; the lemma wants the integer `⌊x⌋₊`. `3 ≤ x` gives
  `3 ≤ ⌊x⌋₊` and `x < 599` gives `⌊x⌋₊ < 599`, which is where the half-open range in the
  conclusion comes from: a closed `[3, 599]` would need the check at `599` too, and that check is
  run at the tighter tolerance `0.065` and so belongs to the other conclusion.

The second conclusion is the single point `599`, where `⌊x⌋₊ = x` and the cell hypothesis is
`599 ≤ 599 < 600`.
-/

namespace LeanCertTheta

open LeanCert.Engine.Chebyshev.Theta
open Real IEANTN
open scoped Chebyshev

/-- `Eθ x ≤ 0.768` for every real `x` with `3 ≤ x < 599`. -/
theorem theta_rel_error_below_599 : LeanCertTheta.v1.theta_rel_error_below_599 := by
  unfold LeanCertTheta.v1.theta_rel_error_below_599
  intro x hx3 hx599
  have hxpos : (0 : ℝ) < x := by linarith
  have hnn : (0 : ℝ) ≤ x := le_of_lt hxpos
  unfold Eθ
  rw [div_le_iff₀ hxpos]
  have hfloor_pos : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfloor_ge3 : 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx3)
  have hfloor_lt : ⌊x⌋₊ < 599 := (Nat.floor_lt hnn).mpr (by exact_mod_cast hx599)
  have hpointwise :=
    checkAllThetaRelErrorReal_implies 3 599 (768 / 1000) 20 allThetaChecks_3_599
      ⌊x⌋₊ hfloor_pos hfloor_ge3 hfloor_lt.le
  rw [ite_eq_left hfloor_lt] at hpointwise
  have habs :=
    abs_theta_sub_le_mul_of_checkThetaRelErrorReal ⌊x⌋₊ 20 (768 / 1000)
      (by norm_num) (by norm_num) hpointwise x (Nat.floor_le hnn) (Nat.lt_floor_add_one x)
  calc |Chebyshev.theta x - x| ≤ ((768 / 1000 : ℚ) : ℝ) * x := habs
    _ ≤ 0.768 * x := by push_cast; nlinarith

/-- `Eθ 599 ≤ 0.065`. -/
theorem theta_rel_error_at_599 : LeanCertTheta.v1.theta_rel_error_at_599 := by
  unfold LeanCertTheta.v1.theta_rel_error_at_599
  have habs :=
    abs_theta_sub_le_mul_of_checkThetaRelErrorReal 599 20 (65 / 1000)
      (by norm_num) (by norm_num) thetaCheck599 (599 : ℝ) (by norm_num)
      (by push_cast; norm_num)
  unfold Eθ
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 599)]
  push_cast at habs
  nlinarith [habs]

end LeanCertTheta
