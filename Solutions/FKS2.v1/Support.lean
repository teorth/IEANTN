/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/
import IEANTN.Nodes.FKS2.v1.Conclusions
import IEANTN.Nodes.FKS2.v2.Conclusions
import IEANTN.Nodes.FKS.v1.Conclusions
import IEANTN.Nodes.FKS2Numerics.v1.Conclusions
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shared support for `FKS2.v1`'s corollaries

Theorem 3, the conversion from `Eθ` to `Eπ`, is proved in `Solutions/FKS2.v2` and
used here as a hypothesis. Corollary 14 no longer needs the other conversion.
-/

namespace FKS2Sol

open Real IEANTN intervalIntegral MeasureTheory

/-- The admissible bound is monotone in `A`, the only place `A` appears being a positive factor. -/
theorem admissibleBound_mono_A {A A' B C R x : ℝ} (hR : 0 < R) (hx : 1 < x) (h : A ≤ A') :
    admissibleBound A B C R x ≤ admissibleBound A' B C R x := by
  have hlog : 0 < log x := log_pos hx
  unfold admissibleBound
  gcongr

/-- The admissible bound in the same factored form, `A · R^{-B} · (log x)^B exp(-(C/√R)√(log x))`.

`(log x / R)^B` splits as `(log x)^B R^{-B}`, and `(log x / R)^{1/2}` as `√(log x)/√R`, which is
where the `C/√R` throughout `Growth.lean` comes from. -/
theorem admissibleBound_eq_g_mul {A B C R x : ℝ} (hR : 0 < R) (hx : 1 < x) :
    admissibleBound A B C R x
      = A * R ^ (-B) * ((log x) ^ B * exp (-(C / sqrt R) * sqrt (log x))) := by
  have hlog : 0 < log x := log_pos hx
  unfold admissibleBound
  rw [div_rpow hlog.le hR.le, ← sqrt_eq_rpow, sqrt_div hlog.le, rpow_neg hR.le]
  have : -C * (sqrt (log x) / sqrt R) = -(C / sqrt R) * sqrt (log x) := by ring
  rw [this]
  field_simp

theorem continuousOn_inv_log {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ContinuousOn (fun t : ℝ => 1 / (log t) ^ n) (Set.uIcc 2 x) := by
  rw [Set.uIcc_of_le hx]
  intro t ht
  have ht1 : (1 : ℝ) < t := by linarith [ht.1]
  have hlog : 0 < log t := log_pos ht1
  have hne : (log t) ^ n ≠ 0 := pow_ne_zero _ hlog.ne'
  exact ((continuousAt_const.div ((continuousAt_log (by linarith)).pow n) hne)).continuousWithinAt

end FKS2Sol
